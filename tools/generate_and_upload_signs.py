#!/usr/bin/env python3
"""
ISR 5-Chunk PNG Sign Generator & Atomic GitHub Sync
---------------------------------------------------
1. Reads ISR lines, stations, interchanges, branches, and through-services from Supabase.
2. Uses SignGen.html (via Playwright in CI or local Chrome CDP on Windows) to render
   ALL possible 5-Chunk PNG signs per line (PNG ONLY, embedded Korail + NotoSansHK fonts).
3. Diffs Git blob SHA-1s against AP0722/ISR (main) and uploads ONLY changed PNGs in one
   atomic commit (via GITHUB_TOKEN or Antigravity's gh CLI).
4. Syncs sign_assets, lines.sign_hash, sign_generation_queue, and sync_logs back to Supabase.
"""
import argparse
import base64
import concurrent.futures
import functools
import hashlib
import http.server
import json
import os
import pathlib
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent


def load_env(env_path: pathlib.Path) -> dict:
    env = dict(os.environ)
    if env_path.exists():
        for line in env_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            env.setdefault(k.strip(), v.strip())
    return env


def git_blob_sha1(data: bytes) -> str:
    h = hashlib.sha1()
    h.update(f"blob {len(data)}\0".encode("ascii"))
    h.update(data)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Supabase REST & Admin API helpers
# ---------------------------------------------------------------------------
class SupabaseClient:
    def __init__(self, url: str, publishable_key: str, admin_token: str = ""):
        self.url = url.rstrip("/")
        self.key = publishable_key
        self.admin_token = admin_token

    def rest_get(self, path: str):
        req = urllib.request.Request(
            f"{self.url}/rest/v1/{path}",
            headers={
                "apikey": self.key,
                "Authorization": f"Bearer {self.key}",
                "Accept": "application/json",
                "User-Agent": "ISR-SignGen/1.0",
            },
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            return json.loads(resp.read().decode("utf-8"))

    def admin_post(self, payload: dict):
        if not self.admin_token:
            return None
        req = urllib.request.Request(
            f"{self.url}/functions/v1/isr-sync-api",
            data=json.dumps(payload).encode("utf-8"),
            method="POST",
            headers={
                "Content-Type": "application/json",
                "x-isr-admin-token": self.admin_token,
                "User-Agent": "ISR-SignGen/1.0",
            },
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            return json.loads(resp.read().decode("utf-8"))

    def fetch_db(self) -> dict:
        lines = self.rest_get("lines?select=*&order=sort_order.asc,code.asc")
        stations = self.rest_get("stations?select=*")
        stops = self.rest_get("line_stations?select=*&order=line_code.asc,seq.asc")
        branches = self.rest_get("branches?select=*")
        throughs = self.rest_get("through_services?select=*")
        queue = self.rest_get("sign_generation_queue?select=*&status=eq.pending")

        all_lines_map = {}
        for l in lines:
            all_lines_map[l["code"]] = l
            all_lines_map[l["code"].lower()] = l
        stations_map = {s["station_key"]: s for s in stations}
        return {
            "lines": lines,
            "allLinesMap": all_lines_map,
            "stationsMap": stations_map,
            "stops": stops,
            "branches": branches,
            "throughs": throughs,
            "pendingQueue": queue,
        }


def build_line_bundle(db: dict, line_code: str) -> dict:
    line = db["allLinesMap"].get(line_code) or db["allLinesMap"].get(line_code.lower())
    if not line:
        raise KeyError(f"Line not found: {line_code}")
    code = line["code"]
    stops = [
        {
            "seq": x["seq"],
            "show_info": x.get("show_info", False),
            "custom_transfers": x.get("custom_transfers"),
            "station": db["stationsMap"].get(
                x["station_key"],
                {"station_key": x["station_key"], "name_en": x["station_key"], "name_alt": "", "line_codes": [code]},
            ),
        }
        for x in sorted([s for s in db["stops"] if s["line_code"] == code], key=lambda s: s["seq"])
    ]
    branches = []
    for b in db["branches"]:
        if b["line_code"] == code and b.get("enabled", True):
            b_copy = dict(b)
            b_copy["stations"] = [
                db["stationsMap"].get(sk, {"station_key": sk, "name_en": sk, "name_alt": "", "line_codes": [code]})
                for sk in (b.get("station_keys") or [])
            ]
            branches.append(b_copy)

    cur_keys = [s["station"]["station_key"] for s in stops]
    throughs = []
    for t in db["throughs"]:
        if t.get("enabled", True) and (t["line_a"] == code or t["line_b"] == code):
            is_line_a = (t["line_a"] == code)
            partner_code = t["line_b"] if is_line_a else t["line_a"]
            partner_line = db["allLinesMap"].get(partner_code)
            if not partner_line:
                continue
            partner_stops = [
                db["stationsMap"].get(
                    x["station_key"],
                    {"station_key": x["station_key"], "name_en": x["station_key"], "name_alt": "", "line_codes": [partner_code]},
                )
                for x in sorted([s for s in db["stops"] if s["line_code"] == partner_code], key=lambda s: s["seq"])
            ]
            if not cur_keys or not partner_stops:
                continue
            part_keys = [s["station_key"] for s in partner_stops]
            via_key = (t.get("via_station_key") or "").lower()
            cur_idx = cur_keys.index(via_key) if via_key in cur_keys else -1
            part_idx = part_keys.index(via_key) if via_key in part_keys else -1
            is_end = lambda idx, ln: idx == 0 or idx == ln - 1
            # Reject mid-line junctions (head-to-head terminal connections only! e.g. exclude O2 <-> O7 via Mise-Boku)
            if (0 < cur_idx < len(cur_keys) - 1) or (0 < part_idx < len(part_keys) - 1):
                continue
            if not is_end(cur_idx, len(cur_keys)) and not is_end(part_idx, len(part_keys)):
                continue

            # Determine which end of partner_stops connects to our line's terminal
            toward_partner_key = (t.get("toward_b_station_key") if is_line_a else t.get("toward_a_station_key")) or ""
            toward_partner_key = toward_partner_key.lower()
            notes_low = (t.get("notes") or "").lower()
            reverse_partner = False
            if part_idx == len(partner_stops) - 1:
                reverse_partner = True
            elif part_idx == 0:
                reverse_partner = False
            else:
                # Adjacent head-to-head terminals (via_key is on cur_line, not in part_keys):
                # e.g. O5 (Wang Tuen Ngai) <-> A7 (Origin is last stop, toward_b = Miraleaf Outpost)
                # e.g. O8 (Hoi Lung Wan) <-> O39 (Hydragon Bends is first stop, toward_a = Alberial)
                # e.g. O39 (Hydragon Bends) <-> O8 (Hoi Lung Wan is last stop, toward_b = Sculphora)
                if len(part_keys) > 1 and part_keys[-1] and part_keys[-1] in notes_low and part_keys[0] not in notes_low:
                    reverse_partner = True
                elif len(part_keys) > 1 and part_keys[0] and part_keys[0] in notes_low and part_keys[-1] not in notes_low:
                    reverse_partner = False
                elif toward_partner_key in part_keys:
                    tp_idx = part_keys.index(toward_partner_key)
                    # If traveling toward a stop closer to index 0, we enter at the far end (len - 1) and walk backwards
                    reverse_partner = tp_idx < (len(part_keys) - 1) / 2.0

            ordered_partner = list(reversed(partner_stops)) if reverse_partner else partner_stops
            if cur_idx == 0:
                attach_end = "start"
            elif cur_idx == len(cur_keys) - 1:
                attach_end = "end"
            else:
                # via_key is on partner line (e.g. O39 looking at O8 via Hoi Lung Wan):
                # check toward_self_key to see which end of our own line faces the junction
                toward_self_key = (t.get("toward_a_station_key") if is_line_a else t.get("toward_b_station_key")) or ""
                toward_self_key = toward_self_key.lower()
                if toward_self_key in cur_keys:
                    ts_idx = cur_keys.index(toward_self_key)
                    # Moving toward ts_idx from the junction -> junction is at the OPPOSITE end of cur_keys!
                    attach_end = "start" if ts_idx >= (len(cur_keys) - 1) / 2.0 else "end"
                else:
                    attach_end = "start"

            t_copy = dict(t)
            t_copy["partnerLine"] = {
                "code": partner_line["code"],
                "display_code": partner_line.get("display_code") or partner_line["code"],
                "name_en": partner_line.get("name_en") or "",
                "name_alt": partner_line.get("name_alt") or "",
                "color": partner_line.get("color") or "#00a84d",
                "fg_color": partner_line.get("fg_color") or "#ffffff",
                "is_isr": bool(partner_line.get("is_isr")),
            }
            t_copy["attachEnd"] = attach_end
            t_copy["stations"] = ordered_partner
            throughs.append(t_copy)

    # Keep only referenced lines in allLinesMap to keep JSON compact
    needed_codes = {code}
    for st in stops:
        for lc in st["station"].get("line_codes") or []:
            needed_codes.add(lc)
    for br in branches:
        for st in br["stations"]:
            for lc in st.get("line_codes") or []:
                needed_codes.add(lc)
    for th in throughs:
        needed_codes.add(th["partnerLine"]["code"])
        for st in th["stations"]:
            for lc in st.get("line_codes") or []:
                needed_codes.add(lc)
    slim_lines = {}
    for lc in needed_codes:
        li = db["allLinesMap"].get(lc) or db["allLinesMap"].get(lc.lower())
        if li:
            slim_lines[li["code"]] = {
                "code": li["code"],
                "display_code": li["display_code"],
                "name_en": li["name_en"],
                "name_alt": li["name_alt"],
                "color": li["color"],
                "fg_color": li["fg_color"],
                "is_isr": bool(li.get("is_isr")),
            }
            slim_lines[li["code"].lower()] = slim_lines[li["code"]]

    return {
        "line": line,
        "stops": stops,
        "allLinesMap": slim_lines,
        "branches": branches,
        "throughs": throughs,
    }


def compute_bundle_hash(bundle: dict) -> str:
    # Deterministic hash ignoring volatile timestamps / sign_hash
    l = bundle["line"]
    canonical = {
        "rules_v": 6,
        "line": {
            "code": l["code"],
            "display_code": l["display_code"],
            "github_folder": l["github_folder"],
            "name_en": l["name_en"],
            "name_alt": l["name_alt"],
            "color": l["color"],
            "fg_color": l["fg_color"],
            "second_lang": l.get("second_lang", "zh"),
        },
        "stops": [
            {
                "seq": s["seq"],
                "show_info": s["show_info"],
                "custom_transfers": s["custom_transfers"],
                "key": s["station"]["station_key"],
                "en": s["station"]["name_en"],
                "alt": s["station"]["name_alt"],
                "lines": sorted(s["station"].get("line_codes") or []),
            }
            for s in bundle["stops"]
        ],
        "interchanges": {
            k: v for k, v in sorted(bundle["allLinesMap"].items()) if k == v["code"]
        },
        "branches": [
            {
                "id": b["id"],
                "div": b["divergence_station_key"],
                "merge": b.get("merge_station_key"),
                "color": b.get("color"),
                "stops": [
                    (s["station_key"], s["name_en"], s["name_alt"], sorted(s.get("line_codes") or []))
                    for s in b["stations"]
                ],
            }
            for b in bundle["branches"]
        ],
        "throughs": [
            {
                "id": t["id"],
                "via": t["via_station_key"],
                "attachEnd": t.get("attachEnd"),
                "partner": t["partnerLine"]["code"],
                "partnerIsIsr": bool(t["partnerLine"].get("is_isr")),
                "color": t["partnerLine"].get("color"),
                "stops": [
                    (s["station_key"], s["name_en"], s["name_alt"], sorted(s.get("line_codes") or []))
                    for s in t["stations"]
                ],
            }
            for t in bundle["throughs"]
        ],
    }
    raw = json.dumps(canonical, sort_keys=True, ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()[:24]


# ---------------------------------------------------------------------------
# Pure-Python minimal RFC 6455 WebSocket + Chrome CDP renderer (fallback when
# Playwright is not installed locally on Windows)
# ---------------------------------------------------------------------------
class SimpleCDPWebSocket:
    def __init__(self, ws_url: str, timeout: float = 120.0):
        parsed = urllib.parse.urlparse(ws_url)
        host = parsed.hostname or "127.0.0.1"
        port = parsed.port or 80
        path = parsed.path or "/"
        if parsed.query:
            path += "?" + parsed.query
        self.sock = socket.create_connection((host, port), timeout=timeout)
        key = base64.b64encode(os.urandom(16)).decode("ascii")
        req = (
            f"GET {path} HTTP/1.1\r\n"
            f"Host: {host}:{port}\r\n"
            f"Upgrade: websocket\r\n"
            f"Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {key}\r\n"
            f"Sec-WebSocket-Version: 13\r\n\r\n"
        )
        self.sock.sendall(req.encode("ascii"))
        buf = b""
        while b"\r\n\r\n" not in buf:
            chunk = self.sock.recv(4096)
            if not chunk:
                raise RuntimeError("WebSocket handshake closed")
            buf += chunk
        header, rest = buf.split(b"\r\n\r\n", 1)
        if b"101" not in header.splitlines()[0]:
            raise RuntimeError(f"WebSocket handshake failed: {header!r}")
        self._buf = bytearray(rest)
        self._msg_id = 0

    def _recv_exact(self, n: int) -> bytes:
        while len(self._buf) < n:
            chunk = self.sock.recv(max(65536, n - len(self._buf)))
            if not chunk:
                raise RuntimeError("WebSocket closed unexpectedly")
            self._buf.extend(chunk)
        out = bytes(self._buf[:n])
        del self._buf[:n]
        return out

    def _send_text(self, text: str):
        payload = text.encode("utf-8")
        mask = os.urandom(4)
        header = bytearray([0x81])
        length = len(payload)
        if length < 126:
            header.append(0x80 | length)
        elif length < 65536:
            header.append(0x80 | 126)
            header.extend(struct.pack("!H", length))
        else:
            header.append(0x80 | 127)
            header.extend(struct.pack("!Q", length))
        header.extend(mask)
        masked = bytes(b ^ mask[i & 3] for i, b in enumerate(payload))
        self.sock.sendall(bytes(header) + masked)

    def _recv_message(self) -> str:
        fragments = []
        while True:
            b1, b2 = self._recv_exact(2)
            fin = (b1 & 0x80) != 0
            opcode = b1 & 0x0F
            masked = (b2 & 0x80) != 0
            length = b2 & 0x7F
            if length == 126:
                length = struct.unpack("!H", self._recv_exact(2))[0]
            elif length == 127:
                length = struct.unpack("!Q", self._recv_exact(8))[0]
            mask = self._recv_exact(4) if masked else None
            payload = self._recv_exact(length)
            if mask:
                payload = bytes(b ^ mask[i & 3] for i, b in enumerate(payload))
            if opcode == 0x8:
                raise RuntimeError("WebSocket closed by browser")
            if opcode == 0x9:  # ping -> pong
                continue
            if opcode in (0x1, 0x0):
                fragments.append(payload)
                if fin:
                    return b"".join(fragments).decode("utf-8")

    def call(self, method: str, params: dict = None):
        self._msg_id += 1
        mid = self._msg_id
        self._send_text(json.dumps({"id": mid, "method": method, "params": params or {}}))
        while True:
            msg = json.loads(self._recv_message())
            if msg.get("id") == mid:
                if "error" in msg:
                    raise RuntimeError(f"CDP {method} error: {msg['error']}")
                return msg.get("result", {})

    def close(self):
        try:
            self.sock.close()
        except Exception:
            pass


def find_local_browser() -> str:
    candidates = [
        os.environ.get("CHROME_BIN", ""),
        r"C:\Program Files\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
        r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
        r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
        shutil.which("google-chrome") or "",
        shutil.which("chromium") or "",
        shutil.which("chromium-browser") or "",
    ]
    for c in candidates:
        if c and os.path.exists(c):
            return c
    raise RuntimeError("No Chrome/Chromium/Edge binary found and Playwright is not installed.")


class SignGenRenderer:
    """Renders 5-Chunk PNG packs using the exact SignGen.html page."""

    def __init__(self, signgen_dir: pathlib.Path):
        self.signgen_dir = signgen_dir
        self._httpd = None
        self._http_thread = None
        self._pw = None
        self._browser = None
        self._page = None
        self._chrome_proc = None
        self._cdp = None
        self._tmp_profile = None
        self._port = 0

    def __enter__(self):
        # Start quiet static HTTP server for SignGen.html
        class QuietHandler(http.server.SimpleHTTPRequestHandler):
            def log_message(self, fmt, *args):
                pass

        handler = functools.partial(QuietHandler, directory=str(self.signgen_dir))
        self._httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
        self._port = self._httpd.server_address[1]
        self._http_thread = threading.Thread(target=self._httpd.serve_forever, daemon=True)
        self._http_thread.start()
        page_url = f"http://127.0.0.1:{self._port}/SignGen.html"

        try:
            from playwright.sync_api import sync_playwright
            self._pw = sync_playwright().start()
            self._browser = self._pw.chromium.launch(headless=True, args=["--no-sandbox"])
            self._page = self._browser.new_page(viewport={"width": 1600, "height": 900})
            self._page.goto(page_url, wait_until="domcontentloaded", timeout=60000)
            self._page.wait_for_function("() => Boolean(window.ISRSignEngine)", timeout=30000)
            return self
        except ImportError:
            pass

        # Fallback: direct headless Chrome CDP
        browser_bin = find_local_browser()
        sock = socket.socket()
        sock.bind(("127.0.0.1", 0))
        cdp_port = sock.getsockname()[1]
        sock.close()

        self._tmp_profile = tempfile.mkdtemp(prefix="isr_cdp_")
        self._chrome_proc = subprocess.Popen(
            [
                browser_bin,
                "--headless=new",
                "--no-sandbox",
                "--disable-dev-shm-usage",
                f"--remote-debugging-port={cdp_port}",
                f"--user-data-dir={self._tmp_profile}",
                "--disable-gpu",
                "--no-first-run",
                "--no-default-browser-check",
                page_url,
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )

        ws_url = None
        for _ in range(60):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{cdp_port}/json", timeout=2) as r:
                    targets = json.loads(r.read().decode("utf-8"))
                for t in targets:
                    if t.get("type") == "page" and t.get("webSocketDebuggerUrl"):
                        ws_url = t["webSocketDebuggerUrl"]
                        break
                if ws_url:
                    break
            except Exception:
                time.sleep(0.25)
        if not ws_url:
            raise RuntimeError("Failed to connect to headless Chrome CDP")

        self._cdp = SimpleCDPWebSocket(ws_url, timeout=180.0)
        self._cdp.call("Runtime.enable")
        # Wait until SignGen.html finishes initializing ISRSignEngine
        for _ in range(120):
            res = self._cdp.call("Runtime.evaluate", {"expression": "Boolean(window.ISRSignEngine)", "returnByValue": True})
            if res.get("result", {}).get("value") is True:
                break
            time.sleep(0.25)
        else:
            raise RuntimeError("Timed out waiting for SignGen.html window.ISRSignEngine")
        return self

    def render_line_5chunk_pngs(self, bundle: dict) -> list:
        payload_json = json.dumps(bundle, ensure_ascii=False)
        js = f"""
        (async () => {{
          const bundle = {payload_json};
          window.ISRSignEngine.loadLineFromSupabasePayload(bundle);
          const assets = await window.ISRSignEngine.generateAll5ChunkPngs({{ asBase64: true }});
          return assets;
        }})()
        """
        if self._page is not None:
            return self._page.evaluate(js)
        res = self._cdp.call(
            "Runtime.evaluate",
            {"expression": js, "awaitPromise": True, "returnByValue": True},
        )
        if "exceptionDetails" in res:
            raise RuntimeError(f"SignGen render exception: {res['exceptionDetails']}")
        return res.get("result", {}).get("value") or []

    def __exit__(self, exc_type, exc, tb):
        if self._browser:
            try:
                self._browser.close()
            except Exception:
                pass
        if self._pw:
            try:
                self._pw.stop()
            except Exception:
                pass
        if self._cdp:
            self._cdp.close()
        if self._chrome_proc:
            try:
                self._chrome_proc.terminate()
                self._chrome_proc.wait(timeout=5)
            except Exception:
                try:
                    self._chrome_proc.kill()
                except Exception:
                    pass
        if self._tmp_profile:
            shutil.rmtree(self._tmp_profile, ignore_errors=True)
        if self._httpd:
            self._httpd.shutdown()


# ---------------------------------------------------------------------------
# GitHub Atomic Uploader (works with GITHUB_TOKEN or Antigravity gh CLI!)
# ---------------------------------------------------------------------------
def find_gh_cmd() -> str:
    plugin_gh = pathlib.Path.home() / ".gemini" / "config" / "plugins" / "github" / "skills" / "github" / "scripts" / "gh.cmd"
    if plugin_gh.exists():
        return str(plugin_gh)
    return shutil.which("gh") or ""


class GitHubRepoClient:
    def __init__(self, owner: str, repo: str, branch: str = "main", token: str = ""):
        self.owner = owner
        self.repo = repo
        self.branch = branch
        self.token = token
        self.gh_cmd = find_gh_cmd() if not token else ""

    def api(self, method: str, endpoint: str, body: dict = None):
        if self.token:
            url = f"https://api.github.com/{endpoint.lstrip('/')}"
            data = json.dumps(body).encode("utf-8") if body is not None else None
            req = urllib.request.Request(
                url,
                data=data,
                method=method,
                headers={
                    "Authorization": f"Bearer {self.token}",
                    "Accept": "application/vnd.github+json",
                    "X-GitHub-Api-Version": "2022-11-28",
                    "User-Agent": "ISR-SignGen/1.0",
                    "Content-Type": "application/json",
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=60) as resp:
                    return json.loads(resp.read().decode("utf-8"))
            except urllib.error.HTTPError as e:
                err_txt = e.read().decode("utf-8", errors="replace")
                raise RuntimeError(f"GitHub API {method} {endpoint} HTTP {e.code}: {err_txt}") from e

        if not self.gh_cmd:
            raise RuntimeError("Neither GITHUB_TOKEN nor gh CLI is available for GitHub upload.")

        cmd = [self.gh_cmd, "api", "-X", method, endpoint.lstrip("/")]
        stdin_bytes = None
        if body is not None:
            cmd.extend(["--input", "-"])
            stdin_bytes = json.dumps(body).encode("utf-8")
        proc = subprocess.run(cmd, input=stdin_bytes, capture_output=True, timeout=120)
        if proc.returncode != 0:
            raise RuntimeError(f"gh api {method} {endpoint} failed: {proc.stderr.decode('utf-8', errors='replace')}")
        return json.loads(proc.stdout.decode("utf-8"))

    def get_branch_tree(self):
        ref = self.api("GET", f"repos/{self.owner}/{self.repo}/git/ref/heads/{self.branch}")
        commit_sha = ref["object"]["sha"]
        commit = self.api("GET", f"repos/{self.owner}/{self.repo}/git/commits/{commit_sha}")
        base_tree_sha = commit["tree"]["sha"]
        tree = self.api("GET", f"repos/{self.owner}/{self.repo}/git/trees/{base_tree_sha}?recursive=1")
        existing = {item["path"]: item["sha"] for item in tree.get("tree", []) if item.get("type") == "blob"}
        return commit_sha, base_tree_sha, existing

    def commit_files_atomic(self, files: dict, message: str) -> tuple:
        """
        files: { "O29/Line.png": bytes, ... }
        Returns (new_commit_sha, uploaded_count, blob_shas_map)
        """
        parent_sha, base_tree_sha, existing = self.get_branch_tree()
        tree_entries = []
        blob_shas = {}
        to_upload = []

        for path, raw_bytes in sorted(files.items()):
            local_sha = git_blob_sha1(raw_bytes)
            if existing.get(path) == local_sha:
                blob_shas[path] = local_sha
            else:
                to_upload.append((path, raw_bytes))

        if not to_upload:
            return parent_sha, 0, blob_shas

        print(f"Uploading {len(to_upload)} changed PNG blob(s) ({len(files) - len(to_upload)} unchanged skipped)...", flush=True)

        def _upload_one(item):
            path, raw_bytes = item
            b64 = base64.b64encode(raw_bytes).decode("ascii")
            last_err = None
            for attempt in range(4):
                try:
                    blob = self.api(
                        "POST",
                        f"repos/{self.owner}/{self.repo}/git/blobs",
                        {"content": b64, "encoding": "base64"},
                    )
                    return path, blob["sha"]
                except Exception as exc:
                    last_err = exc
                    time.sleep(1.5 * (attempt + 1))
            raise last_err

        workers = min(6, max(1, len(to_upload)))
        done_count = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            for path, sha in pool.map(_upload_one, to_upload):
                blob_shas[path] = sha
                tree_entries.append({"path": path, "mode": "100644", "type": "blob", "sha": sha})
                done_count += 1
                if done_count % 50 == 0 or done_count == len(to_upload):
                    print(f"  -> Uploaded {done_count}/{len(to_upload)} blobs", flush=True)

        new_tree = self.api(
            "POST",
            f"repos/{self.owner}/{self.repo}/git/trees",
            {"base_tree": base_tree_sha, "tree": tree_entries},
        )
        new_commit = self.api(
            "POST",
            f"repos/{self.owner}/{self.repo}/git/commits",
            {"message": message, "tree": new_tree["sha"], "parents": [parent_sha]},
        )
        self.api(
            "PATCH",
            f"repos/{self.owner}/{self.repo}/git/refs/heads/{self.branch}",
            {"sha": new_commit["sha"], "force": False},
        )
        return new_commit["sha"], len(to_upload), blob_shas


# ---------------------------------------------------------------------------
# Main orchestration
# ---------------------------------------------------------------------------
def run_generation(
    target_lines: list = None,
    generate_all: bool = False,
    dry_run: bool = False,
    out_dir: str = "",
    git_push: bool = False,
    source: str = "manual_cli",
    progress_cb=None,
) -> dict:
    env = load_env(ROOT / ".env")
    sb_url = env.get("SUPABASE_URL", "https://mkyqzgfpqebjmmqvdfmk.supabase.co")
    sb_key = env.get("SUPABASE_PUBLISHABLE_KEY", "sb_publishable_0TY9MLRf3I95NseW-EhJEg_EIFx3-Un")
    admin_tok = env.get("ISR_ADMIN_TOKEN", "")
    gh_owner = env.get("GITHUB_OWNER", "AP0722")
    gh_repo = env.get("GITHUB_REPO", "ISR")
    gh_branch = env.get("GITHUB_BRANCH", "main")
    gh_token = env.get("GITHUB_TOKEN", "")

    def log(msg):
        print(msg, flush=True)
        if progress_cb:
            progress_cb(msg)

    sb = SupabaseClient(sb_url, sb_key, admin_tok)
    log("Fetching ISR transit database from Supabase...")
    db = sb.fetch_db()

    pending_codes = {q["line_code"] for q in db["pendingQueue"]}
    isr_lines = [l for l in db["lines"] if l.get("is_isr") and l.get("sign_enabled", True)]

    bundles = {}
    hashes = {}
    selected = []

    if target_lines:
        wanted = {c.strip().lower() for c in target_lines if c.strip()}
        for l in isr_lines:
            if l["code"].lower() in wanted or l["github_folder"].lower() in wanted:
                b = build_line_bundle(db, l["code"])
                if not b["stops"]:
                    log(f"Skipping {l['code']} (0 stations in database)")
                    continue
                bundles[l["code"]] = b
                hashes[l["code"]] = compute_bundle_hash(b)
                selected.append(l["code"])
    else:
        for l in isr_lines:
            b = build_line_bundle(db, l["code"])
            if not b["stops"]:
                continue
            h = compute_bundle_hash(b)
            if generate_all or l["code"] in pending_codes or l.get("sign_hash") != h:
                bundles[l["code"]] = b
                hashes[l["code"]] = h
                selected.append(l["code"])

    if not selected:
        log("All ISR lines are already up to date — nothing to regenerate.")
        return {"ok": True, "lines": [], "files_rendered": 0, "files_uploaded": 0, "commit_sha": None}

    log(f"Selected {len(selected)} ISR line(s) for 5-Chunk PNG generation: {', '.join(selected)}")

    all_files_bytes = {}
    assets_by_line = {}
    total_rendered = 0

    # Local image mirror directory (ISR_General_File/image/<Line>/<File>.png)
    # Automatically overwrites old local copies whenever new PNGs are generated locally!
    local_image_dir = None
    if out_dir:
        local_image_dir = pathlib.Path(out_dir)
    elif not git_push and (ROOT / "SignGen.html").exists():
        local_image_dir = ROOT / "image"

    signgen_dir = ROOT if (ROOT / "SignGen.html").exists() else pathlib.Path(__file__).resolve().parent
    with SignGenRenderer(signgen_dir) as renderer:
        for code in selected:
            bundle = bundles[code]
            folder = bundle["line"]["github_folder"]
            log(f"Rendering 5-Chunk PNGs for {code} ({bundle['line']['name_en']}) -> {folder}/ ...")
            rendered = renderer.render_line_5chunk_pngs(bundle)
            line_assets = []
            for item in rendered:
                raw_bytes = base64.b64decode(item["base64"])
                gh_path = f"{folder}/{item['file_name']}"
                all_files_bytes[gh_path] = raw_bytes
                total_rendered += 1

                if local_image_dir is not None:
                    dest = local_image_dir / folder / item["file_name"]
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    new_sha = git_blob_sha1(raw_bytes)
                    if not dest.exists() or git_blob_sha1(dest.read_bytes()) != new_sha:
                        tmp = dest.with_suffix(".png.tmp")
                        tmp.write_bytes(raw_bytes)
                        tmp.replace(dest)

                line_assets.append({
                    "line_code": code,
                    "github_folder": folder,
                    "file_name": item["file_name"],
                    "asset_type": item["asset_type"],
                    "station_key": item.get("station_key"),
                    "direction": item.get("direction"),
                    "arrow_dir": item.get("arrow_dir"),
                    "platform_num": item.get("platform_num"),
                    "github_path": gh_path,
                    "raw_url": f"https://raw.githubusercontent.com/{gh_owner}/{gh_repo}/{gh_branch}/{gh_path}",
                    "sha": git_blob_sha1(raw_bytes),
                    "content_hash": hashlib.sha256(raw_bytes).hexdigest()[:16],
                })
            assets_by_line[code] = line_assets
            log(f"  -> Rendered {len(line_assets)} PNGs for {code}")

    commit_sha = None
    uploaded_count = 0
    blob_shas = {}
    if dry_run:
        log(f"[DRY RUN] Rendered {total_rendered} PNGs across {len(selected)} line(s). Skipped GitHub upload.")
    elif git_push:
        repo_root = pathlib.Path.cwd()
        msg = f"Auto-sync ISR 5-chunk PNG signs ({', '.join(selected[:8])}{'...' if len(selected) > 8 else ''})"
        changed_paths = []
        for gh_path, raw_bytes in sorted(all_files_bytes.items()):
            dest = repo_root / gh_path
            dest.parent.mkdir(parents=True, exist_ok=True)
            new_sha = git_blob_sha1(raw_bytes)
            blob_shas[gh_path] = new_sha
            if not dest.exists() or git_blob_sha1(dest.read_bytes()) != new_sha:
                dest.write_bytes(raw_bytes)
                changed_paths.append(gh_path)
        uploaded_count = len(changed_paths)
        if changed_paths:
            log(f"Staging {uploaded_count} changed PNG(s) via git...")
            subprocess.run(["git", "config", "user.name", "ISR Sign Bot"], check=True)
            subprocess.run(["git", "config", "user.email", "isr-bot@users.noreply.github.com"], check=True)
            # Add folders touched
            folders = sorted({p.split("/", 1)[0] for p in changed_paths})
            subprocess.run(["git", "add", "--"] + folders, check=True)
            subprocess.run(["git", "commit", "-m", msg], check=True)
            subprocess.run(["git", "push", "origin", f"HEAD:{gh_branch}"], check=True)
            commit_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
            log(f"Pushed {uploaded_count} changed PNG(s) -> {commit_sha[:12]}")
        else:
            commit_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
            log(f"All {total_rendered} rendered PNGs matched working tree (0 changes needed).")
    else:
        gh = GitHubRepoClient(gh_owner, gh_repo, gh_branch, gh_token)
        msg = f"Auto-sync ISR 5-chunk PNG signs ({', '.join(selected[:8])}{'...' if len(selected) > 8 else ''})"
        log(f"Uploading changed PNGs to {gh_owner}/{gh_repo} ({gh_branch})...")
        commit_sha, uploaded_count, blob_shas = gh.commit_files_atomic(all_files_bytes, msg)
        if uploaded_count > 0:
            log(f"Committed {uploaded_count} changed PNG(s) -> {commit_sha[:12]}")
        else:
            log(f"All {total_rendered} rendered PNGs matched existing GitHub blobs (0 changes needed).")

    if not dry_run and admin_tok:
        for code in selected:
            for a in assets_by_line[code]:
                if a["github_path"] in blob_shas:
                    a["sha"] = blob_shas[a["github_path"]]
            sb.admin_post({
                "action": "upsert_sign_assets",
                "line_code": code,
                "sign_hash": hashes[code],
                "commit_sha": commit_sha or "",
                "assets": assets_by_line[code],
            })
        sb.admin_post({
            "action": "log_sync",
            "sync_type": "sign_upload",
            "source": source,
            "status": "success",
            "lines_affected": selected,
            "files_uploaded": uploaded_count,
            "message": f"Generated {total_rendered} 5-chunk PNGs for {', '.join(selected)}; uploaded {uploaded_count} changed files to {gh_owner}/{gh_repo}.",
            "details": {"commit_sha": commit_sha, "rendered": total_rendered, "uploaded": uploaded_count},
        })
        log("Updated Supabase sign_assets, sign_hash, and sync_logs.")

    return {
        "ok": True,
        "lines": selected,
        "files_rendered": total_rendered,
        "files_uploaded": uploaded_count,
        "commit_sha": commit_sha,
    }


def main():
    parser = argparse.ArgumentParser(description="Generate 5-Chunk PNG ISR signs from Supabase and upload to GitHub.")
    parser.add_argument("--lines", default="", help="Comma-separated ISR line codes (e.g. O29,O30). Omit for changed lines.")
    parser.add_argument("--all", action="store_true", help="Regenerate ALL active ISR lines with stations.")
    parser.add_argument("--dry-run", action="store_true", help="Render PNGs without pushing to GitHub or updating Supabase.")
    parser.add_argument("--out-dir", default="", help="Optional local folder to save rendered PNGs.")
    parser.add_argument("--git-push", action="store_true", help="Write PNGs into local git checkout and git commit+push (fast for CI).")
    parser.add_argument("--source", default="manual_cli", help="Source label for sync_logs.")
    args = parser.parse_args()

    target = [x.strip() for x in args.lines.split(",") if x.strip()] if args.lines else None
    result = run_generation(
        target_lines=target,
        generate_all=args.all,
        dry_run=args.dry_run,
        out_dir=args.out_dir,
        git_push=args.git_push,
        source=args.source,
    )
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
