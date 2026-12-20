"""Fixtures for the soak and compatibility tests: processes, temp dirs, ports, HTTP, /proc stats.

(The end-to-end tests use ``harness.py``; both build on ``bench/common.py``.)

The witness processes are started from files written by the Python daemon (keys,
registries), exactly as ``bench/common.py`` does; ``Cluster`` and ``manual_spend`` are
re-exported from there. ``Daemon`` runs one witness or standby member of either kind
from explicit files (used where two processes must share a key, e.g. wire twins).
"""

import atexit
import json
import os
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)


from tests.integration.harness import common  # noqa: E402  (bench/common.py, loaded once)
Cluster = common.Cluster
manual_spend = common.manual_spend
RUST_BIN = common.RUST_BIN
witnessd = common.witnessd
env = common._env

KEEP = os.environ.get("SIGIL_KEEP") == "1"


def rust_available() -> bool:
    return os.path.isfile(RUST_BIN) and os.access(RUST_BIN, os.X_OK)


# Skip without the Rust binary, unless SIGIL_REQUIRE_RUST=1 (CI), where the tests then fail.
requires_rust = unittest.skipUnless(rust_available() or os.environ.get("SIGIL_REQUIRE_RUST") == "1",
                                    f"Rust witness not built ({RUST_BIN}): "
                                    "cargo build --release --locked --manifest-path rust/Cargo.toml")


_HELD: dict = {}          # port -> the socket reserving it, oldest first
_HELD_LOCK = threading.Lock()
_HELD_MAX = 512           # more than any one test run keeps live; the oldest is let go beyond this


def _release_held() -> None:
    for s in list(_HELD.values()):
        s.close()
    _HELD.clear()


atexit.register(_release_held)


def free_port(host: str = "127.0.0.1") -> int:
    """A port nobody else will be handed, held until the process ends (or the 512th later call).

    Picking a free port, closing it and binding it later races with every other process on the
    machine (another test's ``bind(0)``, an outgoing connection's ephemeral port). The socket here
    stays bound, with ``SO_REUSEADDR`` and never listening, so the OS gives the port to no one
    else; a daemon that binds it as the daemons do (``SO_REUSEADDR``, as ``http.server`` and
    Rust's ``TcpListener`` set it on Linux) can still bind and listen on it. The same port is never
    returned twice by this function. ``port_in_use_error`` and ``Daemon.start`` cover what is left
    (a process that binds the port without ``SO_REUSEADDR``).
    """
    while True:
        s = socket.socket()
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind((host, 0))
        port = s.getsockname()[1]
        with _HELD_LOCK:
            if port not in _HELD:
                _HELD[port] = s
                while len(_HELD) > _HELD_MAX:
                    _HELD.pop(next(iter(_HELD))).close()
                return port
        s.close()


def release_port(port: int) -> None:
    """Let go of a port ``free_port`` held (a test that needs to bind it itself)."""
    with _HELD_LOCK:
        s = _HELD.pop(port, None)
    if s is not None:
        s.close()


def port_in_use_error(text: str) -> bool:
    """Whether a daemon's output says its listen address was already taken (Python or Rust wording)."""
    low = text.lower()
    return "address already in use" in low or "os error 98" in low or "errno 98" in low


def make_tmpdir(case, prefix: str) -> str:
    """A temp directory removed when the test (or class, for a class) finishes."""
    d = tempfile.mkdtemp(prefix=f"sigil-it-{prefix}-")
    if not KEEP:
        add = case.addClassCleanup if isinstance(case, type) else case.addCleanup
        add(shutil.rmtree, d, ignore_errors=True)
    return d


def du(path: str) -> int:
    """Bytes used by ``path`` (a file, or a directory recursively); 0 if missing."""
    if os.path.isfile(path):
        return os.path.getsize(path)
    total = 0
    for dirpath, _dirs, files in os.walk(path):
        for f in files:
            try:
                total += os.path.getsize(os.path.join(dirpath, f))
            except OSError:
                pass
    return total


def store_bytes(path: str) -> int:
    """A witness store's size on disk: the redb file, or the SQLite file plus its WAL."""
    return sum(du(path + ext) for ext in ("", "-wal", "-shm"))


# ------------------------------------------------------------------ /proc

def proc_stats(pid: int) -> dict | None:
    """RSS (bytes), threads and open file descriptors of a live process (Linux /proc)."""
    try:
        with open(f"/proc/{pid}/status") as f:
            status = dict(line.split(":", 1) for line in f if ":" in line)
        fds = len(os.listdir(f"/proc/{pid}/fd"))
    except (FileNotFoundError, ProcessLookupError, PermissionError):
        return None
    if "VmRSS" not in status:  # a zombie: it exited (e.g. stopped by a rotation) and is not reaped yet
        return None
    return {"rss": int(status["VmRSS"].split()[0]) * 1024, "threads": int(status["Threads"]), "fds": fds}


def percentiles(xs: list, ps=(50, 95, 99)) -> dict:
    if not xs:
        return {f"p{p}": None for p in ps} | {"n": 0}
    s = sorted(xs)
    out = {f"p{p}": s[min(len(s) - 1, int(round(p / 100 * (len(s) - 1))))] for p in ps}
    out["n"] = len(s)
    out["mean"] = statistics.fmean(s)
    return out


# ------------------------------------------------------------------ HTTP

def http(url: str, path: str, body=None, *, raw: bytes | None = None, method: str | None = None,
         headers: dict | None = None, timeout: float = 10) -> tuple[int, dict | None, dict]:
    """One request; returns ``(status, parsed JSON or None, headers with lower-case names)``. Never raises on HTTP errors."""
    data = raw if raw is not None else (None if body is None else json.dumps(body).encode())
    method = method or ("GET" if data is None else "POST")
    req = urllib.request.Request(url + path, data=data, method=method,
                                 headers={"Content-Type": "application/json", **(headers or {})})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            code, text, hdrs = r.status, r.read(), {k.lower(): v for k, v in r.headers.items()}
    except urllib.error.HTTPError as e:
        code, text, hdrs = e.code, e.read(), {k.lower(): v for k, v in e.headers.items()}
    except urllib.error.URLError as e:
        if not isinstance(e.reason, (BrokenPipeError, ConnectionResetError)) or data is None:
            raise
        # A server may answer an oversized body and close before we finish sending it:
        # send what it takes, then read the reply it already wrote.
        code, text, hdrs = _send_then_read(url + path, method, data, headers or {}, timeout)
    try:
        return code, json.loads(text), hdrs
    except ValueError:
        return code, None, hdrs


def _send_then_read(url: str, method: str, data: bytes, headers: dict, timeout: float):
    import socket
    from http.client import HTTPResponse
    from urllib.parse import urlsplit
    u = urlsplit(url)
    sock = socket.create_connection((u.hostname, u.port), timeout=timeout)
    try:
        head = [f"{method} {u.path or '/'} HTTP/1.1", f"Host: {u.netloc}", "Connection: close",
                f"Content-Length: {len(data)}", "Content-Type: application/json"]
        head += [f"{k}: {v}" for k, v in headers.items() if k.lower() not in ("content-type", "host")]
        try:
            sock.sendall(("\r\n".join(head) + "\r\n\r\n").encode() + data)
        except (BrokenPipeError, ConnectionResetError):
            pass
        resp = HTTPResponse(sock)
        resp.begin()
        return resp.status, resp.read(), {k.lower(): v for k, v in resp.getheaders()}
    finally:
        sock.close()


def wait_http(url: str, timeout: float = 30, proc: subprocess.Popen | None = None, log: str | None = None) -> None:
    deadline = time.monotonic() + timeout
    while True:
        if proc is not None and proc.poll() is not None:
            tail = ""
            if log and os.path.exists(log):
                with open(log, errors="replace") as f:
                    tail = f.read()[-2000:]
            raise RuntimeError(f"process exited with {proc.returncode}: {tail}")
        try:
            with urllib.request.urlopen(url + "/v0/info", timeout=1) as r:
                if json.loads(r.read())["ok"]["pk"]:
                    return
        except OSError:
            pass
        if time.monotonic() > deadline:
            raise TimeoutError(f"{url} did not come up")
        time.sleep(0.02)


# ------------------------------------------------------------------ daemons

class Daemon:
    """One witness (``role="witness"``) or standby member (``role="standby"``) process."""

    def __init__(self, kind: str, key: str, registry: str, cid: str, store: str, log: str, *,
                 role: str = "witness", args: list | None = None, host: str = "127.0.0.1", port: int | None = None):
        self.kind, self.key, self.registry, self.cid = kind, key, registry, cid
        self.store, self.log, self.role, self.host = store, log, role, host
        self.args = list(args or [])
        self.port = port or free_port(host)
        self.proc: subprocess.Popen | None = None
        self.initialised = False
        self.served = False

    @property
    def url(self) -> str:
        return f"http://{self.host}:{self.port}"

    @property
    def admin_port(self) -> int | None:
        return int(self.args[self.args.index("--admin-port") + 1]) if "--admin-port" in self.args else None

    def command(self) -> list:
        sub = "standby" if self.role == "standby" else "run"
        common_args = [sub, "--key", self.key, "--registry", self.registry, "--constellation", self.cid,
                       "--store", self.store, "--host", self.host, "--port", str(self.port), *self.args]
        if self.kind == "rust":
            return [RUST_BIN, *common_args]
        return [sys.executable, "-m", "sigil.witnessd", *common_args]

    def init_command(self) -> list:
        """``init-store`` for this daemon's key and store; ``--adopt`` / ``--wait`` / ``--stamps`` in
        ``args`` choose how it joins (they are only accepted by ``init-store`` and ignored by ``run``)."""
        cmd = ["init-store", "--key", self.key, "--registry", self.registry, "--constellation", self.cid,
               "--store", self.store]
        if self.role == "standby":
            cmd += ["--standby"] + (["--wait"] if "--wait" in self.args else [])
        else:
            cmd += (["--adopt"] if "--adopt" in self.args else []) + (["--stamps"] if "--stamps" in self.args and "--init-stamps" not in self.args else [])
        return [RUST_BIN, *cmd] if self.kind == "rust" else [sys.executable, "-m", "sigil.witnessd", *cmd]

    def init(self) -> "Daemon":
        """The one-time first-start step (a store is only ever created here)."""
        subprocess.run(self.init_command(), env=env(), cwd=ROOT, check=True, capture_output=True, text=True)
        self.initialised = True
        return self

    def start(self, wait: bool = True) -> "Daemon":
        # A daemon object whose store does not exist yet is on its first start. One that was initialised
        # (or started) and then lost its store is NOT re-initialised: it must be refused.
        if not self.initialised and not os.path.lexists(self.store):
            self.init()
        self.initialised = True
        for attempt in range(8):
            with open(self.log, "a") as log:
                self.proc = subprocess.Popen(self.command(), env=env(), cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                                             stdin=subprocess.DEVNULL)
            if not wait:
                return self
            try:
                wait_http(self.url, proc=self.proc, log=self.log)
                self.served = True
                return self
            except RuntimeError as exc:
                # The port was picked earlier and taken since (by a process that binds without
                # SO_REUSEADDR, so the hold in ``free_port`` did not stop it): on the first start only,
                # move the daemon, as ``tests/desk_support.py`` does. A restart keeps its port.
                if self.served or attempt == 7 or not port_in_use_error(str(exc)):
                    raise
                self.proc = None
                self.port = free_port(self.host)
                if "--admin-port" in self.args:
                    self.args[self.args.index("--admin-port") + 1] = str(free_port(self.host))
        raise AssertionError("unreachable")

    def stop(self, sig: int = signal.SIGTERM, timeout: float = 15) -> int | None:
        p, self.proc = self.proc, None
        if p is None:
            return None
        if p.poll() is None:
            try:
                p.send_signal(sig)
            except ProcessLookupError:
                pass
        try:
            return p.wait(timeout)
        except subprocess.TimeoutExpired as exc:
            try:
                with open(self.log, errors="replace") as log:
                    tail = log.read()[-4096:]
            except OSError as read_exc:
                tail = f"<unavailable: {read_exc}>"
            p.kill()
            p.wait()
            raise RuntimeError(f"{self.kind} {self.role} did not exit within {timeout}s after "
                               f"{signal.Signals(sig).name}; daemon log tail:\n{tail}") from exc

    @property
    def pid(self) -> int:
        return self.proc.pid


def run_cli(cmd: list, timeout: float = 30) -> subprocess.CompletedProcess:
    """Run a daemon command expected to exit on its own (bad configs); captures output."""
    return subprocess.run(cmd, env=env(), cwd=ROOT, capture_output=True, text=True, timeout=timeout,
                          stdin=subprocess.DEVNULL)


def daemon_cmd(kind: str, *args: str) -> list:
    return [RUST_BIN, *args] if kind == "rust" else [sys.executable, "-m", "sigil.witnessd", *args]


def new_constellation(d: str, name: str, n: int = 4, *, committee: int = 0, dead_man: int | None = None) -> dict:
    """Keys (and committee keys) plus a genesis charter in ``d/registry.json``."""
    os.makedirs(os.path.join(d, "keys"), exist_ok=True)
    reg = os.path.join(d, "registry.json")
    keys = [os.path.join(d, "keys", f"{name}-{i}.json") for i in range(n)]
    for k in keys:
        witnessd("keygen", "--out", k)
    ckeys = [os.path.join(d, "keys", f"{name}-k{i}.json") for i in range(committee)]
    for k in ckeys:
        witnessd("keygen", "--out", k)
    succ = ["--committee", *(k[:-5] + ".pub" for k in ckeys), "--dead-man", str(dead_man)] if ckeys else []
    cid = witnessd("genesis", "--name", name, "--out", reg, "--keys", *(k[:-5] + ".pub" for k in keys), *succ)
    return {"cid": cid, "keys": keys, "committee": ckeys, "registry": reg}


def write_token(d: str) -> tuple[str, str]:
    token = os.urandom(16).hex()
    path = os.path.join(d, "admin.token")
    with open(path, "w") as f:
        f.write(token + "\n")
    return token, path
