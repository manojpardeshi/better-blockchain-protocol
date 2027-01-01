"""Witness, standby and Byzantine processes behind fault proxies, with crash, clock and disk faults.

``ChaosCluster`` extends ``bench/common.Cluster`` (keys and charters made by the Python
daemon, each process a ``sigil-witness`` or ``python -m sigil.witnessd``) with:

* a ``FaultProxy`` in front of every process for wallets and operators (``url``), and a
  second one in front of every witness for the standby members' heartbeat probes
  (``probe_url``), so standby members and witnesses can be partitioned apart while wallets
  still reach both;
* process kinds beyond ``rust`` and ``python``: ``byz:<modes>`` (``byzantine.py``),
  ``mutant:<name>`` (``mutant.py``) and ``rustm:<name>`` (``rust_mutants.py``);
* a per-process wall-clock offset (``set_skew``) through the ``skewclock.c`` LD_PRELOAD shim;
* SIGKILL at any moment, from the harness or from a proxy kill hook, and restart on the same
  store and port;
* disk-full episodes: the store on its own tiny tmpfs that is filled up (root only), or else
  RLIMIT_FSIZE pinned to the store's current size so no file can grow.
"""

import os
import random
import shutil
import signal
import subprocess
import sys
import threading
import time
import urllib.request

from sigil.server import tls_client_context

from .proxy import FaultProxy

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(ROOT, "bench"))
from common import RUST_BIN, Cluster, free_port  # noqa: E402

TOKEN = "chaos-admin-token"
RUST_MUTANT_BINS: dict = {}   # mutation name -> mutated sigil-witness binary (rust_mutants.build)


def build_skew_shim(out_dir: str) -> str | None:
    """Compile ``skewclock.c`` into ``out_dir``; None if no C compiler works."""
    so = os.path.join(out_dir, "skewclock.so")
    for cc in ("cc", "gcc", "clang"):
        if shutil.which(cc) is None:
            continue
        r = subprocess.run([cc, "-shared", "-fPIC", "-O2", "-o", so, os.path.join(HERE, "skewclock.c"), "-ldl"],
                           capture_output=True)
        if r.returncode == 0:
            return so
    return None


def tmpfs_available(probe_dir: str) -> bool:
    """Can we mount a tmpfs (root, CAP_SYS_ADMIN)? Leaves nothing mounted."""
    if os.geteuid() != 0 or shutil.which("mount") is None:
        return False
    os.makedirs(probe_dir, exist_ok=True)
    r = subprocess.run(["mount", "-t", "tmpfs", "-o", "size=64k", "chaos-probe", probe_dir], capture_output=True)
    if r.returncode != 0:
        return False
    subprocess.run(["umount", "-l", probe_dir], capture_output=True)
    return True


class ChaosCluster(Cluster):
    def __init__(self, directory: str, observer, seed: int, *, skew_so: str | None, client_timeout: float):
        super().__init__(directory)
        self.observer = observer
        self.rng = random.Random(seed ^ 0x5EED)
        self.seed = seed
        self.skew_so = skew_so
        self.client_timeout = client_timeout
        self.proxies: dict[int, FaultProxy] = {}
        self.probes: dict[int, FaultProxy] = {}
        self.skew: dict[int, int] = {}
        self.max_abs_skew: dict[int, int] = {}
        self.lock = threading.RLock()
        self.down: set[int] = set()        # killed and not (yet) restarted
        self.retired: set[int] = set()     # never restarted by the chaos thread again
        self.mounts: list[str] = []
        self.disk_full: dict[int, str] = {}  # i -> "tmpfs" | "fsize"
        self.kills = 0
        self.moved_ports = 0               # processes moved to a new port because theirs was taken
        self.rogue: set = set()            # TLS mode: processes holding a certificate of the rogue CA now
        self.rogue_ever: set = set()       # ... and ever
        self.tls = None                    # mode_tls.TlsPlan when the whole cluster speaks HTTPS
        self.admin_proxies: dict[int, FaultProxy] = {}   # TLS mode: the operator listener of each process
        self.admin_urls: dict[str, str] = {}             # TLS mode: public (proxy) URL -> admin (proxy) URL
        self.token_file = os.path.join(self.dir, "admin.token")
        with open(self.token_file, "w") as f:
            f.write(TOKEN + "\n")
        os.makedirs(os.path.join(self.dir, "skew"), exist_ok=True)

    # ------------------------------------------------------------ addressing

    def _taken(self) -> set:
        return ({w["port"] for w in self.witnesses} | {w["admin_port"] for w in self.witnesses if "admin_port" in w}
                | {p.port for p in self.all_proxies()})

    def _fix_ports(self) -> None:
        """``free_port`` only says a port is free *now*: a later proxy, or a process that is down
        at the moment, may hold it. Give every process a port no other process or proxy uses."""
        with self.lock:
            used = {p.port for p in self.all_proxies()} | {w["admin_port"] for w in self.witnesses if "admin_port" in w}
            for w in self.witnesses:
                while w["port"] in used:
                    w["port"] = free_port(self.host)
                used.add(w["port"])
            if self.tls is not None:   # the operator listener's port, never shared with anything else
                admin = {w["admin_port"] for w in self.witnesses if "admin_port" in w}
                for w in self.witnesses:
                    if "admin_port" not in w:
                        while True:
                            port = free_port(self.host)
                            if port not in used and port not in admin:
                                break
                        w["admin_port"] = port
                        admin.add(port)
                        used.add(port)

    def _port(self) -> int:
        """A port no witness, proxy or operator listener of this cluster has (see ``_fix_ports``)."""
        while True:
            p = super()._port()
            if p not in {w["admin_port"] for w in self.witnesses if "admin_port" in w}:
                return p

    def create(self, *a, **kw):
        cid = super().create(*a, **kw)
        self._fix_ports()
        return cid

    def add_members(self, *a, **kw):
        out = super().add_members(*a, **kw)
        self._fix_ports()
        return out

    def add_standbys(self, *a, **kw):
        # The chaos thread must not select a standby before _start_new has created
        # its proxy and started its process. Unlike add_members, the base method
        # does not mark newly appended standbys as pending.
        with self.lock:
            out = super().add_standbys(*a, **kw)
            for i in out:
                self.witnesses[i]["pending"] = True
            self._fix_ports()
            return out

    def _new_proxy(self, name: str, i: int, seed: int, admin: bool = False) -> FaultProxy:
        w = self.witnesses[i]
        tls = None
        if self.tls is not None:
            cert, key, label = self.tls.cert_of(w)
            tls = {"cert": cert, "key": key, "label": label, "upstream_ca": self.tls.bundle}
        port = w["admin_port"] if admin and not w["kind"].startswith(("byz:", "byzk:")) else w["port"]
        while True:
            p = FaultProxy(name, (self.host, port), self.observer, seed, client_timeout=self.client_timeout, tls=tls)
            if p.port not in self._taken():
                return p
            p.stop()

    def _ensure_proxies(self, i: int) -> None:
        with self.lock:
            if i in self.proxies:
                return
            w = self.witnesses[i]
            self.proxies[i] = self._new_proxy(w["name"], i, self.seed * 1009 + i)
            if w.get("role") not in ("standby", "desk", "auditor"):
                self.probes[i] = self._new_proxy(w["name"] + "/probe", i, self.seed * 2003 + i)
            if self.tls is not None and w.get("role") not in ("desk", "auditor"):
                # The operator listener has its own proxy (so operator traffic is faulted and killed on like any
                # other) sharing the public proxy's fault mix: a partition cuts both.
                ap = self._new_proxy(w["name"] + "/admin", i, self.seed * 3001 + i, admin=True)
                ap.faults = self.proxies[i].faults
                self.admin_proxies[i] = ap
                self.admin_urls[self.proxies[i].url] = ap.url

    def url(self, i: int) -> str:
        self._ensure_proxies(i)
        return self.proxies[i].url

    def probe_url(self, i: int) -> str:
        self._ensure_proxies(i)
        return self.probes[i].url

    def scheme(self) -> str:
        return "https" if self.tls is not None else "http"

    def real_url(self, i: int) -> str:
        return f"{self.scheme()}://{self.host}:{self.witnesses[i]['port']}"

    def real_admin_url(self, i: int) -> str:
        """Where process ``i`` serves the operator calls (TLS mode: its own listener; else the public one)."""
        w = self.witnesses[i]
        if self.tls is None or w["kind"].startswith(("byz:", "byzk:")):
            return self.real_url(i)
        return f"https://{self.host}:{w['admin_port']}"

    def admin_url_of(self, url: str) -> str | None:
        """The operator-listener URL (a proxy) of the process whose public (proxy) URL is ``url``."""
        return self.admin_urls.get(url.rstrip("/"))

    def net_kwargs(self) -> dict:
        """What every client of this cluster needs to reach it: the CA to trust and the operator listeners."""
        if self.tls is None:
            return {}
        return {"cafile": self.tls.ca_file, "admin_urls": dict(self.admin_urls)}

    def all_proxies(self) -> list:
        return list(self.proxies.values()) + list(self.probes.values()) + list(self.admin_proxies.values())

    # ------------------------------------------------------------ processes

    def command(self, i: int) -> list:
        w = self.witnesses[i]
        if w.get("cmd") is not None:   # a process of a mode (a stamp desk) that builds its own command line
            return w["cmd"]()
        kind = w["kind"]
        common = ["standby" if w.get("role") == "standby" else "run", "--key", w["key"], "--registry", self.registry,
                  "--constellation", w["cid"], "--store", w["store"], "--host", self.host,
                  "--port", str(w["port"]), "--admin-token", self.token_file]
        tls = []
        if self.tls is not None:
            cert, key, _label = self.tls.cert_of(w)
            tls = ["--tls-cert", cert, "--tls-key", key]
            if not kind.startswith(("byz:", "byzk:")):   # the test doubles serve everything on their one listener
                if not w.get("no_admin_listener"):   # (a mutant: operator calls on the public listener)
                    tls += ["--admin-port", str(w["admin_port"])]
                if w.get("role") == "standby":
                    tls += ["--ca-file", self.tls.ca_file]   # a standby member probes https:// members
        if kind == "rust":
            return [RUST_BIN, *common, *tls, *w["args"]]
        if kind.startswith("rustm:"):
            return [RUST_MUTANT_BINS[kind.split(":", 1)[1]], *common, *tls, *w["args"]]
        if kind == "python" and os.environ.get("SIGIL_CHAOS_TRACE") == "1":
            return [sys.executable, "-m", "tests.integration.chaos.mutant", "trace", *common, *tls, *w["args"]]
        if kind == "python":
            return [sys.executable, "-m", "sigil.witnessd", *common, *tls, *w["args"]]
        if kind.startswith("mutant:"):
            return [sys.executable, "-m", "tests.integration.chaos.mutant", kind.split(":", 1)[1], *common, *tls,
                    *w["args"]]
        if kind.startswith("byzk:"):   # a Byzantine standby member (byzantine_standby.py)
            return [sys.executable, "-m", "tests.integration.chaos.byzantine_standby", *common[1:], *tls,
                    "--modes", kind.split(":", 1)[1], "--seed", str(self.seed * 31 + i)]
        if kind.startswith("byz:"):
            return [sys.executable, "-m", "tests.integration.chaos.byzantine", *common[1:], *tls,
                    "--modes", kind.split(":", 1)[1], "--seed", str(self.seed * 31 + i),
                    "--oversize", str(8 << 20), *w["args"]]
        raise ValueError(kind)

    def _skew_file(self, i: int) -> str:
        return os.path.join(self.dir, "skew", self.witnesses[i]["name"])

    def start(self, i: int) -> None:
        self.ensure_store(i)
        self._ensure_proxies(i)
        env = dict(os.environ)
        env["PYTHONPATH"] = ROOT + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
        if self.skew_so is not None:
            path = self._skew_file(i)
            if not os.path.exists(path):
                with open(path, "w") as f:
                    f.write("0\n")
            env["LD_PRELOAD"] = self.skew_so
            env["SIGIL_SKEW_FILE"] = path
        w = self.witnesses[i]
        env.update(w.get("env") or {})
        with open(w["log"], "a") as log:
            log.write(f"--- start {time.strftime('%H:%M:%S')}\n")
            log.flush()
            self.procs[i] = subprocess.Popen(self.command(i), env=env, cwd=ROOT, stdout=log,
                                             stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        with self.lock:
            self.down.discard(i)

    PORT_RETRIES = 8

    def _exited_on_taken_port(self, i: int) -> bool:
        """Did the process's last start end because its listen address was already taken? (the log after the
        last ``--- start`` marker names ``Address already in use`` in Python's and in Rust's words)"""
        try:
            with open(self.witnesses[i]["log"], errors="replace") as f:
                text = f.read()
        except OSError:
            return False
        low = text[text.rfind("--- start"):].lower()
        return "address already in use" in low or "os error 98" in low or "errno 98" in low

    def _move_port(self, i: int) -> None:
        """Give process ``i`` a new listen port (and operator port) and point its proxies at it.

        ``free_port`` only says a port was free *at that moment*: between picking it and starting the process
        another process on the machine (a second chaos loop's proxy or client, an outgoing connection's ephemeral
        port) may bind it, and so may anything in the window while a killed process is down. Everything reaches a
        process through its proxies, so moving it is invisible to the run."""
        with self.lock:
            w = self.witnesses[i]
            for key in ("port", "admin_port"):
                if key not in w:
                    continue
                while True:
                    port = free_port(self.host)
                    if port not in self._taken():
                        break
                w[key] = port
            for px in (self.proxies.get(i), self.probes.get(i)):
                if px is not None:
                    px.backend = (self.host, w["port"])
            ap = self.admin_proxies.get(i)
            if ap is not None and "admin_port" in w:
                ap.backend = (self.host, w["admin_port"])

    def wait_ready(self, i: int, timeout: float = 30) -> None:
        moves = 0
        deadline = time.monotonic() + timeout
        while True:
            p = self.procs.get(i)
            if p is not None and p.poll() is not None:
                if moves < self.PORT_RETRIES and self._exited_on_taken_port(i):
                    moves += 1
                    self.moved_ports += 1
                    self._move_port(i)
                    self.procs.pop(i, None)
                    self.start(i)
                    deadline = time.monotonic() + timeout
                    continue
                raise RuntimeError(f"{self.witnesses[i]['name']} exited with {p.returncode}; see {self.witnesses[i]['log']}")
            try:
                ctx = tls_client_context(self.tls.bundle) if self.tls is not None else None   # a rogue certificate is still "up"
                with urllib.request.urlopen(self.real_url(i) + self.witnesses[i].get("ready_path", "/v0/info"),
                                            timeout=1, context=ctx) as r:
                    r.read()
                    return
            except OSError:
                pass
            if time.monotonic() > deadline:
                raise TimeoutError(f"{self.witnesses[i]['name']} did not come up")
            time.sleep(0.02)

    def pid(self, i: int):
        """The pid of ``i``'s process, or "?" once it is gone (a restart pops it meanwhile)."""
        p = self.procs.get(i)
        return p.pid if p is not None else "?"

    def alive(self, i: int) -> bool:
        p = self.procs.get(i)
        return p is not None and p.poll() is None

    def kill(self, i: int, sig: int = signal.SIGKILL) -> None:
        with self.lock:
            super().kill(i, sig)
            self.down.add(i)
            self.kills += 1

    def restart(self, i: int, wait: bool = True) -> bool:
        """Start ``i`` again on its store and port (after a crash); False if it would not come up."""
        with self.lock:
            if i in self.retired:
                return False    # checked under the lock: a retirement racing a restart always wins
            if self.alive(i):
                return True
            self.procs.pop(i, None)
            if i in self.disk_full and self.disk_full[i] == "fsize":
                del self.disk_full[i]   # the limit belonged to the dead process
            self.start(i)
        if not wait:
            return True
        try:
            self.wait_ready(i)
            return True
        except (RuntimeError, TimeoutError):
            return False

    def crashed_on_its_own(self) -> list:
        """Processes that exited although nobody killed them (e.g. a store write failed)."""
        return [i for i, p in list(self.procs.items()) if p.poll() is not None and i not in self.down]

    # ------------------------------------------------------------ clocks

    def set_skew(self, i: int, seconds: int) -> None:
        if self.skew_so is None:
            return
        with open(self._skew_file(i) + ".tmp", "w") as f:
            f.write(f"{int(seconds)}\n")
        os.replace(self._skew_file(i) + ".tmp", self._skew_file(i))
        self.skew[i] = int(seconds)
        self.max_abs_skew[i] = max(self.max_abs_skew.get(i, 0), abs(int(seconds)))

    # ------------------------------------------------------------ disks

    def put_on_tmpfs(self, i: int, size_kib: int) -> bool:
        """Before the first start: give ``i``'s store its own ``size_kib`` tmpfs."""
        w = self.witnesses[i]
        mnt = os.path.join(self.dir, "tmpfs", w["name"])
        os.makedirs(mnt, exist_ok=True)
        r = subprocess.run(["mount", "-t", "tmpfs", "-o", f"size={size_kib}k", "chaos-" + w["name"], mnt],
                           capture_output=True)
        if r.returncode != 0:
            return False
        self.mounts.append(mnt)
        w["store"] = os.path.join(mnt, os.path.basename(w["store"]))
        w["tmpfs"] = mnt
        return True

    def fill_disk(self, i: int) -> str | None:
        """Make ``i``'s store unable to grow; returns the mechanism used, None if impossible."""
        w = self.witnesses[i]
        if w.get("tmpfs"):
            filler = os.path.join(w["tmpfs"], "filler")
            try:
                with open(filler, "ab") as f:
                    chunk = b"\0" * 4096
                    while True:
                        f.write(chunk)
                        f.flush()
            except OSError:
                pass
            self.disk_full[i] = "tmpfs"
            return "tmpfs"
        p = self.procs.get(i)
        if p is None or p.poll() is not None or shutil.which("prlimit") is None:
            return None
        size = max(os.path.getsize(f) for f in self._store_files(i))
        r = subprocess.run(["prlimit", f"--pid={p.pid}", f"--fsize={size}:unlimited"], capture_output=True)
        if r.returncode != 0:
            return None
        self.disk_full[i] = "fsize"
        return "fsize"

    def _store_files(self, i: int) -> list:
        s = self.witnesses[i]["store"]
        return [f for f in (s, s + "-wal", s + "-shm", s + "-journal") if os.path.exists(f)] or [s]

    def free_disk(self, i: int) -> None:
        how = self.disk_full.pop(i, None)
        w = self.witnesses[i]
        if how == "tmpfs":
            try:
                os.remove(os.path.join(w["tmpfs"], "filler"))
            except FileNotFoundError:
                pass
        elif how == "fsize":
            p = self.procs.get(i)
            if p is not None and p.poll() is None:
                r = subprocess.run(["prlimit", f"--pid={p.pid}", "--fsize=unlimited:unlimited"], capture_output=True)
                if r.returncode != 0:
                    raise RuntimeError(f"prlimit failed: {r.stderr!r}")

    def fsize_limited(self) -> list:
        """Live processes whose RLIMIT_FSIZE is not unlimited (should be none outside an episode)."""
        out = []
        for i, p in list(self.procs.items()):
            try:
                with open(f"/proc/{p.pid}/limits") as f:
                    line = next(l for l in f if l.startswith("Max file size"))
            except (OSError, StopIteration):
                continue
            if line.split()[3] != "unlimited":
                out.append((i, p.pid, line.split()[3]))
        return out

    def reset_fsize(self, i: int) -> None:
        p = self.procs.get(i)
        if p is not None and p.poll() is None:
            subprocess.run(["prlimit", f"--pid={p.pid}", "--fsize=unlimited:unlimited"], capture_output=True)

    # ------------------------------------------------------------ teardown

    def teardown(self) -> None:
        for p in self.all_proxies():
            try:
                p.stop()
            except OSError:
                pass
        for i in list(self.procs):
            try:
                Cluster.kill(self, i, signal.SIGKILL)
            except OSError:
                pass
        for m in self.mounts:
            subprocess.run(["umount", "-l", m], capture_output=True)
