"""A local multi-process testnet: every witness is its own ``sigil.witnessd`` process.

Layout of a testnet directory::

    keys/<name>-<i>.json, .pub   witness keys (private files are 0600)
    data/<name>-<i>.db           witness stores (durable across restarts)
    logs/<name>-<i>.log          witness stdout/stderr
    registry.json                charter registry (docs/WIRE.md)
    directory.json               network directory (docs/WIRE.md)
    testnet.json                 launcher state: one entry per witness, with port and pid
                                 (``initialised`` once ``init-store`` has created its store: only the
                                 first start runs it, so a store lost later is refused by ``run``)

``Testnet`` is used by ``python -m testnet.up`` / ``testnet.down`` and by
``tests/test_testnet.py`` (which also kills and restarts witnesses).
"""

import json
import os
import signal
import socket
import subprocess
import sys
import time
import urllib.request
from collections.abc import Collection
from contextlib import ExitStack

from sigil import wallet_store
from sigil.charter import MAX_WITNESSES
from sigil.witnessd import load_key

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BYZANTINE_MODULE = "tests.integration.chaos.byzantine"
NAMES = ["orion", "lyra", "vega", "draco", "cygnus", "hydra", "pyxis", "lupus"]


def free_port(host: str = "127.0.0.1", *, exclude: Collection[int] = ()) -> int:
    with ExitStack() as sockets:
        while True:
            s = sockets.enter_context(socket.socket())
            s.bind((host, 0))
            port = s.getsockname()[1]
            if port not in exclude:
                return port
            # Keep this duplicate bound during the retry so the OS must choose another port.


def _env() -> dict:
    env = dict(os.environ)
    env["PYTHONPATH"] = ROOT + os.pathsep + env.get("PYTHONPATH", "") if env.get("PYTHONPATH") else ROOT
    return env


def _witnessd(*args: str) -> str:
    out = subprocess.run([sys.executable, "-m", "sigil.witnessd", *args], env=_env(), cwd=ROOT,
                         check=True, capture_output=True, text=True)
    return out.stdout.strip()


class Testnet:
    def __init__(self, directory: str, host: str = "127.0.0.1"):
        self.dir = os.path.abspath(directory)
        self.host = host
        self.state_path = os.path.join(self.dir, "testnet.json")
        self.witnesses: list[dict] = []   # {name, cid, key, store, log, port, pid}
        self.procs: dict[int, subprocess.Popen] = {}  # index -> process we started
        if os.path.exists(self.state_path):
            with open(self.state_path) as f:
                self.witnesses = json.load(f)["witnesses"]

    def path(self, *parts: str) -> str:
        return os.path.join(self.dir, *parts)

    def stamp_token_file(self) -> str:
        """The scoped stamp token of this testnet (0600), created on first use."""
        path = self.path("stamp.token")
        if not os.path.exists(path):
            wallet_store._atomic_write(path, os.urandom(16).hex() + "\n", 0o600)
        return path

    def stamp_token(self) -> str:
        with open(self.stamp_token_file()) as f:
            return f.read().strip()

    # ------------------------------------------------------------- creation

    def create(self, constellations: int = 2, witnesses: int = 4, stamps: bool = False) -> list:
        """Generate keys and genesis charters; returns the constellation ids."""
        if self.witnesses:
            raise RuntimeError(f"{self.dir} already holds a testnet")
        if not isinstance(constellations, int) or isinstance(constellations, bool) or constellations < 1:
            raise ValueError("constellations must be at least 1")
        if (not isinstance(witnesses, int) or isinstance(witnesses, bool)
                or not 1 <= witnesses <= MAX_WITNESSES):
            raise ValueError(f"witnesses must be between 1 and {MAX_WITNESSES}")
        for d in ("keys", "data", "logs"):
            os.makedirs(self.path(d), exist_ok=True)
        registry, cids = self.path("registry.json"), []
        ports: set[int] = set()
        for c in range(constellations):
            name = NAMES[c] if c < len(NAMES) else f"c{c}"
            keys = [self.path("keys", f"{name}-{i}.json") for i in range(witnesses)]
            for k in keys:
                _witnessd("keygen", "--out", k)
            cid = _witnessd("genesis", "--name", name, "--out", registry,
                            "--keys", *(os.path.splitext(k)[0] + ".pub" for k in keys))
            cids.append(cid)
            for i, k in enumerate(keys):
                port = free_port(self.host, exclude=ports)
                ports.add(port)
                self.witnesses.append({
                    "name": f"{name}-{i}", "cid": cid, "key": k, "stamps": stamps,
                    "store": self.path("data", f"{name}-{i}.db"), "log": self.path("logs", f"{name}-{i}.log"),
                    "port": port, "pid": None,
                })
        directory = {"constellations": {}}
        for w in self.witnesses:
            directory["constellations"].setdefault(w["cid"], []).append(f"http://{self.host}:{w['port']}")
        with open(self.path("directory.json"), "w") as f:
            json.dump(directory, f, indent=1)
        self._save()
        return cids

    def _save(self) -> None:
        wallet_store._atomic_write(self.state_path, json.dumps({"witnesses": self.witnesses}, indent=1))

    def directory(self) -> dict:
        """The ``{cid: [url, ...]}`` map that ``RemoteNetwork`` takes."""
        with open(self.path("directory.json")) as f:
            return json.load(f)["constellations"]

    def url(self, i: int) -> str:
        return f"http://{self.host}:{self.witnesses[i]['port']}"

    # ------------------------------------------------------------ processes

    def start(self, i: int, *, detach: bool = False) -> None:
        """Start witness ``i`` (on its fixed port and store); does not wait for it."""
        w = self.witnesses[i]
        p = self.procs.get(i)
        if ((p is not None and p.poll() is None)
                or (w["pid"] is not None and _runs(w["pid"], w["store"]))):
            raise RuntimeError(f"{w['name']} is already running; stop it before restarting")
        if not w.get("initialised"):
            # The one-time step: a store is created only here, for a witness that has never started. A
            # restart on a lost store is then refused by ``run`` (docs/OPERATOR_TESTNET.md "Lost store").
            self.init_store(i)
        cmd = [sys.executable, "-m", "sigil.witnessd", "run", "--key", w["key"],
               "--registry", self.path("registry.json"), "--constellation", w["cid"],
               "--store", w["store"], "--host", self.host, "--port", str(w["port"])]
        if w.get("stamps"):
            # Stamps are sold only through a desk (docs/design/PAID_STAMPS.md): the witness gets the scoped
            # token a desk would hold, and ``stamp_token()`` hands the same one to tests and operators.
            cmd += ["--stamps", "--stamp-token", self.stamp_token_file()]
        if self.host not in ("127.0.0.1", "::1", "localhost"):
            cmd.append("--insecure-http")  # a non-loopback testnet is plain HTTP by explicit choice
        if w.get("byzantine"):
            # The chaos suite's equivocating witness process, holding this member's real key (drills only): it
            # answers every authorised SPEND, whatever it voted before. Its arguments are the ones of ``run``.
            cmd = [sys.executable, "-m", BYZANTINE_MODULE, *cmd[4:], "--modes", "equivocate,always", "--seed", "1"]
        cmd += w.get("args", [])  # per-witness extras, e.g. ["--bonds", FILE]
        with open(w["log"], "a") as log:
            p = subprocess.Popen(cmd, env=_env(), cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                                 stdin=subprocess.DEVNULL, start_new_session=detach)
        previous_pid = w["pid"]
        self.procs[i] = p
        w["pid"] = p.pid
        try:
            self._save()
        except BaseException:
            self._discard_start(i)
            w["pid"] = previous_pid
            raise

    def init_store(self, i: int) -> None:
        """Create witness ``i``'s store (``init-store``, idempotent) and record that it exists."""
        w = self.witnesses[i]
        extra = ["--stamps"] if w.get("stamps") else []
        _witnessd("init-store", "--key", w["key"], "--registry", self.path("registry.json"),
                  "--constellation", w["cid"], "--store", w["store"], *extra)
        w["initialised"] = True
        self._save()

    def _discard_start(self, i: int) -> None:
        """Reap a child launched by this controller without writing state."""
        p = self.procs[i]
        p.kill()
        p.wait()
        del self.procs[i]
        self.witnesses[i]["pid"] = None

    def start_all(self, *, detach: bool = False, timeout: float = 30) -> None:
        """Start every witness, rolling back this call's starts on failure."""
        started = []
        try:
            for i in range(len(self.witnesses)):
                self.start(i, detach=detach)
                started.append(i)
            for i in started:
                self.wait_ready(i, timeout)
        except BaseException:
            for i in reversed(started):
                self._discard_start(i)
            if started:
                try:
                    self._save()
                except OSError:
                    # The last complete snapshot can contain stale PIDs. Keep
                    # the startup error; a reopened controller checks identity.
                    pass
            raise

    def wait_ready(self, i: int, timeout: float = 30) -> None:
        w = self.witnesses[i]
        expected_pk = load_key(w["key"]).pk
        deadline = time.monotonic() + timeout
        while True:
            p = self.procs.get(i)
            if p is not None and p.poll() is not None:
                # Test cleanup removes this directory, so preserve the daemon's
                # reason for exiting in the exception printed by CI.
                try:
                    with open(w["log"], "rb") as log:
                        log.seek(0, os.SEEK_END)
                        log.seek(max(0, log.tell() - 8192))
                        tail = log.read().decode("utf-8", errors="replace")
                except OSError as exc:
                    tail = f"<could not read daemon log: {exc}>"
                raise RuntimeError(
                    f"{w['name']} exited with {p.returncode} on {self.url(i)}; "
                    f"log: {w['log']}\n{tail}"
                )
            try:
                with urllib.request.urlopen(self.url(i) + "/v0/info", timeout=1) as r:
                    reply = json.loads(r.read())
                info = reply.get("ok") if isinstance(reply, dict) else None
                if isinstance(info, dict):
                    if info.get("pk") == expected_pk and info.get("constellation") == w["cid"]:
                        return
                    raise RuntimeError(f"{w['name']} at {self.url(i)} has an unexpected identity: "
                                       f"expected pk={expected_pk!r}, constellation={w['cid']!r}; "
                                       f"got pk={info.get('pk')!r}, constellation={info.get('constellation')!r}")
            except (OSError, ValueError):
                pass
            if time.monotonic() > deadline:
                raise TimeoutError(f"{w['name']} did not come up")
            time.sleep(0.05)

    def kill(self, i: int, sig: int = signal.SIGKILL, timeout: float = 10) -> None:
        """Send ``sig`` to witness ``i`` and wait for it to exit."""
        w = self.witnesses[i]
        pid = w["pid"]
        if pid is None or (i not in self.procs and not _runs(pid, w["store"])):
            w["pid"] = None  # gone, or the pid now belongs to an unrelated process
            self._save()
            return
        try:
            os.kill(pid, sig)
        except ProcessLookupError:
            pass
        p = self.procs.pop(i, None)
        if p is not None:
            try:
                p.wait(timeout)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
        else:  # started by another launcher process: poll until it is gone
            deadline = time.monotonic() + timeout
            while _alive(pid) and time.monotonic() < deadline:
                time.sleep(0.05)
            # The detached process can exit while we wait, and its PID can be
            # reused. Check its command again before the forced signal.
            if _alive(pid) and _runs(pid, w["store"]):
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
        self.witnesses[i]["pid"] = None
        self._save()

    def stop_all(self, sig: int = signal.SIGTERM) -> None:
        for i in range(len(self.witnesses)):
            self.kill(i, sig)
        self.stop_auditors(sig)

    # ------------------------------------------------------------- auditors

    def start_auditors(self, count: int, policy: dict, *, timeout: float = 30) -> list:
        """Start ``count`` bond auditors (``python -m sigil.auditor run``) on this testnet's directory.

        They run with the secure defaults (90 day horizon, 3 auditors with k >= 2, deep confirmation): no
        opt-out flag is passed. Returns ``[{"pk", "url", "key", "db", "log"}, ...]``; the processes are
        stopped by ``stop_all`` / ``stop_auditors``."""
        self.auditors: list = getattr(self, "auditors", [])
        procs = getattr(self, "auditor_procs", [])
        self.auditor_procs = procs
        for n in range(count):
            key = self.path("keys", f"auditor-{n}.json")
            _witnessd("keygen", "--out", key)
            a = {"key": key, "db": self.path("data", f"auditor-{n}.db"), "log": self.path("logs", f"auditor-{n}.log"),
                 "port": free_port(self.host, exclude={x["port"] for x in [*self.witnesses, *self.auditors]}),
                 "pk": load_key(key).pk}
            a["url"] = f"http://{self.host}:{a['port']}"
            policy_file = self.path("policy.json")
            wallet_store._atomic_write(policy_file, json.dumps(policy))
            with open(a["log"], "a") as log:
                procs.append(subprocess.Popen(
                    [sys.executable, "-m", "sigil.auditor", "run", "--key", key, "--directory", self.path("directory.json"),
                     "--policy", policy_file, "--db", a["db"], "--host", self.host, "--port", str(a["port"])],
                    env=_env(), cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL))
            self.auditors.append(a)
        deadline = time.monotonic() + timeout
        for a, p in zip(self.auditors, procs):
            while True:
                if p.poll() is not None:
                    raise RuntimeError(f"auditor {a['url']} exited with {p.returncode}; log: {a['log']}")
                try:
                    with urllib.request.urlopen(a["url"] + "/v0/audit/info", timeout=1) as r:
                        if json.loads(r.read())["ok"]["pk"] == a["pk"]:
                            break
                except (OSError, ValueError, KeyError):
                    pass
                if time.monotonic() > deadline:
                    raise TimeoutError(f"auditor {a['url']} did not come up")
                time.sleep(0.05)
        return self.auditors

    def stop_auditors(self, sig: int = signal.SIGTERM) -> None:
        for p in getattr(self, "auditor_procs", []):
            if p.poll() is None:
                p.send_signal(sig)
                try:
                    p.wait(10)
                except subprocess.TimeoutExpired:
                    p.kill()
                    p.wait()
        self.auditor_procs = []


def _runs(pid: int, store: str) -> bool:
    """Is ``pid`` a witnessd process serving ``store``? (pids get reused)"""
    try:
        with open(f"/proc/{pid}/cmdline", "rb") as f:
            argv = [os.fsdecode(arg) for arg in f.read().split(b"\0") if arg]
    except FileNotFoundError:
        if os.path.isdir("/proc"):
            return False
        # macOS has no /proc. `ps` flattens argv without shell quoting, so
        # identify the store between the known --store and --host options.
        r = subprocess.run(["ps", "-ww", "-o", "command=", "-p", str(pid)],
                           capture_output=True, text=True)
        cmd = r.stdout.strip()
        marker = " -m sigil.witnessd run "
        if (r.returncode or cmd.count(marker) != 1 or cmd.count(" --store ") != 1
                or cmd.count(" --host ") != 1):
            return False
        return cmd.split(" --store ", 1)[1].split(" --host ", 1)[0] == store
    except OSError:
        return False
    if len(argv) < 6 or not (argv[1:4] == ["-m", "sigil.witnessd", "run"] or argv[1:3] == ["-m", BYZANTINE_MODULE]):
        return False
    if argv.count("--store") != 1:
        return False
    index = argv.index("--store")
    return index + 1 < len(argv) and argv[index + 1] == store


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    try:  # a zombie child of ours counts as gone
        return os.waitpid(pid, os.WNOHANG) == (0, 0)
    except ChildProcessError:
        return True
