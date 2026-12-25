"""Shared helpers for the interop test and the benchmarks.

* ``Cluster`` creates witness keys and genesis charters with the *Python* daemon
  (``python -m sigil.witnessd keygen/genesis``), so the Rust witness is always started from
  files in the reference's formats, then runs each witness as a Rust (``sigil-witness run``)
  or Python (``python -m sigil.witnessd run``) process, and each standby member of a
  successor committee (SPEC §5.5) as ``sigil-witness standby`` or ``witnessd standby``.
* ``manual_spend`` signs a transition without the wallet's anti-equivocation guard.
"""

import atexit
import json
import os
import signal
import socket
import subprocess
import sys
import threading
import time
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from sigil import locks  # noqa: E402
from sigil.locks import keys_in  # noqa: E402

RUST_BIN = os.environ.get("SIGIL_WITNESS_BIN", os.path.join(ROOT, "rust", "target", "release", "sigil-witness"))
AUTH_TTL = 600  # seconds an owner authorisation may newly bind a sigil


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
    Rust's ``TcpListener`` set it on Linux) can still bind and listen on it. For an IPv4 ``host``
    the hold is on every local address (0.0.0.0): a daemon may be told to listen on all of them,
    and a client's closed connection from 127.0.0.2 must not have the port either. The same port is
    never returned twice by this function.
    """
    while True:
        ipv6 = ":" in host
        s = socket.socket(socket.AF_INET6 if ipv6 else socket.AF_INET)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind((host if ipv6 else "0.0.0.0", 0))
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


def _env() -> dict:
    env = dict(os.environ)
    env["PYTHONPATH"] = ROOT + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    return env


def witnessd(*args: str) -> str:
    out = subprocess.run([sys.executable, "-m", "sigil.witnessd", *args], env=_env(), cwd=ROOT,
                         check=True, capture_output=True, text=True)
    return out.stdout.strip()


# ------------------------------------------------------------------ wallet

def unlock_for(keys: list, sigil: str, tid: str, expires: int) -> dict:
    u = locks.empty_unlock(expires)
    for kp in keys:
        u["sigs"][kp.pk] = locks.sign_unlock(kp, sigil, tid, expires)
    return u


def manual_spend(wallet, refs: list, outputs: list, memo: str = "", expires: int | None = None):
    """Build and sign a transition *without* the wallet's anti-equivocation guard."""
    header, body, tid = wallet.prepare(refs, outputs, memo)
    expires = int(time.time()) + AUTH_TTL if expires is None else expires
    unlocks, reqs = {}, []
    for r, (s, _) in zip(refs, header["inputs"]):
        p = wallet.dossier.output(r)
        unlocks[s] = unlock_for([wallet.keys[pk] for pk in keys_in(p["lock"]) & set(wallet.keys)], s, tid, expires)
        reqs.append({"sigil": s, "header": header, "home": p["home"], "lock": p["lock"],
                     "salt": p["salt"], "unlock": unlocks[s]})
    return header, body, unlocks, reqs


# ------------------------------------------------------------------ cluster

class Cluster:
    """Constellations of witness processes; each witness is ``"rust"`` or ``"python"``.

    Entries with ``"role": "standby"`` are standby members of a successor committee; they
    are never in ``directory()``, and ``committees()`` lists them instead.
    """

    def __init__(self, directory: str, host: str = "127.0.0.1", wrap: list | None = None):
        self.dir = os.path.abspath(directory)
        self.host = host
        self.wrap = list(wrap or [])   # e.g. ["taskset", "-c", "0"] to pin every witness
        self.witnesses: list[dict] = []
        self.procs: dict[int, subprocess.Popen] = {}
        for d in ("keys", "data", "logs"):
            os.makedirs(os.path.join(self.dir, d), exist_ok=True)
        self.registry = os.path.join(self.dir, "registry.json")

    def create(self, name: str, kinds: list, extra_args: dict | None = None, committee: list | None = None,
               dead_man: int | None = None, standby_args: dict | None = None, evidence: bool = False) -> str:
        """Version 0 of a constellation; ``committee`` (kinds) and ``dead_man`` give it a
        successor committee, whose standby members get ``standby_args[kind]``."""
        keys = [os.path.join(self.dir, "keys", f"{name}-{i}.json") for i in range(len(kinds))]
        for k in keys:
            witnessd("keygen", "--out", k)
        ckeys = [os.path.join(self.dir, "keys", f"{name}-k{i}.json") for i in range(len(committee or []))]
        for k in ckeys:
            witnessd("keygen", "--out", k)
        succ = ["--committee", *(os.path.splitext(k)[0] + ".pub" for k in ckeys), "--dead-man", str(dead_man)] if ckeys else []
        cid = witnessd("genesis", "--name", name, "--out", self.registry,
                       "--keys", *(os.path.splitext(k)[0] + ".pub" for k in keys), *succ,
                       *(["--evidence"] if evidence else []))
        for i, (k, kind) in enumerate(zip(ckeys, committee or [])):
            self.witnesses.append(self._standby(f"{name}-k{i}", cid, k, kind, (standby_args or {}).get(kind, [])))
        for i, (k, kind) in enumerate(zip(keys, kinds)):
            ext = "redb" if kind == "rust" else "db"
            self.witnesses.append({
                "name": f"{name}-{i}", "cid": cid, "key": k, "kind": kind,
                "store": os.path.join(self.dir, "data", f"{name}-{i}.{ext}"),
                "log": os.path.join(self.dir, "logs", f"{name}-{i}.log"),
                "port": self._port(), "args": list((extra_args or {}).get(kind, [])),
            })
        return cid

    def add_members(self, cid: str, kinds: list, extra_args: dict | None = None, keys: list | None = None) -> list:
        """New witness processes for a later charter version of ``cid``, started with ``--adopt``.

        ``keys[i]`` re-uses an existing key file (a re-used key gets a fresh store, as with
        ``Network.rotate``); ``None`` makes a new key. Returns the new witnesses' indices.
        """
        out = []
        for i, kind in enumerate(kinds):
            n = len(self.witnesses)
            key = (keys or [None] * len(kinds))[i]
            if key is None:
                key = os.path.join(self.dir, "keys", f"member-{n}.json")
                witnessd("keygen", "--out", key)
            ext = "redb" if kind == "rust" else "db"
            self.witnesses.append({
                "name": f"member-{n}", "cid": cid, "key": key, "kind": kind, "pending": True,
                "store": os.path.join(self.dir, "data", f"member-{n}.{ext}"),
                "log": os.path.join(self.dir, "logs", f"member-{n}.log"),
                "port": self._port(), "args": ["--adopt", *(extra_args or {}).get(kind, [])],
            })
            out.append(n)
        return out

    def _port(self) -> int:
        """A free port no witness of this cluster was given: free_port only asks the OS, which
        may hand back a port an earlier (stopped or not yet started) member was assigned, and
        two members on one port answer with one key."""
        taken = {w["port"] for w in self.witnesses}
        while True:
            p = free_port(self.host)
            if p not in taken:
                return p

    def _standby(self, name: str, cid: str, key: str, kind: str, args: list) -> dict:
        ext = "redb" if kind == "rust" else "db"
        return {"name": name, "cid": cid, "key": key, "kind": kind, "role": "standby",
                "store": os.path.join(self.dir, "data", f"{name}.{ext}"),
                "log": os.path.join(self.dir, "logs", f"{name}.log"),
                "port": self._port(), "args": list(args)}

    def add_standbys(self, cid: str, kinds: list, extra_args: dict | None = None) -> list:
        """Standby members for the committee of a later charter version of ``cid``, started
        with ``--wait`` (they enter standby when the new version's handover arrives)."""
        out = []
        for kind in kinds:
            n = len(self.witnesses)
            key = os.path.join(self.dir, "keys", f"standby-{n}.json")
            witnessd("keygen", "--out", key)
            self.witnesses.append(self._standby(f"standby-{n}", cid, key, kind,
                                                ["--wait", *(extra_args or {}).get(kind, [])]))
            out.append(n)
        return out

    def committees(self, cids: list | None = None) -> dict:
        """``{cid: [url, …]}`` of the standby members."""
        out: dict = {}
        for i, w in enumerate(self.witnesses):
            if (cids is None or w["cid"] in cids) and w.get("role") == "standby":
                out.setdefault(w["cid"], []).append(self.url(i))
        return out

    def write_chain(self, cid: str, chain: list) -> None:
        """Record a longer charter chain in the registry file (what an operator does after a rotation)."""
        with open(self.registry) as f:
            reg = json.load(f)
        reg[cid] = chain
        tmp = self.registry + ".tmp"
        with open(tmp, "w") as f:
            json.dump(reg, f)
        os.replace(tmp, self.registry)

    def indices(self, cid: str, pending: bool = False, role: str = "witness") -> list:
        return [i for i, w in enumerate(self.witnesses)
                if w["cid"] == cid and w.get("pending", False) == pending and w.get("role", "witness") == role]

    def directory(self, cids: list | None = None) -> dict:
        """``{cid: [url, …]}`` of the founding members (members added for a rotation are left out)."""
        out: dict = {}
        for i, w in enumerate(self.witnesses):
            if (cids is None or w["cid"] in cids) and not w.get("pending") and w.get("role") != "standby":
                out.setdefault(w["cid"], []).append(self.url(i))
        return out

    def url(self, i: int) -> str:
        return f"http://{self.host}:{self.witnesses[i]['port']}"

    def command(self, i: int) -> list:
        w = self.witnesses[i]
        common = ["standby" if w.get("role") == "standby" else "run", "--key", w["key"], "--registry", self.registry,
                  "--constellation", w["cid"], "--store", w["store"], "--host", w.get("listen", self.host),
                  "--port", str(w["port"])]
        if w.get("listen", self.host) not in ("127.0.0.1", "::1", "localhost"):
            common.append("--insecure-http")  # a non-loopback test bind: plain HTTP must be asked for
        if w["kind"] == "rust_old":   # a build from before a protocol change (SIGIL_OLD_WITNESS_BIN), for compatibility tests
            return [*self.wrap, os.environ["SIGIL_OLD_WITNESS_BIN"], *common, *w["args"]]
        if w["kind"] == "rust":
            return [*self.wrap, RUST_BIN, *common, *w["args"]]
        return [*self.wrap, sys.executable, "-m", "sigil.witnessd", *common, *w["args"]]

    def init_command(self, i: int) -> list:
        """``init-store`` for process ``i`` (the one-time first-start step); ``--adopt`` / ``--wait`` /
        ``--stamps`` among its args choose how the store is made, ``run`` ignores them."""
        w = self.witnesses[i]
        cmd = ["init-store", "--key", w["key"], "--registry", self.registry, "--constellation", w["cid"],
               "--store", w["store"]]
        if w.get("role") == "standby":
            cmd += ["--standby"] + (["--wait"] if "--wait" in w["args"] else [])
        else:
            cmd += (["--adopt"] if "--adopt" in w["args"] else []) + (
                ["--stamps"] if "--stamps" in w["args"] and "--init-stamps" not in w["args"] else [])
        if w["kind"] == "rust_old":
            return [os.environ["SIGIL_OLD_WITNESS_BIN"], *cmd]
        if w["kind"].startswith("rust"):   # "rust", and the mutated binaries "rustm:<name>"
            return [RUST_BIN, *cmd]
        return [sys.executable, "-m", "sigil.witnessd", *cmd]

    def ensure_store(self, i: int) -> None:
        """Create process ``i``'s store if it has never been started and has none. A restart never
        creates one (a lost store is refused, docs/OPERATOR_TESTNET.md "Lost store")."""
        w = self.witnesses[i]
        if not w.get("initialised") and not os.path.lexists(w["store"]):
            subprocess.run(self.init_command(i), env=_env(), cwd=ROOT, check=True, capture_output=True, text=True)
        w["initialised"] = True

    def start(self, i: int) -> None:
        self.ensure_store(i)
        with open(self.witnesses[i]["log"], "a") as log:
            self.procs[i] = subprocess.Popen(self.command(i), env=_env(), cwd=ROOT, stdout=log,
                                             stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)

    def wait_ready(self, i: int, timeout: float = 30) -> None:
        deadline = time.monotonic() + timeout
        while True:
            p = self.procs.get(i)
            if p is not None and p.poll() is not None:
                raise RuntimeError(f"{self.witnesses[i]['name']} exited with {p.returncode}; see {self.witnesses[i]['log']}")
            try:
                with urllib.request.urlopen(self.url(i) + "/v0/info", timeout=1) as r:
                    if json.loads(r.read())["ok"]["pk"]:
                        return
            except OSError:
                pass
            if time.monotonic() > deadline:
                raise TimeoutError(f"{self.witnesses[i]['name']} did not come up")
            time.sleep(0.02)

    def start_all(self, only: list | None = None) -> None:
        idx = list(range(len(self.witnesses))) if only is None else list(only)
        for i in idx:
            self.start(i)
        for i in idx:
            self.wait_ready(i)

    def kill(self, i: int, sig: int = signal.SIGKILL) -> None:
        p = self.procs.pop(i, None)
        if p is None:
            return
        try:
            p.send_signal(sig)
        except ProcessLookupError:
            pass
        try:
            p.wait(10)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()

    def stop_all(self, sig: int = signal.SIGTERM) -> None:
        for i in list(self.procs):
            self.kill(i, sig)

    def pid(self, i: int) -> int:
        return self.procs[i].pid
