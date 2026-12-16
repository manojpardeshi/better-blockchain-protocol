"""A local multi-process testnet: every witness is its own ``sigil.witnessd`` process.

Layout of a testnet directory::

    keys/<name>-<i>.json, .pub   witness keys (private files are 0600)
    data/<name>-<i>.db           witness stores (durable across restarts)
    logs/<name>-<i>.log          witness stdout/stderr
    registry.json                charter registry (docs/WIRE.md)
    directory.json               network directory (docs/WIRE.md)
    stamp.token                  the scoped stamp token every stamped witness and its desk share (0600)
    desks/passphrase             the passphrase of the desk wallets and the treasury wallet (0600)
    desks/<name>/                a desk's wallet directory (``--stamps`` with stamp desks: one per stamped witness)
    desks/<name>.key, .db, .json the desk's key, ``desk.db`` and the ``desk`` advert its witness serves
    desks/treasury/              a funded wallet of the stamp price asset, at the payment home
    logs/desk-<name>.log         desk stdout/stderr
    testnet.json                 launcher state: one entry per witness, with port and pid
                                 (``initialised`` once ``init-store`` has created its store: only the
                                 first start runs it, so a store lost later is refused by ``run``)

With stamp desks (``create(..., stamps=True)`` on two or more constellations) the first constellation is
the **payment home** (no stamps: the desks are paid there) and every other constellation requires stamps,
each witness with its own ``python -m sigil.deskd`` process, wired as docs/OPERATOR_TESTNET.md tells an
operator to (``--stamp-token``, ``--desk-config``, the directory, the scoped token). The launcher issues
the price asset (``STAMPCOIN``) at the payment home from the treasury wallet the first time it starts.

``Testnet`` is used by ``python -m testnet.up`` / ``testnet.down`` and by
``tests/test_testnet.py`` (which also kills and restarts witnesses).
"""

import json
import os
import signal
import shutil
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
STAMP_ASSET_NAME = "STAMPCOIN"
STAMP_SUPPLY = 1_000_000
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
        self.desk_procs: dict[int, subprocess.Popen] = {}  # witness index -> its desk process we started
        self.desk_state: dict | None = None   # {home, price, asset, passphrase, treasury} with stamp desks
        if os.path.exists(self.state_path):
            with open(self.state_path) as f:
                state = json.load(f)
            self.witnesses = state["witnesses"]
            self.desk_state = state.get("desks")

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

    def create(self, constellations: int = 2, witnesses: int = 4, stamps: bool = False, *,
               desks: bool | None = None, stamp_price: int = 5) -> list:
        """Generate keys and genesis charters; returns the constellation ids.

        ``stamps`` makes witnesses require a stamp per spend. With two or more constellations the stamps are
        sold through desks (``desks`` defaults to ``stamps``): constellation 0 is the unstamped payment home,
        the others require stamps and each witness gets its own desk, one stamp costing ``stamp_price`` of the
        price asset. ``desks=False`` gives the older operator-only flavour (every constellation stamped, stamps
        bought with ``stamp_token()``), which is also what ``stamps`` on one constellation means.
        """
        if self.witnesses:
            raise RuntimeError(f"{self.dir} already holds a testnet")
        if desks is None:
            desks = bool(stamps) and isinstance(constellations, int) and constellations >= 2
        if desks and not stamps:
            raise ValueError("stamp desks need stamps")
        if desks and (not isinstance(constellations, int) or constellations < 2):
            raise ValueError("stamp desks need two constellations: an unstamped one to pay them in")
        if desks and (not isinstance(stamp_price, int) or isinstance(stamp_price, bool) or stamp_price < 1):
            raise ValueError("stamp_price must be a positive integer")
        if not isinstance(constellations, int) or isinstance(constellations, bool) or constellations < 1:
            raise ValueError("constellations must be at least 1")
        if (not isinstance(witnesses, int) or isinstance(witnesses, bool)
                or not 1 <= witnesses <= MAX_WITNESSES):
            raise ValueError(f"witnesses must be between 1 and {MAX_WITNESSES}")
        for d in ("keys", "data", "logs") + (("desks",) if desks else ()):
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
                entry = {
                    "name": f"{name}-{i}", "cid": cid, "key": k, "stamps": stamps and not (desks and c == 0),
                    "store": self.path("data", f"{name}-{i}.db"), "log": self.path("logs", f"{name}-{i}.log"),
                    "port": port, "pid": None,
                }
                if desks and c > 0:
                    dport = free_port(self.host, exclude=ports)
                    ports.add(dport)
                    dname = f"desk-{name}-{i}"
                    entry["desk"] = {
                        "name": dname, "port": dport, "url": f"http://{self.host}:{dport}", "pid": None,
                        "wallet": self.path("desks", dname), "key": self.path("desks", dname + ".key"),
                        "db": self.path("desks", dname + ".db"), "config": self.path("desks", dname + ".json"),
                        "log": self.path("logs", dname + ".log"), "initialised": False,
                    }
                self.witnesses.append(entry)
        directory = {"constellations": {}}
        for w in self.witnesses:
            directory["constellations"].setdefault(w["cid"], []).append(f"http://{self.host}:{w['port']}")
        with open(self.path("directory.json"), "w") as f:
            json.dump(directory, f, indent=1)
        if desks:
            passphrase = self.path("desks", "passphrase")
            wallet_store._atomic_write(passphrase, os.urandom(16).hex() + "\n", 0o600)
            self.desk_state = {"home": cids[0], "price": stamp_price, "asset": None, "passphrase": passphrase,
                               "treasury": self.path("desks", "treasury")}
        self._save()
        return cids

    def _save(self) -> None:
        state = {"witnesses": self.witnesses}
        if self.desk_state is not None:
            state["desks"] = self.desk_state
        wallet_store._atomic_write(self.state_path, json.dumps(state, indent=1))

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
        if w.get("desk") and not w["desk"].get("initialised"):
            self.prepare_desks()   # the witness advertises its desk, so the desk's key and price must exist first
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
            if w.get("desk"):
                cmd += ["--desk-config", w["desk"]["config"]]   # the advert its desk checks at start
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
        """Start every witness (and every desk), rolling back this call's starts on failure.

        With stamp desks the payment home starts first: the price asset is issued there, the desks are
        initialised from it, then the stamped witnesses (which advertise their desks) and last the desks.
        """
        started, desks = [], []
        plain = [i for i, w in enumerate(self.witnesses) if not w.get("desk")]
        stamped = [i for i, w in enumerate(self.witnesses) if w.get("desk")]
        try:
            for i in plain:
                self.start(i, detach=detach)
                started.append(i)
            for i in plain:
                self.wait_ready(i, timeout)
            if stamped:
                self.prepare_desks(timeout)
                for i in stamped:
                    self.start(i, detach=detach)
                    started.append(i)
                for i in stamped:
                    self.wait_ready(i, timeout)
                self.trust_stamped()
                for i in stamped:
                    self.start_desk(i, detach=detach)
                    desks.append(i)
                for i in stamped:
                    self.wait_desk_ready(i, timeout)
        except BaseException:
            for i in reversed(desks):
                self._discard_desk(i)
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
            if self.witnesses[i].get("desk"):
                self.kill_desk(i, sig)   # desks first: they are clients of their witnesses
        for i in range(len(self.witnesses)):
            self.kill(i, sig)
        self.stop_auditors(sig)

    # ---------------------------------------------------------------- desks

    def desks(self) -> list:
        """Indices of the witnesses that have a stamp desk."""
        return [i for i, w in enumerate(self.witnesses) if w.get("desk")]

    def passphrase_file(self) -> str:
        """The passphrase file of the desk wallets and the treasury (0600)."""
        return self.desk_state["passphrase"]

    def _cli(self, wallet: str, *args: str) -> dict:
        """One ``sigil.cli`` process on ``wallet`` (the desk passphrase, this testnet's directory); its JSON result."""
        cmd = [sys.executable, "-m", "sigil.cli", "--wallet", wallet, "--passphrase-file", self.passphrase_file(),
               "--directory", self.path("directory.json"), *args]
        out = subprocess.run(cmd, env=_env(), cwd=ROOT, capture_output=True, text=True, timeout=120)
        if out.returncode != 0:
            raise RuntimeError(f"{' '.join(args[:2])} failed: {(out.stderr or out.stdout).strip()[:400]}")
        return json.loads(out.stdout)

    def prepare_desks(self, timeout: float = 30) -> None:
        """Create what the desks need once: the price asset, and each desk's wallet, key, database and advert.

        The payment home's witnesses must be running (the asset is issued there by the treasury wallet, a
        funded CLI wallet an operator pays buyers from). Idempotent: a desk that exists is left alone, so
        restarts keep every desk's state.
        """
        ds = self.desk_state
        if ds is None:
            return
        for i, w in enumerate(self.witnesses):
            if w["cid"] == ds["home"]:
                self.wait_ready(i, timeout)
        if ds["asset"] is None:
            home = ds["home"]
            if not wallet_store.exists(ds["treasury"]):
                self._cli(ds["treasury"], "init", "--home", home, "--name", "treasury")
            ds["asset"] = self._cli(ds["treasury"], "issue", STAMP_ASSET_NAME, str(STAMP_SUPPLY))["asset"]
            self._save()
        for i in self.desks():
            d = self.witnesses[i]["desk"]
            if d["initialised"]:
                continue
            for stale in (d["wallet"], d["key"], d["db"], d["config"]):   # a half-made desk of an earlier attempt
                if os.path.isdir(stale):
                    shutil.rmtree(stale)
                elif os.path.exists(stale):
                    os.remove(stale)
            out = subprocess.run(
                [sys.executable, "-m", "sigil.deskd", "init", "--wallet", d["wallet"], "--directory", self.path("directory.json"),
                 "--home", ds["home"], "--key", d["key"], "--db", d["db"], "--public-url", d["url"],
                 "--price", f"{ds['asset']}:{ds['price']}", "--passphrase-file", ds["passphrase"], "--name", d["name"]],
                env=_env(), cwd=ROOT, capture_output=True, text=True, timeout=120)
            if out.returncode != 0:
                raise RuntimeError(f"deskd init for {d['name']} failed: {(out.stderr or out.stdout).strip()[:400]}")
            wallet_store._atomic_write(d["config"], json.dumps(json.loads(out.stdout)["desk"], indent=1))
            d["initialised"] = True
            self._save()

    def trust_stamped(self) -> None:
        """Let the treasury wallet trust the stamped constellations (it pays buyers whose coins live there).

        Needs their witnesses running (the charters are fetched and verified); idempotent."""
        ds = self.desk_state
        for cid in self.directory():
            if cid != ds["home"] and cid not in ds.setdefault("trusted", []):
                self._cli(ds["treasury"], "trust", cid)
                ds["trusted"].append(cid)
                self._save()

    def start_desk(self, i: int, *, detach: bool = False, env: dict | None = None) -> None:
        """Start the desk of witness ``i`` (``python -m sigil.deskd run``, on its port and state); does not wait.

        ``env`` adds environment variables (the desk's ``SIGIL_DESK_CRASH_AT`` test hook, for drills).
        """
        w = self.witnesses[i]
        d = w["desk"]
        p = self.desk_procs.get(i)
        if (p is not None and p.poll() is None) or (d["pid"] is not None and _runs_desk(d["pid"], d["wallet"])):
            raise RuntimeError(f"{d['name']} is already running; stop it before restarting")
        ds = self.desk_state
        if not d.get("initialised"):
            self.prepare_desks()
        cmd = [sys.executable, "-m", "sigil.deskd", "run", "--wallet", d["wallet"],
               "--directory", self.path("directory.json"), "--key", d["key"], "--db", d["db"],
               "--public-url", d["url"], "--price", f"{ds['asset']}:{ds['price']}",
               "--passphrase-file", ds["passphrase"], "--witness", self.url(i),
               "--witness-token", self.stamp_token_file(), "--host", self.host, "--port", str(d["port"]),
               "--trust", w["cid"]]   # buyers pay from coins of the witness's own constellation
        if self.host not in ("127.0.0.1", "::1", "localhost"):
            cmd.append("--insecure-http")
        with open(d["log"], "a") as log:
            p = subprocess.Popen(cmd, env={**_env(), **(env or {})}, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                                 stdin=subprocess.DEVNULL, start_new_session=detach)
        self.desk_procs[i] = p
        previous = d["pid"]
        d["pid"] = p.pid
        try:
            self._save()
        except BaseException:
            self._discard_desk(i)
            d["pid"] = previous
            raise

    def _discard_desk(self, i: int) -> None:
        p = self.desk_procs.pop(i, None)
        if p is not None:
            p.kill()
            p.wait()
        self.witnesses[i]["desk"]["pid"] = None

    def wait_desk_ready(self, i: int, timeout: float = 30) -> None:
        """Wait until witness ``i``'s desk answers ``/v0/desk/info`` with its own key."""
        w = self.witnesses[i]
        d = w["desk"]
        expected = load_key(d["key"]).pk
        deadline = time.monotonic() + timeout
        while True:
            p = self.desk_procs.get(i)
            if p is not None and p.poll() is not None:
                try:
                    with open(d["log"], "rb") as log:
                        log.seek(0, os.SEEK_END)
                        log.seek(max(0, log.tell() - 8192))
                        tail = log.read().decode("utf-8", errors="replace")
                except OSError as exc:
                    tail = f"<could not read desk log: {exc}>"
                raise RuntimeError(f"{d['name']} exited with {p.returncode} on {d['url']}; log: {d['log']}\n{tail}")
            try:
                with urllib.request.urlopen(d["url"] + "/v0/desk/info", timeout=1) as r:
                    info = (json.loads(r.read()) or {}).get("ok")
                if isinstance(info, dict):
                    if info.get("pk") == expected and info.get("witness_pk") == load_key(w["key"]).pk:
                        return
                    raise RuntimeError(f"{d['name']} at {d['url']} has an unexpected identity")
            except (OSError, ValueError):
                pass
            if time.monotonic() > deadline:
                raise TimeoutError(f"{d['name']} did not come up")
            time.sleep(0.05)

    def kill_desk(self, i: int, sig: int = signal.SIGKILL, timeout: float = 10) -> None:
        """Send ``sig`` to witness ``i``'s desk and wait for it to exit (a SIGTERM stops it cleanly)."""
        d = self.witnesses[i]["desk"]
        pid = d["pid"]
        if pid is None or (i not in self.desk_procs and not _runs_desk(pid, d["wallet"])):
            d["pid"] = None
            self._save()
            return
        try:
            os.kill(pid, sig)
        except ProcessLookupError:
            pass
        p = self.desk_procs.pop(i, None)
        if p is not None:
            try:
                p.wait(timeout)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
        else:
            deadline = time.monotonic() + timeout
            while _alive(pid) and time.monotonic() < deadline:
                time.sleep(0.05)
            if _alive(pid) and _runs_desk(pid, d["wallet"]):
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
        d["pid"] = None
        self._save()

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


def _runs_desk(pid: int, wallet: str) -> bool:
    """Is ``pid`` a ``sigil.deskd run`` process on desk wallet ``wallet``? (pids get reused)"""
    try:
        with open(f"/proc/{pid}/cmdline", "rb") as f:
            argv = [os.fsdecode(arg) for arg in f.read().split(b"\0") if arg]
    except FileNotFoundError:
        if os.path.isdir("/proc"):
            return False
        r = subprocess.run(["ps", "-ww", "-o", "command=", "-p", str(pid)], capture_output=True, text=True)
        cmd = r.stdout.strip()
        return r.returncode == 0 and " -m sigil.deskd run " in cmd and f" --wallet {wallet} " in cmd + " "
    except OSError:
        return False
    return (len(argv) >= 5 and argv[1:4] == ["-m", "sigil.deskd", "run"] and argv.count("--wallet") == 1
            and argv[argv.index("--wallet") + 1] == wallet)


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
