"""CLI and daemon operability: clean start/stop, bad configs, SIGTERM under load, docker-compose.

* Both daemons (``python -m sigil.witnessd`` and ``sigil-witness``), witness and standby, stop
  on SIGTERM and SIGINT with exit code 0, a final ``stopped`` line, the port released and a
  store that reopens with the same identity.
* SIGTERM while clients are spending: every vote a client received is still there after the
  restart (persist before answering, SPEC §5), and nothing else is.
* Bad configurations make the daemon exit non-zero promptly, without serving, and say what
  is wrong (the last line of its output names the problem).
* ``docker compose config`` accepts docker-compose.yml (skipped without docker).
  An opt-in smoke test also builds and runs the constellation, pays across it,
  crashes a witness, and checks a restart from the same volumes.
"""

import json
import os
import shutil
import signal
import socket
import subprocess
import tempfile
import threading
import time
import unittest
import urllib.request
from unittest.mock import Mock

from sigil import locks, model
from sigil.crypto import KeyPair
from sigil.server import RemoteNetwork
from sigil.wallet import Wallet

from tests.integration.compat_harness import (ROOT, Daemon, daemon_cmd, free_port, http, make_tmpdir, new_constellation,
                                       requires_rust, run_cli, rust_available, witnessd, write_token)

KINDS = ["python"] + (["rust"] if rust_available() else [])


def port_free(port: int) -> bool:
    with socket.socket() as s:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)   # as the daemons bind (TIME_WAIT is fine)
        try:
            s.bind(("127.0.0.1", port))
            return True
        except OSError:
            return False


class Spender:
    """Signs spend requests for fresh sigils of one constellation."""

    def __init__(self, cid: str):
        self.cid = cid
        self.owner = KeyPair.from_seed(os.urandom(32))
        self.exp = int(time.time()) + 3600

    def request(self, tag: str) -> dict:
        p = model.parcel(self.cid, "x", 1, locks.sig(self.owner.pk), os.urandom(16).hex())
        s = model.sigil_of(p)
        h = {"inputs": [[s, 0]], "body": model.body_hash({"tag": tag})}
        u = locks.empty_unlock(self.exp)
        u["sigs"][self.owner.pk] = locks.sign_unlock(self.owner, s, model.transition_id(h), self.exp)
        return {"sigil": s, "header": h, "home": self.cid, "lock": p["lock"], "salt": p["salt"], "unlock": u}


class DaemonStopDiagnosticsTests(unittest.TestCase):
    def test_stop_timeout_includes_log_tail_and_reaps_process(self):
        with tempfile.TemporaryDirectory() as d:
            log = os.path.join(d, "daemon.log")
            with open(log, "w") as f:
                f.write("stopping\nhttp stopped\n")
            dmn = Daemon("python", "unused", "unused", "unused", "unused", log)
            proc = Mock()
            proc.poll.return_value = None
            proc.wait.side_effect = [subprocess.TimeoutExpired(["witnessd"], 0.01), -signal.SIGKILL]
            dmn.proc = proc
            with self.assertRaisesRegex(RuntimeError, "stopping\\nhttp stopped"):
                dmn.stop(signal.SIGTERM, timeout=0.01)
            proc.kill.assert_called_once_with()
            self.assertEqual(proc.wait.call_count, 2)


class DaemonLifecycleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = cls.d = make_tmpdir(cls, "ops")
        cls.token, cls.tfile = write_token(d)
        cls.c = new_constellation(d, "ops", 4, committee=4, dead_man=60)
        os.makedirs(os.path.join(d, "logs"))

    def daemon(self, kind: str, role: str = "witness", idx: int = 0, store: str | None = None, args=()) -> Daemon:
        c = self.c
        key = (c["committee"] if role == "standby" else c["keys"])[idx]
        ext = "redb" if kind == "rust" else "db"
        store = store or os.path.join(self.d, f"{role}-{kind}-{os.urandom(3).hex()}.{ext}")
        dmn = Daemon(kind, key, c["registry"], c["cid"], store, store + ".log", role=role,
                     args=["--admin-token", self.tfile, *args])
        self.addCleanup(lambda: dmn.proc and dmn.stop(signal.SIGKILL))
        return dmn

    def test_clean_stop_on_sigterm_and_sigint(self):
        for kind in KINDS:
            for role in ("witness", "standby"):
                for sig in (signal.SIGTERM, signal.SIGINT):
                    with self.subTest(kind=kind, role=role, sig=sig.name):
                        dmn = self.daemon(kind, role).start()
                        pk = http(dmn.url, "/v0/info")[1]["ok"]["pk"]
                        t = time.monotonic()
                        code = dmn.stop(sig)
                        self.assertEqual(code, 0)
                        self.assertLess(time.monotonic() - t, 10)
                        log = open(dmn.log).read()
                        self.assertEqual(log.strip().splitlines()[-1], "stopped", log[-300:])
                        self.assertNotIn("Traceback", log)
                        self.assertTrue(port_free(dmn.port), "port still bound after exit")
                        dmn.start()                                   # same store, same identity
                        self.assertEqual(http(dmn.url, "/v0/info")[1]["ok"]["pk"], pk)
                        dmn.stop()

    def test_uninitialised_witness_store_is_refused_by_default(self):
        """Was ``test_require_existing_store_refuses_missing_or_unjoined_state``: the refusal that needed
        ``--require-existing-store`` is now the default (and the flag a no-op). The store ``init-store
        --adopt`` makes (a witness waiting for ADOPT) used to be refused as 'unjoined'; it is a legitimate
        initialised store now and restarts, still waiting."""
        for kind in KINDS:
            with self.subTest(kind=kind):
                ext = "redb" if kind == "rust" else "db"
                store = os.path.join(self.d, f"resume-{kind}.{ext}")
                port = free_port()
                base = ["run", "--key", self.c["keys"][0], "--registry", self.c["registry"],
                        "--constellation", self.c["cid"], "--store", store, "--port", str(port)]

                for extra in ((), ("--require-existing-store",)):
                    missing = run_cli(daemon_cmd(kind, *base, *extra), timeout=15)
                    self.assertNotEqual(missing.returncode, 0)
                    self.assertIn("init-store", missing.stderr)
                    self.assertFalse(os.path.exists(store), "a restart created a missing store")
                    self.assertTrue(port_free(port), "a restart opened a listener")

                with open(store, "wb"):
                    pass
                empty = run_cli(daemon_cmd(kind, *base), timeout=15)
                self.assertNotEqual(empty.returncode, 0)
                self.assertIn("init-store", empty.stderr)
                self.assertTrue(port_free(port), "an empty store opened a listener")
                os.unlink(store)
                for leftover in (store + "-wal", store + "-shm"):
                    if os.path.exists(leftover):
                        os.unlink(leftover)

                waiting = self.daemon(kind, store=store, args=["--adopt"]).start()
                self.assertEqual(waiting.stop(), 0)
                # Restarted WITHOUT --adopt it still waits (the store says so): it never joins version 0 bare.
                again = self.daemon(kind, store=store).start()
                self.assertIsNone(http(again.url, "/v0/info")[1]["ok"]["constellation"])
                self.assertEqual(again.stop(), 0)
                if kind == "rust":
                    memory = run_cli(daemon_cmd(kind, *base, "--require-existing-store", "--unsafe-memory-store"), timeout=15)
                    self.assertNotEqual(memory.returncode, 0)
                    self.assertIn("--unsafe-memory-store", memory.stderr)

    @requires_rust
    def test_unsafe_memory_store_joins_the_constellation_and_is_gated(self):
        """Regression: after init-store, a witness started with ``--unsafe-memory-store`` waited for ADOPT
        (``/v0/info`` constellation null) because the memory store has no marker row. It joins version 0 of
        the constellation on the command line, votes, and keeps nothing; it refuses a non-loopback host and
        a --store that exists, so it cannot replace a real witness by accident."""
        store = os.path.join(self.d, f"memory-{os.urandom(3).hex()}.redb")        # never created
        c = new_constellation(os.path.join(self.d, "mem-c"), "mem", 4)            # no successor committee: plain spends
        dmn = Daemon("rust", c["keys"][0], c["registry"], c["cid"], store, store + ".log", args=["--unsafe-memory-store"])
        self.addCleanup(lambda: dmn.proc and dmn.stop(signal.SIGKILL))
        dmn.initialised = True                                                     # no init-store, on purpose
        dmn.start()
        info = http(dmn.url, "/v0/info")[1]["ok"]
        self.assertEqual(info["constellation"], c["cid"])
        code, body, _ = http(dmn.url, "/v0/spend", {"request": Spender(c["cid"]).request("memory")})
        self.assertEqual(code, 200, body)
        self.assertEqual(body["ok"]["constellation"], c["cid"])
        with open(dmn.log) as log:
            self.assertIn("WARNING --unsafe-memory-store", log.read())
        self.assertEqual(dmn.stop(), 0)
        self.assertFalse(os.path.lexists(store), "the memory store wrote a file")

        base = ["run", "--key", c["keys"][0], "--registry", c["registry"],
                "--constellation", c["cid"], "--port", str(free_port()), "--unsafe-memory-store"]
        existing = os.path.join(self.d, "memory-existing.redb")
        init = run_cli(daemon_cmd("rust", "init-store", "--key", c["keys"][0], "--registry", c["registry"],
                                  "--constellation", c["cid"], "--store", existing))
        self.assertEqual(init.returncode, 0, init.stderr)
        r = run_cli(daemon_cmd("rust", *base, "--store", existing), timeout=15)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("refusing", r.stderr)
        r = run_cli(daemon_cmd("rust", *base, "--store", store, "--host", "0.0.0.0"), timeout=15)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("loopback", r.stderr)

    def test_restart_on_the_initialised_store_resumes_votes(self):
        for kind in KINDS:
            with self.subTest(kind=kind):
                ext = "redb" if kind == "rust" else "db"
                store = os.path.join(self.d, f"voted-{kind}.{ext}")
                c = new_constellation(os.path.join(self.d, f"voted-{kind}-c"), "voted", 4)
                dmn = Daemon(kind, c["keys"][0], c["registry"], c["cid"], store, store + ".log")
                self.addCleanup(lambda: dmn.proc and dmn.stop(signal.SIGKILL))
                dmn.start()
                req = Spender(c["cid"]).request(f"resume-{kind}")
                code, body, _ = http(dmn.url, "/v0/spend", {"request": req})
                self.assertEqual(code, 200, body)
                vote = body["ok"]
                self.assertEqual(dmn.stop(), 0)

                resumed = Daemon(kind, c["keys"][0], c["registry"], c["cid"], store, store + ".log")
                self.addCleanup(lambda: resumed.proc and resumed.stop(signal.SIGKILL))
                resumed.start()
                status = http(resumed.url, "/v0/status", {"sigil": req["sigil"]})[1]["ok"]
                self.assertEqual(status["votes"], [vote])
                self.assertEqual(resumed.stop(), 0)

    def test_uninitialised_standby_store_is_refused_by_default(self):
        """Was ``test_require_existing_standby_store_refuses_missing_or_unjoined_state``: refused by default
        now; a store made by ``init-store --standby --wait`` (unjoined) is initialised and restarts."""
        for kind in KINDS:
            with self.subTest(kind=kind):
                ext = "redb" if kind == "rust" else "db"
                store = os.path.join(self.d, f"standby-resume-{kind}.{ext}")
                port = free_port()
                base = ["standby", "--key", self.c["committee"][0], "--registry", self.c["registry"],
                        "--constellation", self.c["cid"], "--store", store, "--port", str(port)]

                for extra in ((), ("--require-existing-store",)):
                    missing = run_cli(daemon_cmd(kind, *base, *extra), timeout=15)
                    self.assertNotEqual(missing.returncode, 0)
                    self.assertIn("init-store", missing.stderr)
                    self.assertFalse(os.path.exists(store), "a restart created a missing store")
                    self.assertTrue(port_free(port), "a restart opened a listener")

                with open(store, "wb"):
                    pass
                empty = run_cli(daemon_cmd(kind, *base), timeout=15)
                self.assertNotEqual(empty.returncode, 0)
                self.assertTrue(port_free(port), "an empty store opened a listener")
                os.unlink(store)
                for leftover in (store + "-wal", store + "-shm"):
                    if os.path.exists(leftover):
                        os.unlink(leftover)

                waiting = self.daemon(kind, role="standby", store=store, args=["--wait"]).start()
                self.assertEqual(waiting.stop(), 0)
                again = self.daemon(kind, role="standby", store=store).start()   # restarts without --wait: still waiting
                self.assertIsNone(http(again.url, "/v0/info")[1]["ok"]["constellation"])
                self.assertEqual(again.stop(), 0)

    def test_sigterm_under_load_keeps_every_answered_vote(self):
        for kind in KINDS:
            with self.subTest(kind=kind):
                dmn = self.daemon(kind, args=())
                # A plain witness of a constellation without a committee: votes need no acks.
                c2 = new_constellation(os.path.join(self.d, f"load-{kind}"), "load", 4)
                dmn.registry, dmn.cid, dmn.key = c2["registry"], c2["cid"], c2["keys"][0]
                dmn.start()
                sp = Spender(c2["cid"])
                reqs = [sp.request(str(i)) for i in range(400)]
                got: dict = {}
                lock = threading.Lock()
                started = threading.Event()

                def client(chunk):
                    for r in chunk:
                        started.set()
                        try:
                            code, body, _ = http(dmn.url, "/v0/spend", {"request": r}, timeout=5)
                        except OSError:
                            return
                        if code == 200:
                            with lock:
                                got[r["sigil"]] = body["ok"]

                threads = [threading.Thread(target=client, args=(reqs[i::4],)) for i in range(4)]
                for t in threads:
                    t.start()
                started.wait(10)
                deadline = time.monotonic() + 10
                while len(got) < 40 and time.monotonic() < deadline:
                    time.sleep(0.005)
                self.assertEqual(dmn.stop(signal.SIGTERM), 0)
                for t in threads:
                    t.join(30)
                self.assertGreater(len(got), 0)
                dmn.start()
                for s, vote in got.items():
                    st = http(dmn.url, "/v0/status", {"sigil": s})[1]["ok"]
                    self.assertEqual(st["votes"], [vote], f"{kind}: an answered vote was lost on SIGTERM")
                # Nothing beyond what clients sent was invented, and unanswered ones are either absent or bound.
                bound = sum(1 for r in reqs if http(dmn.url, "/v0/status", {"sigil": r["sigil"]})[1]["ok"]["tid"])
                self.assertGreaterEqual(bound, len(got))
                self.assertLessEqual(bound, len(reqs))
                dmn.stop()


class BadConfigTests(unittest.TestCase):
    """Each bad configuration: non-zero exit within 15 s, nothing served, and a last output
    line naming the problem."""

    @classmethod
    def setUpClass(cls):
        d = cls.d = make_tmpdir(cls, "cfg")
        cls.c = new_constellation(d, "cfg", 4)
        # A second constellation whose genesis also names key 0 (store-constellation mix-up).
        k0pub = cls.c["keys"][0][:-5] + ".pub"
        others = [os.path.join(d, "keys", f"other-{i}.json") for i in range(3)]
        for k in others:
            witnessd("keygen", "--out", k)
        cls.other_cid = witnessd("genesis", "--name", "other", "--out", cls.c["registry"],
                                 "--keys", k0pub, *(k[:-5] + ".pub" for k in others))

        def w(name, text):
            p = os.path.join(d, name)
            with open(p, "w") as f:
                f.write(text)
            return p

        with open(cls.c["keys"][0]) as f:
            seed = json.load(f)["seed"]
        with open(cls.c["registry"]) as f:
            reg = json.load(f)
        reg[cls.c["cid"]][0]["body"]["name"] = "tampered"
        cls.files = {
            "bad_json": w("bad.json", "{nope"),
            "mismatch": w("mismatch.json", json.dumps({"seed": seed, "pk": "ab" * 32})),
            "empty_token": w("empty.token", "\n"),
            "garbage": w("garbage.store", "this is not a database" * 100),
            "tampered": w("tampered.json", json.dumps(reg)),
        }
        cls.outsider = os.path.join(d, "outsider.json")
        witnessd("keygen", "--out", cls.outsider)
        cls.listener = socket.socket()
        cls.listener.bind(("127.0.0.1", 0))
        cls.listener.listen()
        cls.addClassCleanup(cls.listener.close)
        cls.bound = {}
        for kind in KINDS:   # a store that belongs to key 0 of cfg
            st = os.path.join(d, f"bound-{kind}.{'redb' if kind == 'rust' else 'db'}")
            Daemon(kind, cls.c["keys"][0], cls.c["registry"], cls.c["cid"], st, st + ".log").start().stop()
            cls.bound[kind] = st

    def run_daemon(self, kind, *, sub="run", key=None, registry=None, cid=None, store=None, port=None, extra=()):
        ext = "redb" if kind == "rust" else "db"
        if store is None:
            # A default store is a properly initialised one (a missing store is refused before any other
            # setup is looked at), so each case reaches the check it is about. A key or constellation
            # that init-store itself refuses leaves no store, and run then refuses the missing store.
            store = os.path.join(self.d, f"{kind}-{os.urandom(4).hex()}.{ext}")
            init = ["init-store", "--key", key or self.c["keys"][0], "--registry", registry or self.c["registry"],
                    "--constellation", cid or self.c["cid"], "--store", store]
            if sub == "standby":
                init.append("--standby")
            run_cli(daemon_cmd(kind, *init), timeout=15)
        port = port or free_port()
        args = [sub, "--key", key or self.c["keys"][0], "--registry", registry or self.c["registry"],
                "--constellation", cid or self.c["cid"], "--store", store, "--port", str(port), *extra]
        try:
            out = run_cli(daemon_cmd(kind, *args), timeout=15)
        except subprocess.TimeoutExpired:
            return None, "", port
        text = (out.stderr.strip() or out.stdout.strip()).splitlines()
        return out.returncode, (text[-1] if text else ""), out.stderr

    def cases(self, kind: str) -> dict:
        d, f = self.d, self.files
        return {
            "missing key file": (dict(key=os.path.join(d, "nope.json")), "nope.json"),
            "malformed key file": (dict(key=f["bad_json"]), ""),
            "key seed does not match pk": (dict(key=f["mismatch"]), "does not match"),
            "missing registry": (dict(registry=os.path.join(d, "nope-reg.json")), "nope-reg.json"),
            "tampered registry": (dict(registry=f["tampered"]), "invalid charter chain"),
            "constellation not in registry": (dict(cid="ab" * 32), "not in"),
            # init-store refuses a key outside the charter (StoreInitTests); run then finds no store
            "key not a member": (dict(key=self.outsider), "init-store"),
            "store of another key": (dict(key=self.c["keys"][1], store=self.bound[kind]), "belongs to witness key"),
            "store directory missing": (dict(store=os.path.join(d, "nodir", "x.store")), "init-store"),
            "store of another constellation": (dict(cid=self.other_cid, store=self.bound[kind]), "constellation"),
            "empty admin token": (dict(extra=("--admin-token", f["empty_token"])), "empty admin token"),
            "missing admin token": (dict(extra=("--admin-token", os.path.join(d, "nope.token"))), "nope.token"),
            "port in use": (dict(port=self.listener.getsockname()[1]), "in use"),
            "unresolvable host": (dict(extra=("--host", "999.1.1.1", "--insecure-http")), ""),
            "zero burst": (dict(extra=("--rate-limit", "5", "--rate-burst", "0")), "burst"),
            "garbage store": (dict(store=f["garbage"]), ""),
            "standby key not in committee": (dict(sub="standby"), "init-store"),   # init-store says why (StoreInitTests)
        }

    def test_bad_configs_exit_with_a_clear_error(self):
        for kind in KINDS:
            for name, (kw, hint) in self.cases(kind).items():
                with self.subTest(kind=kind, case=name):
                    code, last, _ = self.run_daemon(kind, **kw)
                    self.assertIsNotNone(code, "daemon kept running")
                    self.assertNotEqual(code, 0, last)
                    self.assertTrue(last, "no error message")
                    self.assertIn(hint.lower(), last.lower())


class DaemonConfigFindings(BadConfigTests):
    """Operability bugs in config handling (expected failures; see each test)."""

    test_bad_configs_exit_with_a_clear_error = None

    def test_python_config_errors_without_traceback(self):
        """The Python daemon reports most bad configurations with a raw traceback.

        Scenario: ``python -m sigil.witnessd run`` with a missing or malformed key file, a
        missing registry or admin-token file, a store of another key, a port in use, an
        unresolvable host, an unopenable or corrupt store, a tampered registry. It exits 1
        with a ~10-line Python traceback (FileNotFoundError, JSONDecodeError, ValueError,
        OSError, sqlite3.DatabaseError ...). Only a few checks use ``SystemExit(msg)`` (not a
        member, constellation not in registry, empty token). The Rust daemon prints one line
        ``sigil-witness: <problem>`` for all of them.

        Impact: low (operability). The exception text is on the last line, but operators and
        supervisors (systemd, docker logs) see a crash dump, and some messages lose context
        (``unable to open database file`` without the path; ``Name or service not known``
        without the host).

        Suggested fix: in ``witnessd.main``, catch ``(OSError, ValueError, sqlite3.Error)``
        around ``run``/``standby`` setup and ``raise SystemExit(f"sigil.witnessd: {path}: {e}")``,
        as the Rust ``main`` does.
        """
        tracebacks = []
        for name, (kw, _hint) in self.cases("python").items():
            _code, _last, stderr = self.run_daemon("python", **kw)
            if isinstance(stderr, str) and "Traceback" in stderr:
                tracebacks.append(name)
        self.assertEqual(tracebacks, [])

    def _rate_case(self, kind: str):
        """Start on 0.0.0.0 with each bad value: the daemon must refuse to start; if it starts,
        show it has no admission control (150 requests from one client, no 429)."""
        unlimited = []
        for value in ("-1", "nan", "-inf"):
            ext = "redb" if kind == "rust" else "db"
            store = os.path.join(self.d, f"rate-{kind}-{os.urandom(3).hex()}.{ext}")
            dmn = Daemon(kind, self.c["keys"][0], self.c["registry"], self.c["cid"], store, store + ".log",
                         host="0.0.0.0", args=[f"--rate-limit={value}", "--insecure-http"])
            try:
                dmn.start()
            except (RuntimeError, TimeoutError):
                continue   # refused: correct
            try:
                codes = {http(dmn.url, "/v0/status", {"sigil": "00" * 32})[0] for _ in range(150)}
            finally:
                dmn.stop(signal.SIGKILL)
            if 429 not in codes:
                unlimited.append(value)
        self.assertEqual(unlimited, [], f"{kind} served without a rate limit on 0.0.0.0 for --rate-limit {unlimited}")

    def test_python_refuses_negative_or_nan_rate_limit(self):
        """A negative or NaN ``--rate-limit`` silently turns admission control off.

        Scenario: ``witnessd run --host 0.0.0.0 --rate-limit -1`` (or ``nan``, ``-inf``).
        ``WitnessServer`` builds a limiter only ``if rate_limit > 0``, so any non-positive
        value means "no limit"; only ``0`` is documented to do that (WIRE.md "Admission
        control"). The same holds for ``standby``. The Rust daemon behaves the same
        (``if rate > 0.0``) for ``--rate-limit=-1``; with a space, clap happens to reject
        ``-1`` as an unknown flag.

        Impact: low. A typo in a deployment config fails open: a witness on a public address
        serves every client without a limit (resource exhaustion, AI_THREAT_MODEL §2.6).

        Suggested fix: reject ``rate_limit < 0`` and non-finite values at argument parsing
        (``argparse`` type / clap ``value_parser`` with a range), keeping ``0`` as "off".
        """
        self._rate_case("python")

    @requires_rust
    def test_rust_refuses_negative_or_nan_rate_limit(self):
        """As ``test_python_refuses_negative_or_nan_rate_limit``, for ``sigil-witness run``."""
        self._rate_case("rust")


class DockerComposeTests(unittest.TestCase):
    def smoke_compose(self, docker, project):
        command = [docker, "compose", "-p", project, "-f", os.path.join(ROOT, "docker-compose.yml"),
                   "-f", os.path.join(ROOT, "tests", "integration", "compose-smoke.yml")]
        config = subprocess.run([*command, "config", "--format", "json"], cwd=ROOT, capture_output=True,
                                text=True, timeout=60)
        self.assertEqual(config.returncode, 0, config.stderr)
        services = json.loads(config.stdout)["services"]
        self.assertEqual({svc["image"] for svc in services.values()}, {f"sigil-witness:{project}"})
        self.assertIn("/data", services["init"].get("tmpfs", []))
        return command

    def test_compose_file_validates(self):
        docker = shutil.which("docker")
        if docker is None:
            self.skipTest("docker not installed")
        if subprocess.run([docker, "compose", "version"], capture_output=True).returncode != 0:
            self.skipTest("docker compose not available")
        out = subprocess.run([docker, "compose", "-f", os.path.join(ROOT, "docker-compose.yml"), "config",
                              "--format", "json"], capture_output=True, text=True, cwd=ROOT, timeout=60)
        self.assertEqual(out.returncode, 0, out.stderr)
        cfg = json.loads(out.stdout)
        self.assertIn("/data", cfg["services"]["init"].get("tmpfs", []))
        self.assertTrue(all(svc["image"] in ("sigil-witness", "sigil-witness:latest")
                            for svc in cfg["services"].values()))
        self.smoke_compose(docker, "sigil-smoke-config")
        witnesses = {n: s for n, s in cfg["services"].items() if n.startswith("witness")}
        self.assertEqual(len(witnesses), 4)
        for name, svc in witnesses.items():
            cmd = " ".join(svc["command"])
            # Published on loopback only, so the documented --rate-limit 0 is safe (WIRE.md).
            self.assertTrue(all(p.get("host_ip") == "127.0.0.1" for p in svc["ports"]), (name, svc["ports"]))
            self.assertIn("--rate-limit 0", cmd, name)
            self.assertIn("--store /data/", cmd, name)
            self.assertEqual(svc.get("stop_signal"), "SIGTERM", name)
        self.assertTrue(os.path.exists(os.path.join(ROOT, "testnet", "docker-init.sh")))

    @unittest.skipUnless(os.environ.get("SIGIL_COMPOSE_SMOKE") == "1",
                         "set SIGIL_COMPOSE_SMOKE=1 to run the Docker lifecycle smoke test")
    def test_compose_lifecycle(self):
        docker = shutil.which("docker")
        self.assertIsNotNone(docker, "Docker is required for the opt-in smoke test")
        for port in range(7001, 7005):
            if not port_free(port):
                self.skipTest(f"host port {port} is already in use")

        # Scope the image tag to the same unique project as the containers and volumes.
        project = f"sigil-smoke-{os.getpid()}-{os.urandom(3).hex()}"
        compose = self.smoke_compose(docker, project)

        def run(*args, timeout=180):
            out = subprocess.run([*compose, *args], cwd=ROOT, capture_output=True,
                                 text=True, timeout=timeout)
            self.assertEqual(out.returncode, 0, out.stderr or out.stdout)
            return out.stdout

        def diagnostics():
            """What a CI log needs to explain a failure: container states and the last log lines."""
            for args in (("ps", "-a"), ("logs", "--no-color", "--tail=60")):
                out = subprocess.run([*compose, *args], cwd=ROOT, capture_output=True, text=True, timeout=120)
                print(f"---- docker compose {' '.join(args)}\n{out.stdout}{out.stderr}", flush=True)

        self.addCleanup(run, "down", "-v", "--remove-orphans", "--rmi", "all")

        def wait_for_witnesses():
            deadline = time.monotonic() + 30
            for port in range(7001, 7005):
                while True:
                    try:
                        with urllib.request.urlopen(f"http://127.0.0.1:{port}/v0/charters", timeout=1) as response:
                            self.assertEqual(response.status, 200)
                        break
                    except OSError:
                        if time.monotonic() >= deadline:
                            self.fail(f"witness on port {port} did not become ready")
                        time.sleep(0.1)

        def statuses(sigil):
            result = {}
            for port in range(7001, 7005):
                code, body, _ = http(f"http://127.0.0.1:{port}", "/v0/status", {"sigil": sigil})
                self.assertEqual(code, 200, (port, body))
                result[port] = body["ok"]
            return result

        try:
            self.lifecycle(docker, project, run, wait_for_witnesses, statuses)
        except BaseException:
            diagnostics()
            raise

    def lifecycle(self, docker, project, run, wait_for_witnesses, statuses):
        run("up", "-d", "--build", timeout=300)
        wait_for_witnesses()
        directory = json.loads(run("run", "--rm", "-T", "--entrypoint", "cat", "init",
                                   "/net/directory.json"))["constellations"]
        cid = next(iter(directory))
        net = RemoteNetwork(directory)
        alice, bob = Wallet("alice", net, cid), Wallet("bob", net, cid)
        asset = alice.issue("USD", 100)
        original_sigil = next(iter(alice.holdings.values()))["sigil"]
        original_tid = alice.pay(bob, asset, 10)
        bound_before = statuses(original_sigil)
        for status in bound_before.values():
            self.assertEqual(status["tid"], original_tid)
            self.assertTrue(status["votes"])

        run("kill", "-s", "SIGKILL", "witness2")
        run("start", "witness2")
        wait_for_witnesses()
        self.assertEqual(statuses(original_sigil)[7002], bound_before[7002])
        alice.pay(bob, asset, 5)

        run("down")  # Named volumes retain keys and witness stores.
        run("up", "-d")
        wait_for_witnesses()
        self.assertEqual(statuses(original_sigil), bound_before)
        again = json.loads(run("run", "--rm", "-T", "--entrypoint", "cat", "init",
                               "/net/directory.json"))["constellations"]
        self.assertEqual(again, directory)
        alice.pay(bob, asset, 5)
        self.assertEqual((alice.balance(asset), bob.balance(asset)), (80, 20))

        # A lost data volume is never re-created: its witness refuses to serve (witness3, whose store is
        # gone, must not come back with no memory of its votes) while the other three keep the
        # constellation at quorum, and re-running init changes nothing.
        run("rm", "-sf", "witness3", "init")  # a stopped container still holds its volumes
        volume = subprocess.run([docker, "volume", "ls", "-q", "--filter", f"label=com.docker.compose.project={project}",
                                 "--filter", "label=com.docker.compose.volume=data3"],
                                capture_output=True, text=True, timeout=60).stdout.split()
        self.assertEqual(len(volume), 1, volume)
        gone = subprocess.run([docker, "volume", "rm", volume[0]], capture_output=True, text=True, timeout=60)
        self.assertEqual(gone.returncode, 0, gone.stderr)
        run("up", "-d")  # init finds the constellation set up and exits; witness3 starts and refuses
        deadline = time.monotonic() + 15
        while time.monotonic() < deadline:
            try:
                with urllib.request.urlopen("http://127.0.0.1:7003/v0/charters", timeout=1):
                    self.fail("witness3 serves from a deleted volume")
            except OSError:
                pass
            time.sleep(0.5)
        self.assertIn("no witness store exists here", run("logs", "--no-color", "witness3"))
        self.assertEqual(run("run", "--rm", "-T", "--no-deps", "--entrypoint", "ls", "witness3", "-A", "/data").strip(),
                         "", "something re-created the lost store")
        self.assertIn("already set up", run("run", "--rm", "-T", "init"))
        self.assertEqual(run("run", "--rm", "-T", "--no-deps", "--entrypoint", "ls", "witness3", "-A", "/data").strip(),
                         "", "init re-created the lost store")
        alice.pay(bob, asset, 5)  # three of four witnesses are quorum
        self.assertEqual((alice.balance(asset), bob.balance(asset)), (75, 25))


if __name__ == "__main__":
    unittest.main()
