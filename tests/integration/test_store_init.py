"""A witness or standby never starts from a store it did not initialise (both daemons, real processes).

``init-store`` is the one-time first-start step. ``run`` and ``standby`` refuse a missing, empty, deleted
or foreign store, because a witness that rejoins with no memory of its votes can equivocate. The matrix:

* first start without ``init-store``: refused, nothing created, no listener;
* ``init-store``, then start, then restart on the same store: works, votes survive;
* ``init-store`` twice: the second changes nothing;
* restart after the store was deleted: refused (and nothing re-created);
* a store of another key, another constellation or the other role: refused, by ``run`` and by ``init-store``;
* SIGKILL during ``init-store`` at many moments: ``init-store`` can be retried and the daemon then starts;
* a witness for ADOPT and a standby that waits keep waiting across restarts without the flags;
* both daemons print the same ``init-store`` report.
"""

import json
import os
import random
import signal
import subprocess
import sys
import time
import unittest

from sigil.store import WitnessStore
from tests.integration.compat_harness import (Daemon, daemon_cmd, env, free_port, http, make_tmpdir, new_constellation,
                                              requires_rust, run_cli, rust_available, ROOT)
from tests.integration.test_daemon_ops import Spender, port_free

KINDS = ["python"] + (["rust"] if rust_available() else [])


def ext(kind: str) -> str:
    return "redb" if kind == "rust" else "db"


def remove_store(store: str) -> None:
    for path in (store, store + "-wal", store + "-shm", store + ".log"):
        if os.path.exists(path):
            os.unlink(path)


class StoreInitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = cls.d = make_tmpdir(cls, "init")
        cls.c = new_constellation(d, "init", 4, committee=4, dead_man=60)
        # A constellation without a successor committee: its witnesses vote without mirror acks.
        cls.plain = new_constellation(os.path.join(d, "plain"), "plain", 4)

    def store(self, kind: str, name: str = "s") -> str:
        return os.path.join(self.d, f"{name}-{kind}-{os.urandom(3).hex()}.{ext(kind)}")

    def args(self, store, *, key=None, role="witness", c=None):
        c = c or self.c
        key = key or (c["committee"][0] if role == "standby" else c["keys"][0])
        return ["--key", key, "--registry", c["registry"], "--constellation", c["cid"], "--store", store]

    def init(self, kind, store, *extra, role="witness", **kw):
        sub = ["init-store", *self.args(store, role=role, **kw), *(["--standby"] if role == "standby" else []), *extra]
        return run_cli(daemon_cmd(kind, *sub), timeout=30)

    def run_(self, kind, store, *extra, role="witness", timeout=15, **kw):
        sub = ["standby" if role == "standby" else "run", *self.args(store, role=role, **kw), "--port", str(free_port()), *extra]
        return run_cli(daemon_cmd(kind, *sub), timeout=timeout)

    def daemon(self, kind, store, role="witness", args=(), **kw):
        c = kw.pop("c", self.c)
        key = kw.pop("key", None) or (c["committee"][0] if role == "standby" else c["keys"][0])
        dmn = Daemon(kind, key, c["registry"], c["cid"], store, store + ".log", role=role, args=list(args), **kw)
        self.addCleanup(lambda: dmn.proc and dmn.stop(signal.SIGKILL))
        return dmn

    # ------------------------------------------------------------------ the matrix

    def test_first_start_without_init_store_is_refused(self):
        for kind in KINDS:
            for role in ("witness", "standby"):
                with self.subTest(kind=kind, role=role):
                    store = self.store(kind)
                    out = self.run_(kind, store, role=role)
                    self.assertNotEqual(out.returncode, 0)
                    self.assertIn("init-store", out.stderr)
                    self.assertIn("rotate", out.stderr)   # the lost-store advice
                    self.assertFalse(os.path.lexists(store), "the refused start created a store")

    def test_init_then_start_then_restart_keeps_votes(self):
        for kind in KINDS:
            for role in ("witness", "standby"):
                with self.subTest(kind=kind, role=role):
                    store = self.store(kind)
                    cons = self.plain if role == "witness" else self.c   # the plain one votes without committee acks
                    first = self.init(kind, store, role=role, c=cons)
                    self.assertEqual(first.returncode, 0, first.stderr)
                    report = json.loads(first.stdout)
                    self.assertEqual((report["role"], report["join"], report["created"]), (role, "genesis", True))
                    again = self.init(kind, store, role=role, c=cons)   # idempotent: nothing changes
                    self.assertEqual(again.returncode, 0, again.stderr)
                    self.assertEqual(json.loads(again.stdout), {**report, "created": False})
                    dmn = self.daemon(kind, store, role=role, c=cons).start()
                    self.assertIsNotNone(http(dmn.url, "/v0/info")[1]["ok"]["constellation"])
                    vote = None
                    if role == "witness":
                        req = Spender(self.plain["cid"]).request(f"init-{kind}")
                        code, body, _ = http(dmn.url, "/v0/spend", {"request": req})
                        self.assertEqual(code, 200, body)
                        vote = body["ok"]
                    self.assertEqual(dmn.stop(), 0)
                    dmn.start()   # restart on the same store (no init: the object is already initialised)
                    if role == "witness":
                        status = http(dmn.url, "/v0/status", {"sigil": req["sigil"]})[1]["ok"]
                        self.assertEqual(status["votes"], [vote])
                    self.assertEqual(dmn.stop(), 0)
                    # init-store is not needed, and does nothing, after the daemon has run
                    self.assertEqual(json.loads(self.init(kind, store, role=role, c=cons).stdout)["created"], False)

    def test_restart_after_the_store_was_deleted_is_refused(self):
        for kind in KINDS:
            for role in ("witness", "standby"):
                with self.subTest(kind=kind, role=role):
                    store = self.store(kind)
                    dmn = self.daemon(kind, store, role=role).start()   # first start: initialised
                    self.assertEqual(dmn.stop(), 0)
                    remove_store(store)
                    port = free_port()
                    out = run_cli(daemon_cmd(kind, "standby" if role == "standby" else "run", *self.args(store, role=role),
                                             "--port", str(port)), timeout=15)
                    self.assertNotEqual(out.returncode, 0)
                    self.assertIn("init-store", out.stderr)
                    self.assertFalse(os.path.lexists(store), "the refused restart re-created the store")
                    self.assertTrue(port_free(port))
                    with self.assertRaises((RuntimeError, TimeoutError)):
                        dmn.start()   # the same Daemon object is not re-initialised either
                    self.assertFalse(os.path.lexists(store))
                    # An emptied store (the file is there, its content is not) is refused alike.
                    open(store, "wb").close()
                    out = self.run_(kind, store, role=role)
                    self.assertNotEqual(out.returncode, 0)
                    self.assertIn("init-store", out.stderr)

    def test_a_store_of_another_key_constellation_or_role_is_refused(self):
        for kind in KINDS:
            with self.subTest(kind=kind):
                store = self.store(kind)
                self.assertEqual(self.init(kind, store).returncode, 0)
                before = os.stat(store).st_size
                # another witness's key on this store: run and init-store both refuse
                out = self.run_(kind, store, key=self.c["keys"][1])
                self.assertNotEqual(out.returncode, 0)
                self.assertIn("belongs to witness key", out.stderr)
                out = self.init(kind, store, key=self.c["keys"][1])
                self.assertNotEqual(out.returncode, 0)
                self.assertIn("belongs to witness key", out.stderr)
                # the same key in another constellation (its charter names this key too)
                other = new_constellation(os.path.join(self.d, f"mix-{kind}-{os.urandom(2).hex()}"), "mix", 4)
                # a charter that also names key 0 of the first constellation
                mix_cid = subprocess.run([sys.executable, "-m", "sigil.witnessd", "genesis", "--name", "mix", "--out",
                                          other["registry"], "--keys", self.c["keys"][0][:-5] + ".pub",
                                          *(k[:-5] + ".pub" for k in other["keys"][1:])],
                                         env=env(), cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
                wrong = ["--key", self.c["keys"][0], "--registry", other["registry"], "--constellation", mix_cid, "--store", store]
                for sub in ("run", "init-store"):
                    out = run_cli(daemon_cmd(kind, sub, *wrong, *(["--port", str(free_port())] if sub == "run" else [])), timeout=15)
                    self.assertNotEqual(out.returncode, 0, sub)
                    self.assertIn("belongs to constellation", out.stderr)
                # the standby command and a standby init on a witness store
                out = run_cli(daemon_cmd(kind, "standby", *self.args(store), "--port", str(free_port())), timeout=15)
                self.assertNotEqual(out.returncode, 0)
                out = self.init(kind, store, role="standby", key=self.c["keys"][0])
                self.assertNotEqual(out.returncode, 0)
                self.assertEqual(os.stat(store).st_size, before, "a refusal changed the store")
                dmn = self.daemon(kind, store).start()   # the rightful owner still starts
                self.assertEqual(dmn.stop(), 0)

    def test_init_store_refuses_what_run_would_not_serve(self):
        for kind in KINDS:
            with self.subTest(kind=kind):
                outsider = os.path.join(self.d, f"outsider-{kind}.json")
                subprocess.run([sys.executable, "-m", "sigil.witnessd", "keygen", "--out", outsider], env=env(), cwd=ROOT,
                               check=True, capture_output=True)
                store = self.store(kind)
                out = self.init(kind, store, key=outsider)
                self.assertNotEqual(out.returncode, 0)
                self.assertIn("not a member", out.stderr)
                out = self.init(kind, store, role="standby", key=self.c["keys"][0])   # a witness key, not in the committee
                self.assertNotEqual(out.returncode, 0)
                self.assertIn("successor committee", out.stderr)
                out = run_cli(daemon_cmd(kind, "init-store", "--key", self.c["keys"][0], "--registry", self.c["registry"],
                                         "--constellation", "ab" * 32, "--store", store), timeout=15)
                self.assertNotEqual(out.returncode, 0)
                self.assertIn("not in", out.stderr)

    def test_a_join_that_waits_is_kept_across_restarts(self):
        """``init-store --adopt`` (rotation) and ``--standby --wait``: the store records that nothing is joined,
        and a restart without the flag still waits instead of joining version 0."""
        for kind in KINDS:
            with self.subTest(kind=kind):
                store = self.store(kind)
                out = self.init(kind, store, "--adopt")
                self.assertEqual(json.loads(out.stdout)["join"], "adopt", out.stderr)
                again = self.init(kind, store)   # same store, now claiming to join v0: refused
                self.assertNotEqual(again.returncode, 0)
                self.assertIn("join", again.stderr)
                dmn = self.daemon(kind, store).start()
                self.assertIsNone(http(dmn.url, "/v0/info")[1]["ok"]["constellation"])
                self.assertEqual(dmn.stop(), 0)
                sb = self.store(kind, "sb")
                out = self.init(kind, sb, "--wait", role="standby")
                self.assertEqual(json.loads(out.stdout)["join"], "wait", out.stderr)
                dmn = self.daemon(kind, sb, role="standby").start()
                self.assertIsNone(http(dmn.url, "/v0/info")[1]["ok"]["constellation"])
                self.assertEqual(dmn.stop(), 0)

    def test_the_deprecated_flags_are_accepted_and_change_nothing(self):
        for kind in KINDS:
            with self.subTest(kind=kind):
                store = self.store(kind)
                out = self.run_(kind, store, "--require-existing-store")
                self.assertNotEqual(out.returncode, 0)
                self.assertFalse(os.path.lexists(store))
                dmn = self.daemon(kind, store, args=["--require-existing-store"]).start()   # initialised first
                self.assertEqual(dmn.stop(), 0)

    # ------------------------------------------------------------------ crashes

    def test_sigkill_during_init_store_can_be_retried(self):
        """Kill ``init-store`` at many moments: whatever is left, either the daemon refuses it (nothing
        initialised) or it is a complete store; a retried ``init-store`` always succeeds and the daemon then starts."""
        rng = random.Random(20260101)
        for kind in KINDS:
            for role in ("witness", "standby"):
                with self.subTest(kind=kind, role=role):
                    refused = started = 0
                    for attempt in range(10):
                        store = self.store(kind, "crash")
                        cmd = daemon_cmd(kind, "init-store", *self.args(store, role=role), *(["--standby"] if role == "standby" else []))
                        p = subprocess.Popen(cmd, env=env(), cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                        time.sleep(rng.uniform(0.0, 0.25 if kind == "python" else 0.08))
                        p.kill()
                        p.wait()
                        try:   # refused (nothing initialised) or, if init finished first, it serves until the timeout
                            out = self.run_(kind, store, role=role, timeout=5)
                        except subprocess.TimeoutExpired:
                            started += 1
                        else:
                            refused += 1
                            self.assertNotEqual(out.returncode, 0)
                            self.assertIn("init-store", out.stderr, out.stderr)
                        retry = self.init(kind, store, role=role)
                        self.assertEqual(retry.returncode, 0, f"attempt {attempt}: {retry.stderr}")
                        dmn = self.daemon(kind, store, role=role)
                        dmn.initialised = True
                        dmn.start()
                        self.assertIsNotNone(http(dmn.url, "/v0/info")[1]["ok"]["constellation"])
                        self.assertEqual(dmn.stop(), 0)
                    self.assertGreaterEqual(refused + started, 10)

    def test_python_partial_initialisation_is_completed_by_a_retry(self):
        """A crash after the key was written but before the join / marker (the gaps of the Python
        store): ``run`` refuses it, ``init-store`` completes it."""
        store = self.store("python", "partial")
        s = WitnessStore(store)
        with open(self.c["keys"][0]) as f:
            pk = json.load(f)["pk"]
        s.append([("pk", "", pk)])
        s.close()
        out = self.run_("python", store)
        self.assertNotEqual(out.returncode, 0)
        self.assertIn("init-store", out.stderr)
        retry = self.init("python", store)
        self.assertEqual(retry.returncode, 0, retry.stderr)
        dmn = self.daemon("python", store).start()
        self.assertEqual(dmn.stop(), 0)

    def test_a_store_older_than_the_marker_still_starts(self):
        """A store a previous version wrote (key and membership, no marker) is initialised by what it holds."""
        store = self.store("python", "legacy")
        s = WitnessStore(store)
        with open(self.c["keys"][0]) as f:
            pk = json.load(f)["pk"]
        s.append([("pk", "", pk), ("member", "", [self.c["cid"], 0])])
        s.close()
        dmn = self.daemon("python", store)
        dmn.initialised = True
        dmn.start()
        self.assertEqual(http(dmn.url, "/v0/info")[1]["ok"]["constellation"], self.c["cid"])
        self.assertEqual(dmn.stop(), 0)
        # ... but pk alone (never joined) is not an initialised store
        bare = self.store("python", "bare")
        s = WitnessStore(bare)
        s.append([("pk", "", pk)])
        s.close()
        self.assertNotEqual(self.run_("python", bare).returncode, 0)

    @requires_rust
    def test_both_daemons_report_the_same_init(self):
        for role in ("witness", "standby"):
            for extra in ((), ("--wait",) if role == "standby" else ("--adopt",)):
                reports = []
                for kind in ("python", "rust"):
                    store = self.store(kind)
                    out = self.init(kind, store, *extra, role=role)
                    self.assertEqual(out.returncode, 0, out.stderr)
                    reports.append({**json.loads(out.stdout), "store": ""})
                self.assertEqual(reports[0], reports[1], (role, extra))

    def test_stamps_are_created_and_pinned_by_init_store(self):
        for kind in KINDS:
            with self.subTest(kind=kind):
                store = self.store(kind)
                out = self.init(kind, store, "--stamps")
                self.assertEqual(out.returncode, 0, out.stderr)
                self.assertTrue(os.path.exists(store + ".stamps.json"))
                self.assertEqual(self.init(kind, store, "--stamps").returncode, 0)
                token = os.path.join(self.d, "stamp.token")
                with open(token, "w") as f:
                    f.write("t" * 16 + "\n")
                dmn = self.daemon(kind, store, args=["--stamps", "--stamp-token", token])
                dmn.initialised = True
                dmn.start()
                self.assertEqual(dmn.stop(), 0)


if __name__ == "__main__":
    unittest.main()
