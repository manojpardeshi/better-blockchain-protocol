"""Fault-injection (chaos) integration tests: real Rust and Python witness processes over HTTP.

    python -m unittest discover -s tests/integration -t .        # fast default, a few minutes
    SIGIL_CHAOS_SEEDS=1-40 SIGIL_CHAOS_OPS=60 python -m unittest tests.integration.chaos.test_chaos
    python -m tests.integration.chaos.run --minutes 60 --out stats.json   # long runs with statistics

Skipped when the Rust witness binary (``rust/target/release/sigil-witness``, or
``$SIGIL_WITNESS_BIN``) is missing. See ``run.py`` for the harness and ``invariants.py``
for what is checked.

* ``SeededChaos`` runs whole randomized constellations under every fault type and asserts
  the global safety invariants, and liveness once the faults heal.
* ``Scenarios`` drive one fault at a time deterministically (delayed request past expiry,
  disk full, partition longer than ``dead_man``, Byzantine witnesses within *f*).
* ``NonVacuity`` shows the checks have teeth: a witness that votes without persisting, one
  that skips the expiry check, Byzantine witnesses beyond *f* and clocks beyond the skew
  bound must each be reported as violations.
* ``Findings`` are product bugs found by the harness, as ``expectedFailure`` tests: a
  malformed STATUS from one Byzantine witness crashes honest wallets; a pledge released under
  rule 3 is resurrected (and can be completed) after a succession; an atomic swap interrupted
  after its kill switches were released can never be finished or aborted; a failed succession
  attempt fences standby members and halts a live home. The seeded runs report the last three
  as ``known:`` liveness entries instead of failing.

* ``TlsMode``, ``StampsMode`` and ``BondsMode`` cover the opt-in modes (``--tls``, ``--stamps``, ``--bonds``):
  a deterministic smoke test each, and one mutation test per invariant (a deliberately broken component the
  invariant must catch) with a control where the real component is not reported.

Environment: ``SIGIL_CHAOS_SEEDS`` (default 101,102,103), ``SIGIL_CHAOS_OPS`` (18),
``SIGIL_CHAOS_STRICT_LIVENESS`` (1), ``SIGIL_CHAOS_VERBOSE``, ``SIGIL_CHAOS_TRACE`` (Python
witnesses log the traceback behind every HTTP 500), ``SIGIL_CHAOS_KEEP_FAILED`` (keep the
directories of failed runs), ``SIGIL_CHAOS_RUST_MUTANTS=1`` (build and check mutated Rust
witnesses).
"""

import io
import json
import os
import random
import shutil
import tempfile
import threading
import time
import unittest
from contextlib import redirect_stdout
from types import SimpleNamespace
from unittest.mock import Mock, patch

from sigil import model
from sigil.charter import Registry
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness, RotationIncomplete
from sigil.wallet import SealFailed, request_seal
from sigil.witness import Rejected

from . import invariants
from .cluster import ChaosCluster, Cluster
from .run import ChaosRun, Config, _seeds, main, rust_available

QUIET = os.environ.get("SIGIL_CHAOS_VERBOSE") != "1"


def _log(line):
    if not QUIET:
        print(line, flush=True)


def kinds_of(violations) -> set:
    return {v["kind"] for v in violations}


class HarnessCheckpointRecovery(unittest.TestCase):
    def test_rotation_uses_local_charter_when_old_members_are_unreachable(self):
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=46, skew="none", hooks=False), workdir=directory)
            cid = run.c.create("orion", ["python"] * 4)
            run.cids = [cid]
            run.directory[cid] = [run.c.url(i) for i in run.c.indices(cid)]
            with open(run.c.registry) as f:
                chain = json.load(f)[cid]
            with self.assertRaisesRegex(ValueError, "unknown constellation"):
                RemoteNetwork({cid: run.directory[cid]}, timeout=0.1)._current(cid)

            def rotate(net, target, _new_urls, _token):
                self.assertEqual(target, cid)
                self.assertEqual(net._current(cid)[0], chain)
                return 1

            try:
                # No witness process is started, so every remote charter fetch fails.
                with patch.object(run.c, "add_members", return_value=[]), \
                     patch.object(run, "_start_new", return_value=[]), \
                     patch.object(RemoteNetwork, "rotate", autospec=True, side_effect=rotate), \
                     patch.object(run.c, "write_chain") as write_chain, \
                     patch.object(run, "_publish") as publish:
                    self.assertEqual(run.op_rotate(random.Random(0)), "ok")
                    write_chain.assert_called_once_with(cid, chain)
                    publish.assert_called_once_with(cid, [], [])
            finally:
                run.c.teardown()

    def test_deferred_rotation_remains_a_liveness_failure_if_heal_cannot_complete_it(self):
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=12, skew="none"), workdir=directory)
            def cannot_rotate(*_args):
                raise RuntimeError("no quorum")

            net = SimpleNamespace(rotate=cannot_rotate)
            run.deferred_rotations.append(("cid", ["new"], net, None))
            with patch.object(run, "_restart_down"):
                run._complete_deferred_rotations()
            self.assertEqual(run.liveness, [{"kind": "rotation-unfinished", "constellation": "cid",
                                             "new_members": ["new"]}])
            self.assertEqual(run.faults["rotation-recovered"], 0)

    def test_deferred_installed_rotation_reuses_its_checkpoint(self):
        checkpoint = [["sigil", 0, "tid"]]
        incomplete = RotationIncomplete(1, ["new"])
        incomplete.checkpoint = checkpoint
        chain = [{"body": {"version": 1}}]
        net = SimpleNamespace(registry=SimpleNamespace(chain=lambda _cid: chain))
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=12, skew="none"), workdir=directory)
            run.deferred_rotations.append(("cid", ["new"], net, incomplete))
            seen = []
            with patch.object(run, "_finish_rotation", side_effect=lambda _n, _c, e: seen.append(e.checkpoint) or 1), \
                 patch.object(run.c, "write_chain") as write_chain, \
                 patch.object(run, "_publish") as publish:
                run._complete_deferred_rotations()
            self.assertEqual(seen, [checkpoint])
            write_chain.assert_called_once_with("cid", chain)
            publish.assert_called_once_with("cid", ["new"], [])
            self.assertEqual(run.faults["rotation-recovered"], 1)
            self.assertFalse(run.deferred_rotations)

    def test_incomplete_rotation_reuses_its_checkpoint(self):
        checkpoint = [["sigil", 0, "tid"]]
        incomplete = RotationIncomplete(1, ["new"])
        incomplete.checkpoint = checkpoint
        net = SimpleNamespace(registry=SimpleNamespace(chain=lambda _cid: [{"body": {"version": 1}}]))
        calls = []

        class Member:
            def __init__(self, url, *_args, **_kwargs):
                self.url = url
                self.cid = None if url == "new" else "cid"

            def freeze(self, _nxt, ck=None):
                self.assert_checkpoint(ck)
                calls.append("freeze")
                return "signature", {}

            def gossip(self, _chains):
                pass

            def adopt(self, _cid, _version, _snapshots, ck=None):
                self.assert_checkpoint(ck)
                calls.append("adopt")

            @staticmethod
            def assert_checkpoint(ck):
                if ck != checkpoint:
                    raise Rejected("missing checkpoint")

        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=12, skew="none"), workdir=directory)
            run.directory = {"cid": ["old"]}
            with patch("tests.integration.chaos.run.RemoteWitness", Member):
                self.assertEqual(run._finish_rotation(net, "cid", incomplete), 1)
        self.assertEqual(calls, ["freeze", "adopt"])

    def test_incomplete_succession_reuses_its_checkpoint(self):
        checkpoint = [["sigil", 0, "tid"]]
        incomplete = RotationIncomplete(1, ["new", "new_k"])
        incomplete.checkpoint = checkpoint
        net = SimpleNamespace(registry=SimpleNamespace(chain=lambda _cid: [{"body": {"version": 1}}]))
        calls = []

        class Member:
            def __init__(self, url, *_args, **_kwargs):
                self.url = url
                self.cid = None if url == "new" else "cid"

            def freeze(self, _nxt, ck=None):
                if ck != checkpoint:
                    raise Rejected("missing checkpoint")
                calls.append("freeze")
                return "signature", {}

            def gossip(self, _chains):
                pass

            def adopt(self, _cid, _version, _snapshots, ck=None):
                if ck != checkpoint:
                    raise Rejected("missing checkpoint")
                calls.append("adopt")

        class Standby:
            def __init__(self, url, *_args, **_kwargs):
                self.url = url
                self.version = None

            def succeed(self, _nxt, checkpoint=None):
                if checkpoint != expected_checkpoint:
                    raise Rejected("missing checkpoint")
                calls.append("succeed")
                return "signature", {}

            def info(self):
                return {"role": "standby" if self.url == "new_k" else "witness"}

            def enter(self, _cid, _version, _snapshots, ck=None):
                if ck != expected_checkpoint:
                    raise Rejected("missing checkpoint")
                calls.append("enter")

        expected_checkpoint = checkpoint
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=12, skew="none"), workdir=directory)
            run.directory = {"cid": ["old"]}
            run.committees = {"cid": ["old_k"]}
            with patch("tests.integration.chaos.run.RemoteWitness", Member), \
                 patch("tests.integration.chaos.run.RemoteStandby", Standby):
                self.assertEqual(run._finish_succession(net, "cid", incomplete), 1)
        self.assertEqual(calls, ["succeed", "freeze", "adopt", "enter"])


class HarnessPledgeDiagnostics(unittest.TestCase):
    def test_pending_payment_report_only_observes_state(self):
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=1), workdir=directory)
            run.payee_of["payment"] = "recipient"
            witness = Mock(pk="member", status=Mock(return_value={"gen": 1, "tid": None, "votes": []}))
            standby = Mock(pk="standby", status=Mock(return_value={"bindings": [[0, "swap"], [1, "payment"]]}))
            run.released.append(SimpleNamespace(sigil="coin", gen=1, tid="dropped"))
            net = SimpleNamespace(all_witnesses=lambda home: [witness], committee=lambda home: [standby],
                                  registry=SimpleNamespace(chain=lambda home: [{}, {}]))
            wallet = SimpleNamespace(name="alice", network=net, holdings={"r": {"sigil": "coin", "parcel": {"home": "home"}}},
                                     pending={"payment": {"settling": True, "header": {}, "body": {}}},
                                     pledged={"coin": (1, "payment", 100)}, kill_switches=set(),
                                     aborted={"coin": {"gen": 0, "tid": "swap", "earlier": []}},
                                     clock=lambda: 103, max_skew=3, authorise=Mock())
            with patch("tests.integration.chaos.run.mirror_acks") as mirror:
                result = run._diagnose(wallet, "coin", 1, "payment")
            wallet.authorise.assert_not_called()
            mirror.assert_not_called()
            witness.spend.assert_not_called()
            witness.status.assert_called_once_with("coin")
            self.assertEqual(result["status"], [["member", 1, "", []]])
            standby.status.assert_called_once_with("coin")
            standby.mirror_bind.assert_not_called()
            self.assertEqual(result["committee_bindings"], [["standby", [[0, "swap"], [1, "payment"]]]])
            self.assertEqual((result["aborted"], result["released"]), ([[0, "swap"]], [[1, "dropped"]]))
            self.assertEqual(result["registry_versions"], 2)
            self.assertEqual(result["recovery_seals"]["attempts"], [])
            self.assertTrue(result["settling"])
            self.assertEqual(result["now_minus_expiry"], 3)
            self.assertFalse(result["past_expiry_margin"])  # release needs strictly more than max_skew


class HarnessExitStatus(unittest.TestCase):
    def test_long_run_fails_on_new_liveness_findings(self):
        base = {"seed": 12, "duration": 0, "ops": {}, "faults": {}, "proxy": {},
                "kills": 0, "votes_observed": 0, "violations": [], "uncertain": [],
                "liveness": [], "anomalies": []}
        for kinds, expected in [(["known:swap-unfinishable"], 0),
                                (["known:swap-unfinishable", "pledge-unsettled"], 1)]:
            with self.subTest(kinds=kinds):
                result = dict(base, liveness=[{"kind": kind} for kind in kinds])
                with patch("tests.integration.chaos.run.rust_available", return_value=True), \
                     patch("tests.integration.chaos.run.ChaosRun") as run, redirect_stdout(io.StringIO()):
                    run.return_value.run.return_value = result
                    self.assertEqual(main(["--seeds", "12"]), expected)

    def test_failed_run_artifact_keeps_recent_recovery_note(self):
        for kind in (None, "known:swap-unfinishable", "rotation-unfinished"):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as directory:
                run = ChaosRun(Config(seed=47, skew="none"), workdir=os.path.join(directory, "run"), keep=True)
                for i in range(47):
                    run.log(f"rotation attempt {i}: quorum unavailable " + "x" * 400)
                if kind:
                    run.liveness.append({"kind": kind})
                run.finish()

                out = os.path.join(directory, "chaos-stats.json")
                with patch("tests.integration.chaos.run.rust_available", return_value=True), \
                     patch("tests.integration.chaos.run.ChaosRun") as fake_run, redirect_stdout(io.StringIO()):
                    fake_run.return_value.run.return_value = run.result
                    main(["--seeds", "47", "--out", out])

                with open(out) as f:
                    artifact = json.load(f)
                self.assertEqual(artifact["summary"]["runs"], 1)
                saved = artifact["runs"][0]
                if kind == "rotation-unfinished":
                    notes = saved["diagnostic_notes"]
                    self.assertIn("rotation attempt 46: quorum unavailable", notes[-1])
                    self.assertLessEqual(len(json.dumps(notes)), 16000)
                    self.assertGreater(saved["diagnostic_notes_omitted"], 0)
                else:
                    self.assertNotIn("diagnostic_notes", saved)


class HarnessLifecycle(unittest.TestCase):
    def test_new_standby_is_pending_until_its_proxy_and_process_are_ready(self):
        with tempfile.TemporaryDirectory() as directory:
            c = ChaosCluster(directory, invariants.Observer(), 11, skew_so=None, client_timeout=1)
            try:
                (i,) = c.add_standbys("cid", ["python"])
                self.assertTrue(c.witnesses[i]["pending"])
                self.assertNotIn(i, c.proxies)
            finally:
                c.teardown()

    def test_chaos_waits_while_new_standby_is_being_registered(self):
        run = ChaosRun(Config(seed=11, skew="none"))
        appended = threading.Event()
        release = threading.Event()
        selecting = threading.Event()
        finished = threading.Event()
        errors = []

        class NotifyingLock:
            def __init__(self):
                self.lock = threading.RLock()

            def __enter__(self):
                if threading.current_thread().name == "fault-injector":
                    selecting.set()
                return self.lock.__enter__()

            def __exit__(self, *args):
                return self.lock.__exit__(*args)

        class FixedRandom:
            def uniform(self, *_):
                return 0

            def random(self):
                return 0.3  # net fault path would look up the missing proxy

            def choice(self, seq):
                return seq[0]

        def append_unready(cluster, cid, kinds):
            i = len(cluster.witnesses)
            cluster.witnesses.append(cluster._standby("standby-0", cid, "unused", kinds[0], []))
            appended.set()
            if not release.wait(2):
                raise TimeoutError("standby registration did not resume")
            return [i]

        def add():
            try:
                run.c.add_standbys("cid", ["python"])
            except Exception as e:  # noqa: BLE001
                errors.append(e)

        def inject():
            try:
                run._run_chaos()
            finally:
                finished.set()

        run.c.lock = NotifyingLock()
        adder = threading.Thread(target=add)
        injector = threading.Thread(target=inject, name="fault-injector")
        with patch.object(Cluster, "add_standbys", append_unready), \
             patch("tests.integration.chaos.run.random.Random", return_value=FixedRandom()):
            try:
                adder.start()
                self.assertTrue(appended.wait(1))
                injector.start()
                self.assertTrue(selecting.wait(1))
                self.assertFalse(finished.wait(0.05), "chaos selected an uninitialized standby")
            finally:
                release.set()
                adder.join(2)
                run.stop.set()
                injector.join(2)
                run.finish()
        self.assertFalse(errors)
        self.assertFalse(run.result["anomalies"])

    def test_chaos_thread_failure_is_reported_as_anomaly(self):
        run = ChaosRun(Config(seed=11, skew="none"))
        run.setup = lambda: None
        run.plan = lambda: [[]]
        run.heal = lambda: None
        run.settle = lambda: None
        run.check = lambda: None

        def fail():
            raise KeyError(23)

        run.chaos_loop = fail
        result = run.run()
        self.assertEqual(len(result["anomalies"]), 1)
        self.assertEqual(result["anomalies"][0]["ops"], ["chaos"])
        self.assertIn("KeyError", result["anomalies"][0]["key"])
        with patch("tests.integration.chaos.run.rust_available", return_value=True), \
             patch("tests.integration.chaos.run.ChaosRun") as fake_run, redirect_stdout(io.StringIO()):
            fake_run.return_value.run.return_value = result
            self.assertEqual(main(["--seeds", "11"]), 1)


@unittest.skipUnless(rust_available(), "Rust witness binary missing: cargo build --release --locked in rust/")
class ChaosCase(unittest.TestCase):
    """A ``ChaosRun`` set up without its chaos thread, driven step by step by the test."""

    def scenario(self, seed: int = 1000, **over) -> ChaosRun:
        base = dict(sizes=[4, 4], committee=False, rotation=False, succession=False, kills=False, hooks=False,
                    net_faults=False, partitions=False, skew="none", disk=False, byz=0, byz_other=0,
                    mallory=False, delayed_expiry=0, workers=1, ops=0)
        base.update(over)
        cfg = Config(seed=seed, **base)
        run = ChaosRun(cfg, log=_log)
        # A run that records a safety finding keeps its directory (that is the point); the tests that
        # provoke findings on purpose remove it themselves.
        self.addCleanup(shutil.rmtree, run.tmp, True)
        self.addCleanup(run.finish)
        run.setup()
        return run

    def check(self, run: ChaosRun, *, clock_assumption: bool = True) -> list:
        """Heal, then every global invariant; ``clock_assumption=False`` also holds witnesses
        whose clock left the skew bound to S6."""
        run.heal()
        if not clock_assumption:
            run.faulty_clock.clear()
        run.check()
        return run.violations

    def pay(self, run: ChaosRun, a: str, b: str, amount: int = 5) -> str:
        payer, payee = run.wallets[a], run.wallets[b]
        asset = next(x for x in run.assets if payer.balance(x) >= amount)
        refs, outputs = payer.payment_outputs(asset, amount, payee.address())
        tid = run._transact(payer, refs, outputs, payee)
        self.assertTrue(run._deliver(payer, payee, tid, [model.ref(tid, 0)]))
        return tid


    def pay_eventually(self, run: ChaosRun, a: str, b: str, amount: int, within: float = 40) -> str:
        """Pay once pledges left by faults have settled (expiry + skew), within ``within`` s."""
        deadline, err = time.monotonic() + within, None
        while time.monotonic() < deadline:
            with run._locked(a, b):
                run.wallets[a].release_expired_pledges()
                try:
                    return self.pay(run, a, b, amount)
                except (ValueError, SealFailed) as e:
                    err = e
            time.sleep(1)
        self.fail(f"{a} could not pay {b} within {within}s: {err!r}")

class SeededChaos(ChaosCase):
    """Randomized runs: every fault type, Rust and Python mixed, safety always, liveness after healing."""

    def test_seeded_runs(self):
        seeds = _seeds(os.environ.get("SIGIL_CHAOS_SEEDS", "101,102,103"))
        ops = int(os.environ.get("SIGIL_CHAOS_OPS", "18"))
        strict = os.environ.get("SIGIL_CHAOS_STRICT_LIVENESS", "1") == "1"
        for seed in seeds:
            with self.subTest(seed=seed):
                cfg = Config.random(seed, ops=ops)  # Byzantine witnesses answer garbage too
                res = ChaosRun(cfg, log=_log).run()
                self.assertEqual(res["violations"], [], f"seed {seed}: safety violated: {res['violations']}")
                self.assertEqual([a["key"] for a in res["anomalies"]], [], f"seed {seed}: {res['anomalies']}")
                if strict:
                    # "known:" entries are open findings with their own expectedFailure tests
                    unknown = [x for x in res["liveness"] if not x["kind"].startswith("known:")]
                    self.assertEqual(unknown, [], f"seed {seed}: no liveness after healing")


class Scenarios(ChaosCase):
    def test_failed_freeze_completes_after_heal(self):
        """A minority that FREEZEs before the quorum is cut off must be handed over
        with the same proposal after the fault clears, before wallet settlement."""
        run = self.scenario(seed=1, kinds="python")
        cid = run.cids[0]  # random.Random(1).choice(run.cids)
        old_urls = list(run.directory[cid])
        old_idx = run.c.indices(cid)
        for i in old_idx[2:]:
            run.c.proxies[i].faults.partition = "refuse"
        self.assertEqual(run.op_rotate(random.Random(1)), "deferred")
        self.assertEqual(run.directory[cid], old_urls)
        self.assertEqual(len(run.deferred_rotations), 1)
        self.assertTrue(all(RemoteWitness(run.c.real_url(i))._info()["frozen"] for i in old_idx[:2]))
        for i in old_idx[2:]:
            run.c.proxies[i].faults.partition = None
        run.heal()
        self.assertNotEqual(run.directory[cid], old_urls)
        self.assertEqual(len(run.wallets["alice"].network.registry.chain(cid)), 2)
        self.assertEqual(run.faults["rotation-recovered"], 1)
        self.assertFalse(run.liveness)
        self.pay_eventually(run, "alice", "bob", 1)
        run.check()
        self.assertFalse(run.violations)

    def test_request_delivered_after_expiry_is_refused(self):
        """SPEC §4 rule 3 / §5.1 step 4 over real processes: the payment is held in flight,
        the wallet releases its pledge after expiry + skew and pays someone else, and the held
        requests, delivered right after the release, bind nothing (Rust and Python)."""
        run = self.scenario(kinds="mixed")
        self.assertEqual(run.delayed_expiry("alice", "bob", "carol", random.Random(1)), "ok")
        self.assertGreater(run.faults["delivered-after-expiry"], 0)
        self.assertEqual(self.check(run), [])
        self.assertTrue(run.released)

    def test_clock_shim_skews_both_implementations(self):
        """Harness self-check: the LD_PRELOAD clock shim moves the wall clock of a running Rust
        and a running Python witness (their vote ``time``), so the skew faults are real."""
        run = self.scenario(kinds="mixed", skew="within")
        if run.skew_so is None:
            self.skipTest("no C compiler for the clock shim")
        c, home = run.c, run.cids[0]
        picks = {k: next(j for j in c.indices(home) if c.witnesses[j]["kind"] == k) for k in ("rust", "python")}
        for i in picks.values():
            c.set_skew(i, -5000)   # behind: fresh authorisations still look unexpired
        time.sleep(0.2)
        self.pay(run, "alice", "bob", 1)
        now = time.time()
        for kind, i in picks.items():
            times = [v["time"] for k, v in run.obs.votes.items() if k[0] == c.witnesses[i]["pk"]]
            self.assertTrue(times and min(times) < now - 4000, f"{kind} witness clock not skewed: {times}")
            c.set_skew(i, 0)
        run.faulty_clock.clear()

    def test_disk_full_witness_refuses_rather_than_votes_unpersisted(self):
        """A full disk on a witness (Python: the store cannot grow; Rust: likewise, which the Rust
        store answers by aborting): payments still seal from the others, the witness emits no
        vote it did not persist (checked after a SIGKILL and restart by S5), and it serves again
        once the disk has room."""
        run = self.scenario(kinds="mixed", disk=True)
        c = run.c
        home = run.cids[0]
        for kind in ("python", "rust"):
            with self.subTest(kind=kind):
                i = next(j for j in c.indices(home) if c.witnesses[j]["kind"] == kind)
                name = c.proxies[i].name
                before = set(run.obs.emitted[name])
                how = c.fill_disk(i)
                if how is None:
                    self.skipTest("neither a tmpfs nor RLIMIT_FSIZE is available")
                for _ in range(3):
                    self.pay(run, "alice", "bob", 3)
                full = run.obs.emitted[name] - before
                # anything it did emit while full must be durable: SIGKILL, free, restart, S5
                c.kill(i)
                c.free_disk(i)
                self.assertTrue(c.restart(i))
                st = RemoteWitness(c.real_url(i)).status
                for k in full:
                    votes = st(k[3])["votes"]
                    self.assertIn(k, {invariants._vote_key(v) for v in votes}, f"{how}: vote not persisted")
                before = set(run.obs.emitted[name])
                self.pay(run, "alice", "bob", 3)
                self.assertTrue(run.obs.emitted[name] - before, f"{kind} witness serves again after the disk is freed")
        self.assertEqual(self.check(run), [])

    def test_partition_longer_than_dead_man_succeeds_safely(self):
        """The home's members are cut off from their successor committee (heartbeat probes
        refused) for longer than ``dead_man`` while wallets keep paying through them; the
        committee signs a succession, the new members adopt, the old version (still running)
        can no longer seal, and nothing is consumed twice."""
        run = self.scenario(kinds="mixed", committee=True, dead_man=3)
        stop = threading.Event()
        paid = []

        def payer():
            while not stop.is_set():
                try:
                    with run._locked("alice", "bob"):
                        paid.append(self.pay(run, "alice", "bob", 1))
                except (SealFailed, ValueError, Rejected):
                    pass
                time.sleep(0.2)

        old = list(run.directory[run.cids[0]])
        old_k = list(run.committees[run.cids[0]])
        t = threading.Thread(target=payer)
        t.start()
        try:
            outcome = run.op_succession(random.Random(7))
        finally:
            stop.set()
            t.join()
        self.assertEqual(outcome, "ok")
        self.assertGreater(len(paid), 0)
        self.assertTrue(all(RemoteStandby(u).info()["fenced"] for u in old_k))
        self.pay_eventually(run, "alice", "bob", 1)   # the successor serves (once in-flight pledges settled)
        # the old version is alive but can no longer seal anything new
        stale = run.mallory.network
        stale.urls[run.cids[0]], stale.committees[run.cids[0]] = old, old_k
        stale._clients.clear()
        stale._standbys.clear()
        coin = next(h for h in run.mallory.holdings.values() if h["parcel"]["asset"] == run.mal_asset)
        a = run.mallory.address()
        header, body, tid = run.mallory.prepare([coin["ref"]], [model.parcel(a["home"], run.mal_asset,
                                                coin["parcel"]["amount"], a["lock"], a["salt"])])
        unlocks = run.mallory.authorise(header, body)
        p = coin["parcel"]
        req = {"sigil": coin["sigil"], "header": header, "home": p["home"], "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[coin["sigil"]]}
        with self.assertRaises(SealFailed):
            request_seal(stale, req)
        self.assertEqual(self.check(run), [])

    def test_byzantine_within_f_equivocating_owner(self):
        """One Byzantine witness of four (equivocates, lies on STATUS, withholds gossip) colludes
        with an owner who signs two transitions of one coin and splits the honest witnesses
        between them: at most one is ever sealed."""
        run = self.scenario(kinds="mixed", byz=1, byz_modes="equivocate,lie,withhold,always", mallory=True,
                            mallory_targeted=1.0)
        outcomes = [run.op_mallory(random.Random(k)) for k in range(4)]
        self.assertNotIn("sealed-2", outcomes)
        self.assertEqual(self.check(run), [])


class StatusEvidence(ChaosCase):
    """A Byzantine member that fabricates STATUS reports (SPEC §4 rule 3b), against real Rust and Python daemons."""

    def _pay_all(self, run, rounds=4):
        errors = []
        for _ in range(rounds):
            try:
                with run._locked("alice", "bob"):
                    self.pay(run, "alice", "bob", 1)
            except Exception as e:  # noqa: BLE001
                errors.append(repr(e))
        return errors

    def test_fabricated_bindings_do_not_freeze_a_coin_on_real_daemons(self):
        """One Byzantine member of four answers every STATUS with a binding and a vote for a
        transition nobody signed, with no evidence or with evidence that does not verify. Honest
        wallets that require evidence (and, for the invalid kind, any wallet) keep paying: before
        STATUS evidence each of these froze the coin ("already bound to another transition")."""
        for modes in ("fabricate,always", "fabricate_bad,always", "fabricate,fabricate_bad,always"):
            with self.subTest(modes=modes):
                run = self.scenario(kinds="mixed", byz=1, byz_modes=modes)
                self.assertEqual(self._pay_all(run), [])
                self.assertEqual(self.check(run), [])

    def test_a_genuinely_lost_pledge_still_blocks_on_real_daemons(self):
        """The honest daemons (Rust and Python) are bound by an authorisation the wallet then forgets:
        their STATUS carries the owner-signed evidence, so the wallet keeps refusing to sign over it,
        beside a member that fabricates."""
        run = self.scenario(kinds="mixed", byz=1, byz_modes="fabricate,always")
        alice, bob = run.wallets["alice"], run.wallets["bob"]
        asset = next(x for x in run.assets if alice.balance(x) >= 2)
        refs, outs = alice.payment_outputs(asset, 1, bob.address())
        header, body, _tid = alice.prepare(refs, outs)
        unlocks = alice.authorise(header, body)
        alice.seal(header, body, unlocks)                   # sealed on the honest members...
        alice.pledged.clear()                               # ...and the wallet loses every trace of it
        alice.pending.clear()
        header2, body2, _ = alice.prepare(refs, alice.payment_outputs_many(asset, [(bob.address(), 2)], refs=refs)[1],
                                          memo="again")
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            alice.authorise(header2, body2)

    def test_evidence_less_fabrication_freezes_a_wallet_that_does_not_require_evidence(self):
        """The documented residual: without ``evidence_required`` a report with no evidence still blocks."""
        run = self.scenario(kinds="mixed", byz=1, byz_modes="fabricate,always", evidence_required=False)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            with run._locked("alice", "bob"):
                self.pay(run, "alice", "bob", 1)

    def test_a_charter_that_declares_evidence_does_what_the_holder_knob_did(self):
        """``--evidence``: the genesis charters carry ``evidence: true`` and no wallet has the local
        ``evidence_required`` knob. An evidence-less fabricating member (one the test above shows freezing a wallet
        without the knob) is then set aside by the charter alone: every payment goes through, and the variant's own
        check finds the flag on every home and no knob on any wallet."""
        for modes in ("fabricate,always", "fabricate_bad,always", "fabricate,fabricate_bad,always"):
            with self.subTest(modes=modes):
                run = self.scenario(kinds="mixed", byz=1, byz_modes=modes, evidence_charter=True, evidence_required=False)
                for w in run.wallets.values():
                    self.assertEqual(w.evidence_required, set())
                self.assertEqual(self._pay_all(run), [])
                self.assertEqual(self.check(run), [])

    def test_the_evidence_variant_is_not_vacuous(self):
        """Without the flag in the charter the same run freezes (so the pass above is the charter's doing), and a run
        that lost the flag, or whose wallets got the knob back, is reported rather than called clean."""
        run = self.scenario(kinds="mixed", byz=1, byz_modes="fabricate,always", evidence_charter=False, evidence_required=False)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            with run._locked("alice", "bob"):
                self.pay(run, "alice", "bob", 1)
        run = self.scenario(kinds="mixed", byz=0, evidence_charter=True, evidence_required=False)
        run.heal()
        run.wallets["alice"].evidence_required.add(run.cids[0])
        reg = Registry()
        with open(run.c.registry) as f:
            for cid, chain in json.load(f).items():
                reg.add_chain(cid, chain)
        self.assertEqual([v["kind"] for v in run.check_evidence_charter(reg)], ["EVIDENCE-wallet-knob-set"])
        run.cfg.evidence_charter = True
        flagless = Registry()
        for cid in reg.ids():
            chain = [dict(c, body={k: v for k, v in c["body"].items() if k != "evidence"}) for c in reg.chain(cid)]
            flagless._chains[cid] = chain
        kinds = [v["kind"] for v in run.check_evidence_charter(flagless)]
        self.assertIn("EVIDENCE-charter-flag-missing", kinds)

    def test_invalid_evidence_never_freezes_a_coin_whatever_the_policy(self):
        run = self.scenario(kinds="mixed", byz=1, byz_modes="fabricate_bad,always", evidence_required=False)
        self.assertEqual(self._pay_all(run), [])
        self.assertEqual(self.check(run), [])


class NonVacuity(ChaosCase):
    """Broken witnesses and broken assumptions must be reported: the checks have teeth."""

    def test_mutant_voting_without_persisting_is_caught(self):
        """A Python witness whose records never reach its store (``mutant.py nopersist``):
        after a SIGKILL and restart it has forgotten its votes (S5) and, asked again, signs a
        second transaction for the same (sigil, gen) (S2), so a second seal forms (S1b)."""
        run = self.scenario(kinds="python", mutant="nopersist", mallory=True, mallory_targeted=0.0)
        self.pay(run, "alice", "bob")
        self._equivocate_across_restart(run)
        found = kinds_of(self.check(run))
        self.assertIn("S5-vote-forgotten", found)
        self.assertIn("S2-honest-equivocation", found)

    def test_control_honest_witnesses_survive_the_same_crash(self):
        """The same schedule against honest Rust and Python witnesses: nothing to report."""
        run = self.scenario(kinds="mixed", mallory=True, mallory_targeted=0.0)
        self.pay(run, "alice", "bob")
        self._equivocate_across_restart(run)
        self.assertEqual(self.check(run), [])

    def _equivocate_across_restart(self, run):
        """mallory gets T1 sealed, every home witness is SIGKILLed and restarted, then T2."""
        m, c = run.mallory, run.c
        coin = next(h for h in m.holdings.values() if h["parcel"]["asset"] == run.mal_asset)
        reqs = []
        for k in range(2):
            a = m.address()
            header, body, tid = m.prepare([coin["ref"]], [model.parcel(a["home"], run.mal_asset,
                                          coin["parcel"]["amount"], a["lock"], a["salt"])], memo=f"t{k}")
            from sigil import locks
            exp = int(time.time()) + 60
            u = locks.empty_unlock(exp)
            for pk in locks.keys_in(coin["parcel"]["lock"]) & set(m.keys):
                u["sigs"][pk] = locks.sign_unlock(m.keys[pk], coin["sigil"], tid, exp)
            p = coin["parcel"]
            reqs.append({"sigil": coin["sigil"], "header": header, "home": p["home"], "lock": p["lock"],
                         "salt": p["salt"], "unlock": u})
        request_seal(m.network, reqs[0])
        for i in c.indices(run.cids[0]):
            c.kill(i)
        for i in c.indices(run.cids[0]):
            self.assertTrue(c.restart(i))
        m.network._clients.clear()
        try:
            request_seal(m.network, reqs[1])
        except SealFailed:
            pass

    def test_mutant_skipping_the_expiry_check_is_caught(self):
        """Witnesses that newly bind on an expired authorisation (``mutant.py noexpiry``): the
        held payment, delivered after the wallet released its pledge, gets votes despite
        the expired authorisation (S6b). The near-immediate vote's ordering against
        the release is ambiguous within the permitted clock skew (S6)."""
        run = self.scenario(kinds="python", mutant="noexpiry")
        try:
            run.delayed_expiry("alice", "bob", "carol", random.Random(1))
        except (ValueError, SealFailed):
            pass  # the late binding makes the wallet refuse the second payment (or it fails)
        self.assertIn("S6b-bound-after-expiry", kinds_of(self.check(run)))

    def junk_seal_after_expiry(self, run):
        """Alice authorises a payment nobody sees; after the expiry the request reaches every member of her home with a
        ``seal`` that is no seal (no votes)."""
        payer, payee = run.wallets["alice"], run.wallets["bob"]
        asset = next(x for x in run.assets if payer.balance(x) >= 5)
        refs, outputs = payer.payment_outputs(asset, 5, payee.address())
        header, body, tid = payer.prepare(refs, outputs)
        unlocks = payer.authorise(header, body)
        time.sleep(run.cfg.pledge_ttl + 2)
        sigil, gen = header["inputs"][0]
        p = payer.dossier.output(body["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": p["home"], "lock": p["lock"], "salt": p["salt"],
               "unlock": unlocks[sigil]}
        junk = {"constellation": p["home"], "version": 0, "sigil": sigil, "gen": gen, "tid": tid, "votes": []}
        bound = 0
        for w in payer.network.witnesses(p["home"]):
            try:
                w.spend(dict(req, seal=junk))
                bound += 1
            except Exception:  # noqa: BLE001 - a refusal is the right answer
                pass
        return bound

    def test_mutant_late_bind_on_a_seal_that_is_none_is_caught(self):
        """A witness that takes any ``seal`` key as the evidence of a late bind (``mutant.py lateanyseal``) binds an
        expired authorisation on nothing: S6b, now that the late bind exists, only excuses a vote whose request
        carried a seal the harness itself verifies. The honest witness refuses every one of these requests."""
        run = self.scenario(kinds="python", mutant="lateanyseal")
        self.assertGreater(self.junk_seal_after_expiry(run), 0)
        self.assertIn("S6b-bound-after-expiry", kinds_of(self.check(run)))

    def test_honest_witnesses_refuse_a_seal_that_is_none_after_the_expiry(self):
        run = self.scenario(kinds="python")
        self.assertEqual(self.junk_seal_after_expiry(run), 0)
        self.assertNotIn("S6b-bound-after-expiry", kinds_of(self.check(run)))

    @unittest.skipUnless(os.environ.get("SIGIL_CHAOS_RUST_MUTANTS") == "1",
                         "builds mutated Rust witnesses (minutes): set SIGIL_CHAOS_RUST_MUTANTS=1")
    def test_rust_mutants_are_caught(self):
        """The same two mutations in the Rust witness (``rust_mutants.py``): a build whose
        records never reach redb, and one that binds on expired authorisations."""
        from . import rust_mutants
        from .cluster import RUST_MUTANT_BINS
        work = os.environ.get("SIGIL_CHAOS_MUTANT_DIR") or os.path.join(
            os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))),
            "rust", "target", "chaos-mutants")
        os.makedirs(work, exist_ok=True)
        for name in ("nopersist", "noexpiry"):
            RUST_MUTANT_BINS[name] = rust_mutants.build(name, work)
        with self.subTest("nopersist"):
            run = self.scenario(mutant="rust:nopersist", mallory=True, mallory_targeted=0.0)
            self.pay(run, "alice", "bob")
            self._equivocate_across_restart(run)
            found = kinds_of(self.check(run))
            self.assertIn("S5-vote-forgotten", found)
            self.assertIn("S2-honest-equivocation", found)
        with self.subTest("noexpiry"):
            run = self.scenario(mutant="rust:noexpiry")
            try:
                run.delayed_expiry("alice", "bob", "carol", random.Random(1))
            except (ValueError, SealFailed):
                pass
            self.assertIn("S6b-bound-after-expiry", kinds_of(self.check(run)))

    def test_byzantine_beyond_f_is_caught(self):
        """Two Byzantine witnesses of four (f = 1) with an equivocating owner: both
        transitions of one coin are sealed, and the harness reports the double consumption."""
        run = self.scenario(kinds="mixed", byz=2, byz_modes="equivocate,always", mallory=True,
                            mallory_targeted=1.0)
        outcomes = [run.op_mallory(random.Random(k)) for k in range(2)]
        self.assertIn("sealed-2", outcomes)
        found = kinds_of(self.check(run))
        self.assertIn("S1-double-consumption", found)
        self.assertIn("S1b-two-seals-one-generation", found)

    def test_clock_skew_beyond_bound_is_diagnostic(self):
        """Every witness of the home lags the wallet by more than ``max_skew``: the held
        payment binds after the wallet released its pledge. Within the assumption the harness
        treats these witnesses as faulty (S6 skips them). If held to S6, their signed
        timestamps cannot prove the ordering because the clock assumption was broken,
        so the harness reports the late observation separately."""
        run = self.scenario(kinds="mixed", skew="beyond_q")
        if run.skew_so is None:
            self.skipTest("no C compiler for the clock shim")
        # A wallet from before release certificates (SPEC §5.8): a current one is refused by the lagging
        # witnesses and keeps the pledge (the next test), so the late binding would never be observed.
        run.wallets["alice"]._certify = lambda *a: True
        try:
            run.delayed_expiry("alice", "bob", "carol", random.Random(1))
        except (ValueError, SealFailed):
            pass  # the late binding makes the wallet refuse the second payment (or it fails)
        self.check(run, clock_assumption=False)
        self.assertIn("S6-prior-vote-observed-outside-sweep", kinds_of(run.uncertain))

    def test_clock_skew_beyond_bound_holds_back_a_release_certificate(self):
        """The same skew against a current wallet: a member whose clock has not passed the expiry signs no
        release statement (SPEC §5.8), so the pledge stays and the late binding spends nothing twice."""
        run = self.scenario(kinds="mixed", skew="beyond_q")
        if run.skew_so is None:
            self.skipTest("no C compiler for the clock shim")
        alice, held = run.wallets["alice"], {}
        release = alice.release_expired_pledges

        def watched():
            held.update(alice.pledged)   # what was pledged when a release was tried
            return release()

        alice.release_expired_pledges = watched
        run.delayed_expiry("alice", "bob", "carol", random.Random(1))
        self.assertTrue(held, "the payment was not held past its expiry")
        for sigil, pledge in held.items():   # not released: still pledged, or its own transition completed
            self.assertTrue(alice.pledged.get(sigil) == pledge or pledge[1] in alice.dossier.transitions,
                            "the pledge was released")
        self.assertEqual(self.check(run, clock_assumption=False), [])


class Findings(ChaosCase):
    """Product bugs the chaos harness found, all fixed since. Each asserts the property that now holds."""

    def test_byzantine_malformed_status_crashes_honest_wallets(self):
        """FINDING (Medium, liveness / robustness; found by seeds 2 and 3 of
        ``python -m tests.integration.chaos.run --seeds 2-4``, reproduced here deterministically).

        Scenario: constellation of 4 (f = 1) with one Byzantine witness that answers STATUS
        with a well-formed HTTP 200 whose ``ok`` value is malformed (a list, a string, a
        status whose ``votes`` holds non-objects or votes without ``gen``). An honest wallet
        then pays, receives and recovers through ``Wallet._bound_elsewhere``,
        ``Wallet.receive``, ``Wallet.unpledge_if_unbound`` and ``find_death_proof``, which
        index the reply without validating it (``st["gen"]``, ``v["gen"]``,
        ``(...).get("tid")``) and raise ``TypeError`` / ``KeyError`` / ``AttributeError`` --
        exception types none of the callers catch (they only catch ``Rejected``).

        Impact: one Byzantine witness, within the fault bound, stops every honest holder of
        its constellation from paying (``authorise`` raises before anything is sent), from
        accepting payments (``receive`` raises) and from settling expired pledges
        (``release_expired_pledges`` raises, so pledges are never released and coins stay
        locked). Safety holds; liveness within f does not, contrary to docs/WIRE.md "Nothing
        a witness sends is trusted".

        Suggested fix: validate replies at the client boundary: ``RemoteWitness.status``
        (and ``spend``'s vote, ``info``) should check the shape (``gen`` an int, ``tid`` a
        str or null, ``votes`` a list of objects) and raise ``Unreachable``/``Rejected`` on
        anything else, and the wallet helpers should skip votes that are not objects with
        the expected keys (``verify_vote`` first, then index).
        """
        run = self.scenario(kinds="mixed", byz=1, byz_modes="badstatus,always")
        errors = []
        for k in range(4):
            try:
                with run._locked("alice", "bob"):
                    self.pay(run, "alice", "bob", 1)
            except (SealFailed, ValueError, Rejected):
                pass
            except Exception as e:  # noqa: BLE001
                errors.append(repr(e))
        self.assertEqual(errors, [], "a malformed STATUS from one Byzantine witness crashed an honest wallet")

    def test_released_pledge_resurrected_by_succession(self):
        """FINDING (Medium, liveness / owner intent; SPEC §4 rule 3 vs §5.5; found while
        analysing delayed-request + succession interleavings of the seeded runs, reproduced
        here deterministically).

        Scenario: home with a successor committee. alice pays bob (T1): the committee mirrors
        T1 and acknowledges, but every SPEND to the home's witnesses is lost in flight (held
        by the network). T1 expires; ``release_expired_pledges`` asks every *witness* for
        STATUS, none holds a binding, so the pledge is released (rule 3), exactly as
        specified. Then the home is cut off from its committee for longer than ``dead_man``
        and the committee succeeds it: the new members ADOPT the committee's mirror logs,
        in which T1's bind entry is the only (hence "lone alive", SPEC §5.4) binding of the
        coin, so every new member is now *bound to T1*.

        Impact: alice's coin is stranded: ``authorise`` of any other spend refuses
        ("already bound to another transition"), no death proof for T1 can exist (nothing
        else is bound at that generation), and the wallet forgot T1 when it released the
        pledge, so it never completes it. Anyone holding the lost T1 request (the network
        adversary that delayed it) can also complete T1 later: the committee re-acks a
        binding it holds and the new members vote a binding they hold whatever the expiry,
        so a payment its owner considered cancelled goes through. Safety holds (a second
        spend of the coin at that generation is impossible), but rule 3's promise "no
        delayed request can still bind it" does not survive a succession.

        Suggested fix: make rule 3 consult the committee too (a pledge is released only if
        every standby member of the current committee also answered and holds no bind
        entry for it, or holds a release for it), or have ``unpledge_if_unbound`` file a
        ``note_release``-like "expired, never voted" entry that ADOPT treats as dead; and
        state in SPEC §5.4/§5.5 how an expired, never-voted mirrored binding is handled.
        """
        run = self.scenario(kinds="mixed", committee=True, dead_man=3)
        alice, bob = run.wallets["alice"], run.wallets["bob"]
        cid = run.cids[0]
        asset = next(a for a in run.assets if alice.balance(a) > 0)
        refs, outputs = alice.payment_outputs(asset, 5, bob.address())
        sigil = alice.holdings[model.parcel_id(refs[0])]["sigil"]
        witnesses = [run.c.proxies[i] for i in run.c.indices(cid)]
        for p in witnesses:
            p.hold_filter = lambda method, body: method == "spend"
        with self.assertRaises(SealFailed):
            run._transact(alice, refs, outputs, bob)
        for p in witnesses:
            p.hold_filter = None
        t1 = next(iter(alice.pending))
        time.sleep(run.cfg.pledge_ttl + run.cfg.max_skew + 1.5)
        alice.release_expired_pledges()
        # Fixed: rule 3 also asks the committee, which mirrored T1, so the pledge is not
        # released; alice completes T1 instead (re-authorising the same tid, rule 1).
        self.assertFalse(any((r.sigil, r.gen, r.tid) == (sigil, 0, t1) for r in run.released),
                         "rule 3 released a pledge the committee holds in its mirror log")
        self.assertIn(t1, alice.dossier.transitions, "alice completed the payment she authorised")
        self.assertEqual(run.op_succession(random.Random(3)), "ok")
        # The successor's members may be bound to T1 now: alice's wallet agrees, the coin is spent.
        bound = [RemoteWitness(u).status(sigil)["tid"] for u in run.directory[cid]]
        self.assertTrue(set(bound) <= {t1, None}, bound)
        self.assertNotIn(sigil, {h["sigil"] for h in alice.holdings.values()})

    def test_released_pledge_completed_by_replay_after_succession(self):
        """FINDING (same root cause as ``test_released_pledge_resurrected_by_succession``):
        the network adversary that held alice's lost T1 requests replays them after the
        succession. The new committee re-acknowledges the binding it inherited and the new
        members vote the binding they hold (no expiry check applies to an existing binding),
        so T1 is sealed -- a payment alice released under rule 3 -- while alice's wallet still
        counts the coin as hers (S4: a holding consumed by a complete transition). With
        alice's later payments of that coin refused forever, the coin is in effect paid to bob
        behind its owner's back. Same suggested fix."""
        import json as _json
        from sigil.wallet import mirror_acks
        run = self.scenario(kinds="mixed", committee=True, dead_man=3)
        alice, bob = run.wallets["alice"], run.wallets["bob"]
        cid = run.cids[0]
        asset = next(a for a in run.assets if alice.balance(a) > 0)
        refs, outputs = alice.payment_outputs(asset, 5, bob.address())
        old = [run.c.proxies[i] for i in run.c.indices(cid)]
        for p in old:
            p.hold_filter = lambda method, body: method == "spend"
        with self.assertRaises(SealFailed):
            run._transact(alice, refs, outputs, bob)
        for p in old:
            p.hold_filter = None
        held = [_json.loads(h[3])["request"] for p in old for h in p.held if h[4]]
        for p in old:
            p.drop_held()
        time.sleep(run.cfg.pledge_ttl + run.cfg.max_skew + 1.5)
        alice.release_expired_pledges()
        self.assertEqual(run.op_succession(random.Random(3)), "ok")
        req = {k: v for k, v in held[0].items() if k != "mirror"}
        acks = mirror_acks(run.mallory.network, req)            # any client can ask the new committee
        if acks:
            req["mirror"] = acks
        for u in run.directory[cid]:
            try:
                RemoteWitness(u).spend(req)
            except Rejected:
                pass
        found = kinds_of(self.check(run))
        self.assertNotIn("S4-holding-already-consumed", found)
    def test_swap_interrupted_after_kill_switches_never_settles(self):
        """FINDING (Medium-High, liveness: honest funds locked for good by a transient fault;
        found by the long run, e.g. ``--seeds 13,33,47,68,69`` with ``--ops 30``: their stuck
        pledges all belong to swaps; reproduced here deterministically).

        Scenario: alice (home X) and bob (home Y) run ``sigil.swap.atomic_swap``'s steps. The
        main inputs are sealed; both release their kill switches (``authorise(...,
        release_kill=True)``, which pledges them); while the kill switches are being sealed
        every SPEND *reply* is lost (the witnesses bind and vote, the client sees a dead
        connection). The swap raises ``SealFailed``. The network heals; both wallets call
        ``release_expired_pledges`` repeatedly.

        What happens: every input of the swap is bound -- and at the witnesses actually
        sealed -- to the swap, so no pledge can be released (rule 3) and no death proof
        exists. ``Wallet._settle`` re-authorises with ``authorise(header, body, extra)``:
        without ``release_kill`` it withholds the kill switch's unlock, and it never has the
        counter-party's unlocks (``atomic_swap`` does not pass them as ``extra``), so every
        re-seal is refused ("lock not satisfied"); ``abort`` finds no death proof and
        ``_pull_kill_switch`` skips kill switches already pledged. Neither party ever
        finalises: the swap is complete at the witnesses (the inputs are consumed), yet both
        wallets keep the inputs pledged and never receive the outputs.

        Impact: both parties' coins (and their kill switches) are locked permanently by a
        transient network fault, with no adversary; the other party's outputs are lost to it.
        The same root cause strands the transaction ``abort`` builds to spend a kill switch
        elsewhere (``Wallet._pull_kill_switch``, ``release_kill=True``) when only some witnesses
        bound it before a fault: ``_settle`` re-authorises it without the kill switch's unlock,
        forever (long-run seeds 209 and 225).

        Suggested fix: persist the whole multi-party authorisation in each party's ``pending``
        (pass every party's unlocks as ``extra``), let ``_settle`` re-authorise a kill switch
        that is already pledged to the same tid (``release_kill=True`` for it), and when
        re-sealing fails because a binding exists, assemble the seal from the votes the
        witnesses report in STATUS (``find_votes``) instead of requiring fresh votes.
        """
        from sigil.swap import propose_swap
        run = self.scenario(kinds="mixed")
        a, b = run.wallets["alice"], run.wallets["bob"]
        x = next(z for z in run.assets if a.balance(z) > 0)
        y = next(z for z in run.assets if b.balance(z) > 0)
        header, body, _terms = propose_swap(a, x, 10, b, y, 10)
        tid = model.transition_id(header)
        sigils = {s for s, _ in header["inputs"]}
        unlocks = {**a.authorise(header, body), **b.authorise(header, body)}
        for w in (a, b):
            w.cosign(header, unlocks)    # the parties exchange unlocks, as atomic_swap does
        kills = (a.kill_switches | b.kill_switches) & sigils
        a.seal(header, body, unlocks, only=sigils - kills)
        unlocks.update({**a.authorise(header, body, release_kill=True), **b.authorise(header, body, release_kill=True)})
        for w in (a, b):
            w.cosign(header, unlocks)
        for p in run.c.proxies.values():
            p.faults.only, p.faults.p_lose_reply = ("spend",), 1.0
        with self.assertRaises(SealFailed):
            a.seal(header, body, unlocks, only=kills)
        for p in run.c.proxies.values():
            p.faults.clear()
        time.sleep(run.cfg.pledge_ttl + run.cfg.max_skew + 1.5)
        for _ in range(3):
            for w in (a, b):
                w.release_expired_pledges()
        self.assertEqual((run._live_pledges(a), run._live_pledges(b)), ({}, {}), "the swap's pledges never settle")
        self.assertIn(tid, a.dossier.transitions)
        self.assertIn(tid, b.dossier.transitions)

    def test_failed_succession_attempt_halts_a_live_home(self):
        """FINDING (Medium, liveness; found by seed 39 of the long run, ``--seeds 39 --ops 30``,
        whose succession attempt failed and whose home then never voted again; reproduced
        here deterministically).

        Scenario: a home with a committee of 4 (q_k = 3). Its members are cut off from the
        committee's heartbeat probes for longer than ``dead_man``, but two standby members
        restart meanwhile (a restart starts a new observation window, SPEC §5.5), so only
        two of them consider the home dead. The operator tries ``RemoteNetwork.succeed``:
        each standby member is asked to SUCCEED on its own, the two that agree sign and
        *fence* at once, the other two refuse, and the call fails ("not enough standby members
        agree"). The partition heals; the home is alive.

        What happens: the two fenced members never acknowledge anything for the version
        again, so at most two acks can be collected and a witness needs three (mirror before
        vote): the live home can never vote again. It can only be retired by completing *that
        same* successor body (a cooperative rotation to exactly those new members, which the
        failed attempt's operator may no longer have), so the failed attempt silently decided
        the home's fate.

        Impact: one failed or premature succession attempt (a timing mistake, not an attack)
        halts every payment of a live constellation.

        Suggested fix: make succession two-phase in the client: ask every standby member
        whether it *would* sign (a read-only ``dead`` flag in ``/v0/info`` or a dry-run SUCCEED)
        and send SUCCEED only once a quorum would; and document that a successor body some
        member already signed must be completed, never abandoned (SPEC §5.5 / WIRE.md).
        """
        from .cluster import TOKEN
        # The restarted members say "dead" again ``dead_man`` seconds (less up to one: whole-second clock)
        # after they start, so the attempt must be over well before that: everything slow (new daemons, the
        # operator's client) is set up first, and ``dead_man`` leaves room for a loaded machine.
        run = self.scenario(kinds="mixed", committee=True, dead_man=8)
        c, cid = run.c, run.cids[0]
        home = c.indices(cid)
        new_urls = run._start_new(c.add_members(cid, ["rust", "python", "rust", "python"]))
        for i in home:
            c.probes[i].faults.partition = "refuse"
        time.sleep(run.cfg.dead_man + 1.5)
        net = RemoteNetwork({cid: list(run.directory[cid])}, committees={cid: list(run.committees[cid])},
                            timeout=5)
        ks = c.indices(cid, role="standby")
        for i in ks[:2]:          # these two start a new observation window
            c.kill(i)
            self.assertTrue(c.restart(i))
        with self.assertRaisesRegex(RuntimeError, "not enough standby members agree"):
            net.succeed(cid, new_urls, TOKEN)
        # ... and it was two of four that agreed, at the attempt and still after it.
        self.assertEqual(sorted(RemoteStandby(u).info()["dead"] for u in run.committees[cid]),
                         [False, False, True, True])
        for i in home:
            c.probes[i].faults.partition = None
        # Succession is two-phase: with only two members agreeing, nobody was asked to sign.
        self.assertEqual(sum(RemoteStandby(u).info()["fenced"] for u in run.committees[cid]), 0)
        time.sleep(1.5)
        try:
            with run._locked("alice", "bob"):
                self.pay(run, "alice", "bob", 1)     # the home is alive: this should seal
        except SealFailed as e:
            self.fail(f"the live home no longer seals after the failed succession attempt: {e}")


class FailedSuccession(ChaosCase):
    """What the operator (the harness) does after a succession fails partway, and what the liveness checks
    then expect. Two open observations of the long runs, reproduced deterministically:

    * ``--tls`` seed 4, ``pledge-unsettled``: standby members signed (and fenced for) a successor that never
      reached a quorum; the harness gave up and killed the successor's members, so the home could never collect
      its acknowledgement quorum again and the pledges addressed to it stayed unsettled. SPEC §5.5: a successor
      body some member signed must be completed, never abandoned. Harness bug.
    * plain seed 3, ``status-sweep-failed`` ("witness not active"): never-activated successor members were swept
      as honest, active witnesses, because a give-up (``unknown constellation``, a transient partition at the
      operator's first charter fetch) left them running and unretired, and because a restart racing the
      retirement could revive a retired member. Harness bug.
    """

    def succession_run(self, **over):
        return self.scenario(kinds="python", committee=True, dead_man=3, **over)

    def partial_signing(self):
        """Patch: only two of the four standby members are ever asked to SUCCEED (they sign and fence)."""
        orig = RemoteNetwork._committee_sign

        def partial(net, cid, *a, **kw):
            saved = net.committees[cid]
            net.committees[cid] = saved[:2]
            try:
                return orig(net, cid, *a, **kw)
            finally:
                net.committees[cid] = saved
        return patch.object(RemoteNetwork, "_committee_sign", partial)

    def test_retirement_beats_a_racing_restart(self):
        """A restart that passed its ``retired`` check and then waited for the cluster lock (the chaos
        thread's timer, a disk-full episode) must not revive a process the operator retires meanwhile."""
        run = self.succession_run()
        c, cid = run.c, run.cids[0]
        i = c.indices(cid)[0]
        started = threading.Event()
        result = []

        def racing_restart():
            started.set()
            result.append(run._restart_one(i))   # passes the retired check, then blocks on the lock

        with c.lock:
            t = threading.Thread(target=racing_restart)
            t.start()
            started.wait(5)
            time.sleep(0.3)
            run._retire([i])
        t.join(15)
        self.assertFalse(c.alive(i), "a retired process was revived by a restart that raced the retirement")

    def test_succession_works_when_the_home_is_unreachable_at_the_first_charter_fetch(self):
        """FINDING (harness): ``op_succession`` built its operator client without the verified local chain, so
        a partition hiding every home member at the first fetch raised ``unknown constellation`` (ValueError,
        not retried) and left the never-activated successors running, unretired."""
        run = self.succession_run()
        c, cid = run.c, run.cids[0]
        for i in c.indices(cid):
            c.proxies[i].faults.partition = "refuse"   # the public endpoints; the standby members hear the home
        outcome = run.op_succession(random.Random(1))
        for i in c.indices(cid):
            c.proxies[i].faults.partition = None
        self.assertEqual(outcome, "ok")
        self.assertEqual(run.cids[0], cid)
        self.assertNotEqual(run.directory[cid], [c.url(i) for i in c.indices(cid)[:4]])

    def test_a_failed_succession_with_signed_members_is_deferred_then_completed(self):
        """FINDING (harness; ``--tls`` seed 4): two standby members signed the successor and fenced, the
        recovery rotation failed (rogue certificates there), the harness killed the successor's members and
        the home, unable to get 3 of 4 acknowledgements, never voted again."""
        run = self.succession_run()
        c, cid = run.c, run.cids[0]
        old_urls = list(run.directory[cid])
        with self.partial_signing(), patch.object(run, "_recover_fenced_succession", return_value=None):
            outcome = run.op_succession(random.Random(1))
        self.assertEqual(outcome, "deferred")
        # The operator is told what state the home is in (not the misleading "not enough members agree").
        self.assertTrue(any("are now fenced" in n and "never abandon" in n for n in run.notes), run.notes[-5:])
        self.assertEqual(sum(s is True for s in run._standby_states(cid)), 2)
        self.assertEqual(run.directory[cid], old_urls)
        (_cid, new_urls, _new_k, _net, idx), = run.deferred_successions
        self.assertTrue(all(c.alive(i) and i not in c.retired for i in idx), "the signed successor's members were killed")
        # The home is halted: it cannot collect a quorum of mirror acknowledgements, whatever the wallets do.
        with self.assertRaises(SealFailed):
            with run._locked("alice", "bob"):
                self.pay(run, "alice", "bob", 1)
        run.heal()
        self.assertEqual(run.directory[cid], new_urls)
        self.assertEqual([x for x in run.liveness if x["kind"] == "succession-unfinished"], [])
        self.assertEqual(run.faults["failed-succession-recovered"], 1)
        self.pay_eventually(run, "alice", "bob", 1, within=60)
        self.assertEqual(self.check(run), [])

    def test_a_succession_nobody_signed_is_abandoned_and_its_members_are_not_swept(self):
        """No standby member signed (every one answered, none fenced): nothing is owed, the new processes are
        retired and the final STATUS sweep does not expect them to answer."""
        run = self.succession_run()
        c = run.c
        with patch.object(RemoteNetwork, "succeed", side_effect=RuntimeError("not enough standby members agree")):
            outcome = run.op_succession(random.Random(1))
        self.assertEqual(outcome, "failed")
        self.assertFalse(run.deferred_successions)
        self.assertTrue(c.retired and not any(c.alive(i) for i in c.retired))
        run.heal()
        run.final_status()
        self.assertEqual([x for x in run.liveness if x["kind"] == "status-sweep-failed"], [])

    def test_mutation_an_unfinishable_succession_is_still_reported(self):
        """The liveness check must still catch a real stall: a signed successor that cannot be completed is a
        ``succession-unfinished`` entry, and a never-activated member of the directory is still swept."""
        run = self.succession_run()
        cid = run.cids[0]
        with self.partial_signing(), patch.object(run, "_recover_fenced_succession", return_value=None):
            self.assertEqual(run.op_succession(random.Random(1)), "deferred")
            run.heal()
        self.assertEqual([x["kind"] for x in run.liveness if x["kind"] == "succession-unfinished"],
                         ["succession-unfinished"])
        # A member that is part of no constellation but not retired is a failure of the sweep, as before.
        extra = run.c.add_members(cid, ["python"])
        run._start_new(extra)
        run.final_status()
        self.assertIn("status-sweep-failed", [x["kind"] for x in run.liveness])


# ---------------------------------------------------------------------------------------------------------
# The opt-in modes (--tls, --stamps, --bonds): a short deterministic smoke test of each, and for every
# invariant of a mode a mutation test (a deliberately broken component the invariant must catch).

class TlsMode(ChaosCase):
    """``--tls``: the whole cluster over HTTPS; a rogue-CA certificate on one witness; operator listeners."""

    def tls_run(self, **over) -> ChaosRun:
        return self.scenario(tls=True, **over)

    def honest_witness(self, run) -> int:
        return next(i for i in run.c.indices(run.cids[0]) if i not in run.byz_idx)

    def test_smoke_rogue_certificate_and_operator_listener(self):
        """Every process serves HTTPS and has an operator listener; a witness with a rogue certificate is down
        to every client while payments complete with the rest, it rejoins with its good certificate, and an
        operator call with a valid token on a public listener is refused."""
        from . import mode_tls
        from sigil.server import RemoteWitness, Unreachable
        run = self.tls_run(kinds="mixed")
        c = run.c
        self.assertTrue(all(run.c.url(i).startswith("https://") for i in range(len(c.witnesses))))
        self.assertTrue(all(c.real_admin_url(i) != c.real_url(i) for i in range(len(c.witnesses))))
        self.pay(run, "alice", "bob")
        i = self.honest_witness(run)
        self.assertTrue(mode_tls.inject_rogue(c, i))
        with self.assertRaises(Unreachable):
            RemoteWitness(c.url(i), 2, cafile=c.tls.ca_file)
        self.assertTrue(run.modes[0].client_refuses_rogue(i))
        self.pay_eventually(run, "alice", "bob", 3)        # the other three members still seal
        self.assertTrue(mode_tls.restore_good(c, i))
        self.assertEqual(RemoteWitness(c.url(i), 5, cafile=c.tls.ca_file).pk, c.witnesses[i]["pk"])
        for j in range(len(c.witnesses)):
            if c.witnesses[j]["kind"].startswith("byz"):
                continue
            res = mode_tls.probe_public_operator_calls(c, j)
            self.assertEqual((res["status"], res["error"]), (403, "rejected"), (c.witnesses[j]["name"], res))
            self.assertIn("admin listener", res["message"])
        self.pay_eventually(run, "bob", "carol", 2)
        self.assertEqual(self.check(run), [])
        served = {p.name: dict(p.served_by_cert) for p in c.all_proxies()}
        self.assertEqual(sum(v.get("rogue", 0) for v in served.values()), 0, served)
        self.assertGreater(sum(v.get("good", 0) for v in served.values()), 0)

    def test_mutant_client_that_skips_certificate_verification_is_caught(self):
        """A wallet that does not verify certificates completes a request to the rogue-CA witness: the proxy
        served it over the rogue certificate, which the ledger reports; verifying clients are refused."""
        import ssl
        from unittest.mock import patch
        from . import mode_tls
        from sigil import server
        run = self.tls_run(kinds="python")
        c = run.c
        i = self.honest_witness(run)
        self.assertTrue(mode_tls.inject_rogue(c, i))
        self.assertTrue(run.modes[0].client_refuses_rogue(i))     # control: nothing to report so far
        self.assertEqual(run.modes[0].check(), [])

        def unverified(cafile=None):
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            ctx.check_hostname, ctx.verify_mode = False, ssl.CERT_NONE
            return ctx

        with patch.object(server, "tls_client_context", unverified):
            self.assertFalse(run.modes[0].client_refuses_rogue(i))
            server.RemoteWitness(c.url(i), 5, cafile=c.tls.ca_file)        # the broken client completes a request
        found = kinds_of(run.modes[0].check())
        self.assertEqual(found, {"TLS-untrusted-certificate-accepted"})

    def test_mutant_operator_calls_on_the_public_listener_are_caught(self):
        """A witness started without its operator listener serves operator calls (with a valid token) on the
        public one, which is what the separation forbids: the probe gets 200 and it is reported."""
        from . import mode_tls
        cfg = Config(seed=1001, sizes=[4, 4], committee=False, rotation=False, succession=False, kills=False,
                     hooks=False, net_faults=False, partitions=False, skew="none", disk=False, byz=0, byz_other=0,
                     mallory=False, delayed_expiry=0, workers=1, ops=0, tls=True, kinds="python")
        run = ChaosRun(cfg, log=_log)
        self.addCleanup(run.finish)
        # Before setup: the first process of the first constellation will serve operator calls publicly.
        orig = run.c.create

        def create(*a, **kw):
            cid = orig(*a, **kw)
            if not any(w.get("no_admin_listener") for w in run.c.witnesses):
                run.c.witnesses[run.c.indices(cid)[0]]["no_admin_listener"] = True
            return cid

        run.c.create = create
        run.setup()
        c = run.c
        bad = next(i for i, w in enumerate(c.witnesses) if w.get("no_admin_listener"))
        res = mode_tls.probe_public_operator_calls(c, bad)
        self.assertEqual(res["status"], 200, res)
        run.modes[0].ledger.public_probes.append((c.witnesses[bad]["name"], res))
        found = kinds_of(run.modes[0].check())
        self.assertEqual(found, {"TLS-operator-call-served-publicly"})
        good = next(i for i in range(len(c.witnesses)) if i != bad and not c.witnesses[i].get("no_admin_listener"))
        self.assertEqual(mode_tls.probe_public_operator_calls(c, good)["status"], 403)


class StampsMode(ChaosCase):
    """``--stamps``: paid stamps bought from real desk processes under faults; each invariant against a mutant."""

    def stamps_run(self, **over) -> ChaosRun:
        return self.scenario(stamps=True, manual=True, kinds="mixed", **over)

    def crash_and_buy(self, run, point: str, buyer: str = "alice") -> int:
        """Desk 0 runs with ``SIGIL_DESK_CRASH_AT=point``; a purchase makes it crash; it is restarted cleanly."""
        m, c = run.modes[0], run.c
        i = m.desks[0]
        c.kill(i)
        m.restart_desk(i, {"SIGIL_DESK_CRASH_AT": point})
        self.assertTrue(c.alive(i))
        m._buy(run.wallets[buyer], 2)
        deadline = time.monotonic() + 30
        while c.alive(i) and time.monotonic() < deadline:
            time.sleep(0.2)
        self.assertFalse(c.alive(i), f"the desk never reached its crash point {point}")
        m.restart_desk(i)
        self.assertTrue(c.alive(i))
        return i

    def resume_all(self, run, rounds: int = 3) -> None:
        for _ in range(rounds):
            for name, w in run.wallets.items():
                run.modes[0]._buy(w, 1, resume=True)

    def test_smoke_purchases_across_desk_crashes(self):
        """Starter and paid purchases, a desk killed after the payment arrived and one after its blind signatures were
        issued, a buyer resuming: no invariant is violated, and the check looked at real orders and desk rows."""
        run = self.stamps_run()
        m = run.modes[0]
        self.assertTrue(all(w.get("role") == "desk" for w in (run.c.witnesses[i] for i in m.desks)))
        self.crash_and_buy(run, "after_paid")
        self.crash_and_buy(run, "after_deliver_commit", buyer="bob")
        self.resume_all(run)
        self.assertEqual(self.check(run), [])
        rows = sum(len(m._rows(run.c.witnesses[i])) for i in m.desks)
        orders = sum(len(w.stamp_orders) for w in run.wallets.values())
        self.assertGreater(rows, 4)
        self.assertGreater(orders, 4)
        self.assertEqual(m.summary()["settle-left"] if "settle-left" in m.summary() else 0, 0)

    def test_mutant_desk_without_starter_quota_is_caught(self):
        run = self.stamps_run(stamps_mutant="nostarterquota")   # setup already asks each wallet for 4 starter stamps
        self.assertIn("STAMPS-starter-exceeded", kinds_of(self.check(run)))

    def test_mutant_desk_that_signs_more_than_was_paid_for_is_caught(self):
        run = self.stamps_run(stamps_mutant="freesign")
        self.assertIn("STAMPS-desk-over-issued", kinds_of(self.check(run)))

    def test_mutant_desk_that_forgets_a_paid_order_is_caught(self):
        run = self.stamps_run(stamps_mutant="forgetpaid")
        self.crash_and_buy(run, "after_receive_save")
        self.resume_all(run)
        found = self.check(run)
        self.assertIn("STAMPS-paid-order-lost", kinds_of(found))
        # The violation says where the order stopped: the buyer's record, its payment, and what each desk's books say.
        lost = next(v for v in found if v["kind"] == "STAMPS-paid-order-lost")
        self.assertEqual(set(lost["order"]), {"count", "payment_tid", "ref", "quote_expires", "quote_amount"})
        self.assertTrue(lost["payment"]["in_dossier"] or lost["payment"]["completed"], lost["payment"])
        self.assertEqual({r["state"] for r in lost["desk_rows"]}, {"quoted"}, lost["desk_rows"])   # the mutant forgot it
        self.assertIn("client_log_tail", lost)

    def test_a_cli_buyer_whose_finished_orders_exceed_the_stamps_it_holds_is_caught(self):
        run = self.stamps_run()
        m = run.modes[0]
        b = m.buyers[0]
        from sigil import cli, wallet_store
        w = wallet_store.load(b.dir, cli._network(m.dir_all), "chaos stamps passphrase")
        w.stamp_orders["ab" * 32] = {"state": "done", "count": 3, "witness": "x", "desk": "u", "starter": False,
                                     "payment_tid": None, "purchase_id": "ab" * 32}
        wallet_store.save(w, b.dir)
        found = self.check(run)
        self.assertIn("STAMPS-delivered-stamps-mismatch", kinds_of(found))

    def test_mutant_desk_that_marks_paid_before_keeping_the_payment_is_caught(self):
        run = self.stamps_run(stamps_mutant="nowalletsave")
        self.crash_and_buy(run, "after_paid")
        self.resume_all(run)
        self.assertIn("STAMPS-desk-lost-payment", kinds_of(self.check(run)))

    def test_mutant_client_that_decides_its_payment_died_pays_twice_and_is_caught(self):
        from sigil import stampdesk_client
        run = self.stamps_run()
        self.crash_and_buy(run, "after_paid")         # paid, not delivered: the order is resumable
        with patch.object(stampdesk_client.Buyer, "_payment_status", lambda self, order: "dead"):
            self.resume_all(run, rounds=1)
        found = kinds_of(self.check(run))
        self.assertTrue({"STAMPS-buyer-charged-wrongly", "STAMPS-desk-income-mismatch"} & found, found)

    def test_mutant_client_that_keeps_stamps_twice_is_caught(self):
        from sigil import stampdesk_client
        real = stampdesk_client.Buyer._finish

        def finish(self, witness, order, signatures):
            n = real(self, witness, order, signatures)
            pool = self.w.stamps[witness.pk]
            pool.extend(dict(s) for s in pool[-n:])
            return n

        run = self.stamps_run()
        with patch.object(stampdesk_client.Buyer, "_finish", finish):
            run.modes[0]._buy(run.wallets["carol"], 2)
        self.assertIn("STAMPS-duplicate-stamp-in-wallet", kinds_of(self.check(run)))

    def test_mutant_witness_that_forgets_redeemed_stamps_is_caught(self):
        """The same stamp sent twice is answered twice by a witness that does not remember it; the real one answers
        ``missing or spent stamp`` the second time (control)."""
        for mutant, caught in ((None, False), ("nostampmemory", True)):
            with self.subTest(mutant=mutant):
                run = self.stamps_run(stamps_witness_mutant=mutant, seed=1000 + bool(mutant))
                m, c = run.modes[0], run.c
                w = run.wallets["alice"]
                j = next(i for i in m.stamped if (c.witnesses[i]["kind"] == "mutant:nostampmemory") == caught)
                pk = c.witnesses[j]["pk"]
                stamp = w.stamps[pk][0]
                req = {"sigil": "00" * 32, "header": {}, "home": run.cids[-1], "lock": {}, "salt": "00" * 16,
                       "unlock": {}, "stamp": stamp}
                rw = RemoteWitness(c.url(j), 5, **run._tls_kw(c.url(j)))
                for _ in range(2):
                    try:
                        rw.spend(req)
                    except Exception:   # noqa: BLE001 - refused: only the stamp's fate is under test
                        pass
                found = kinds_of(self.check(run))
                self.assertEqual("STAMPS-stamp-redeemed-twice" in found, caught, found)


class StampsBuyerDriver(unittest.TestCase):
    """A CLI buyer's driver thread never starts a run once healing began; the settle phase's own runs still do."""

    def mode(self, d):
        return SimpleNamespace(dir=d, rng=random.Random(1), S="s" * 64, D="d" * 64, stop=threading.Event(),
                               pass_file=os.path.join(d, "pw"), dir_all=os.path.join(d, "dir.json"),
                               count=lambda *a, **k: None)

    def test_no_run_is_started_after_healing_began(self):
        from .mode_stamps import Buyer
        with tempfile.TemporaryDirectory() as d, patch("subprocess.Popen") as popen:
            m = self.mode(d)
            b = Buyer(m, "b")
            m.stop.set()
            self.assertIsNone(b.run_once(2, driver=True))
            popen.assert_not_called()
            self.assertEqual(b.runs, 0)

    def test_the_settle_phase_still_runs_the_cli_after_healing_began(self):
        from .mode_stamps import Buyer
        with tempfile.TemporaryDirectory() as d, patch("subprocess.Popen") as popen:
            popen.return_value.poll.return_value = 0
            popen.return_value.returncode = 0
            m = self.mode(d)
            b = Buyer(m, "b")
            m.stop.set()
            self.assertEqual(b.run_once(1, resume=True), 0)
            popen.assert_called_once()
            self.assertIn("--resume", popen.call_args.args[0])


class BondsMode(ChaosCase):
    """``--bonds``: bonded witnesses, three auditor processes, an equivocator, claims; each invariant against a mutant."""

    def bonds_run(self, **over) -> ChaosRun:
        return self.scenario(bonds=True, manual=True, kinds="mixed", **over)

    def ledger_kinds(self, run) -> set:
        return {v["kind"] for v in run.modes[0].ledger.violations}

    def test_bonds_without_clock_faults_can_still_warp_past_a_blocking_claim(self):
        """Seed 9 of ``--tls --stamps --bonds`` draws ``skew="none"``; without the clock shim the mode could not
        release a claim blocked by an unfinished one (BOND-4) and ended with ``bond-unclaimed`` (twice in a row)."""
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=9, skew="none", bonds=True), workdir=directory)
            self.assertIsNotNone(run.skew_so)
        with tempfile.TemporaryDirectory() as directory:
            run = ChaosRun(Config(seed=9, skew="none"), workdir=directory)
            self.assertIsNone(run.skew_so)

    def test_smoke_equivocation_attacks_and_a_claim_with_a_killed_claimer(self):
        """An equivocation observed by an honest wallet; forged proofs, wrong payouts and an early unbond are all
        refused; a claimer killed once an auditor signed, an auditor SIGKILLed; the claim still completes once, with
        the designed shares, and every holder sees the bond gone."""
        run = self.bonds_run()
        m = run.modes[0]
        self.assertTrue(m.drive_equivocation())
        m._probe_forged()
        m._probe_wrong_payout()
        m._probe_unbond()
        self.assertEqual(m.ledger.violations, [])
        what = m._claim_once(m.claimers[0], kill="after-sign")
        m.kill_auditor(m.auditors[0], 0.2)
        time.sleep(1.5)
        m.restart_auditor(m.auditors[0])
        self.assertTrue(m.drive_claim(), (what, m.stats))
        m._claim_once(m.claimers[1], kill=None)       # a second claim of the same bond is refused
        self.assertEqual(self.check(run), [])
        self.assertEqual(len(m.receipts), 1)
        self.assertGreater(m.ledger.signs_ok, 1)
        self.assertGreater(m.ledger.signs_refused, 3)
        self.assertGreater(m.stats["forged-claims-sent"], 8)
        self.assertEqual(m.unbond_ok, [])

    def test_a_claim_sealed_by_a_killed_claimer_is_recovered_at_the_settle(self):
        """The state of the soak's ``bond-unclaimed``: the bond home bound the claim and the claimer died before
        finalising it. The settle phase asks another claimer first, which only sees the bond spent; it must go on
        to the one that holds the claim."""
        run = self.bonds_run()
        m = run.modes[0]
        self.assertTrue(m.drive_equivocation())
        holder, answered, procs = m.claimers[2], [], []

        def hook(proxy, method, body):
            if method != "spend" or not procs:
                return None
            answered.append(proxy.name)
            if len(set(answered)) < len(run.c.indices(m.Y)):
                return None
            return ("after", 0.0, lambda: procs[0].poll() is None and procs[0].kill())

        for i in run.c.indices(m.Y):
            run.c.proxies[i].kill_hook = hook
        holder_run = holder.run
        holder.run = lambda *a, **k: holder_run(*a, **{**k, "on_proc": procs.append}
                                                if a[0] == "claim-bond" else k)
        what = m._claim_once(holder, kill=None)
        holder.run = holder_run
        for i in run.c.indices(m.Y):
            run.c.proxies[i].kill_hook = None
        self.assertEqual((m.receipts, len(set(answered))), ({}, len(run.c.indices(m.Y))), (what, m.last_failure))
        self.assertEqual(m._claim_once(m.claimers[1], kill=None), "spent")
        m.settle(time.monotonic())
        self.assertEqual(len(m.receipts), 1, (m.stats, m.last_failure))
        self.assertEqual(self.check(run), [])

    def test_mutant_auditor_that_signs_a_second_claim_is_caught(self):
        run = self.bonds_run(bonds_mutant="secondclaim")
        m = run.modes[0]
        self.assertTrue(m.drive_equivocation())
        m._claim_once(m.claimers[0], kill="after-sign")
        m._claim_once(m.claimers[1], kill=None)       # a different claim, while the first one is live
        self.assertIn("BOND-auditor-second-claim", self.ledger_kinds(run))

    def test_control_honest_auditors_refuse_the_second_claim(self):
        run = self.bonds_run()
        m = run.modes[0]
        self.assertTrue(m.drive_equivocation())
        m._claim_once(m.claimers[0], kill="after-sign")
        m._claim_once(m.claimers[1], kill=None)
        self.assertNotIn("BOND-auditor-second-claim", self.ledger_kinds(run))
        self.assertGreater(m.ledger.by_bond and len(next(iter(m.ledger.by_bond.values()))), 0)

    def test_mutant_auditor_that_loses_its_state_on_restart_is_caught(self):
        run = self.bonds_run(bonds_mutant="forget")
        m = run.modes[0]
        self.assertTrue(m.drive_equivocation())
        m._claim_once(m.claimers[0], kill="after-sign")
        for i in m.auditors:                          # every auditor restarts: the signed table is gone
            m.kill_auditor(i, 0.1)
        time.sleep(1.5)
        for i in m.auditors:
            m.restart_auditor(i)
        m._claim_once(m.claimers[1], kill=None)
        self.assertIn("BOND-auditor-second-claim", self.ledger_kinds(run))

    def test_mutant_auditor_that_accepts_any_proof_is_caught(self):
        run = self.bonds_run(bonds_mutant="anyproof")
        run.modes[0]._probe_forged()
        self.assertIn("BOND-honest-witness-convicted", self.ledger_kinds(run))

    def test_mutant_auditor_that_ignores_the_payout_policy_is_caught(self):
        run = self.bonds_run(bonds_mutant="nopolicy")
        m = run.modes[0]
        self.assertTrue(m.drive_equivocation())
        m._probe_wrong_payout()
        self.assertIn("BOND-wrong-payout", self.ledger_kinds(run))

    def test_mutant_wallet_that_accepts_a_forged_proof_is_caught(self):
        from sigil import wallet
        run = self.bonds_run()
        m = run.modes[0]
        m._probe_forged()
        self.assertEqual(run.violations, [])           # control: the real wallet refuses
        with patch.object(wallet, "verify_equivocation", lambda *a, **k: True):
            m._probe_forged()
        self.assertIn("BOND-honest-witness-convicted", kinds_of(run.violations))

    def test_mutant_bond_home_that_ignores_the_unbond_time_is_caught(self):
        run = self.bonds_run(bonds_mutant="earlyunbond")
        m = run.modes[0]
        m._probe_unbond()
        self.assertIn("BOND-early-unbond", kinds_of(m.unbond_ok))

    def test_control_early_unbond_is_refused(self):
        run = self.bonds_run()
        run.modes[0]._probe_unbond()
        self.assertEqual(run.modes[0].unbond_ok, [])
        self.assertEqual(run.modes[0].stats["unbond-attempted"], 1)

    def test_two_completed_claims_are_reported_as_paid_twice(self):
        run = self.bonds_run()
        m = run.modes[0]
        m.receipts.update({"aa" * 32: {"tid": "aa" * 32}, "bb" * 32: {"tid": "bb" * 32}})
        self.assertIn("BOND-paid-twice", kinds_of(m.check()))


if __name__ == "__main__":
    unittest.main()
