"""A settle step that ran out of the harness's own time is reported as that, and a thing still wrong stays wrong.

Under load the settle phase stopped before its work was done: ``--stamps`` seed 10 ended
``STAMPS-paid-order-lost`` + ``STAMPS-desk-income-mismatch`` at load average 22 with orders unfinished after 210 s;
with the budget shrunk (``--set liveness_bound=0.5``) a plain run ends ``pledge-unsettled`` on an idle machine.
``gaveup.py`` gives every step a second window and names what only the second window finished. The wallets here
are fakes, so which pass settles what is fixed; no cluster runs.
"""

import random
import time
import unittest
from collections import Counter
from unittest.mock import patch

from tests.integration.chaos import gaveup
from tests.integration.chaos.mode_bonds import BondsMode
from tests.integration.chaos.mode_stamps import StampsMode
from tests.integration.chaos.run import ChaosRun, Config

BUSY = {"loadavg": [40.0, 40.0, 40.0], "cpus": 4, "overloaded": True}
IDLE = {"loadavg": [0.1, 0.1, 0.1], "cpus": 4, "overloaded": False}


class FakeWallet:
    """One coin pledged to ``tid``; the pledge goes at pass ``clears_at`` (never if ``None``)."""

    def __init__(self, name: str, clears_at: int | None, tid: str = "t1"):
        self.name, self.clears_at, self.passes = name, clears_at, 0
        self.holdings = {"p": {"sigil": "s-" + name}}
        self.pledged = {"s-" + name: (0, tid, 0)}
        self.kill_switches: set = set()
        self.completed: list = []

    def release_expired_pledges(self):
        self.passes += 1
        if self.clears_at is not None and self.passes >= self.clears_at:
            self.pledged.clear()
        return []


def bare_run(*wallets, bound: float = 0.0) -> ChaosRun:
    run = ChaosRun.__new__(ChaosRun)
    run.cfg = Config(seed=1, liveness_bound=bound, settle_extra=bound)
    run.wallets = {w.name: w for w in wallets}
    run.liveness, run.undelivered, run.swaps, run.modes, run.notes = [], [], [], [], []
    run.log_fn, run.started, run.ops = None, time.monotonic(), Counter()
    run.payee_of, run.why_undelivered, run.anomalies = {}, {}, []
    run._diagnose = lambda *a: {}
    return run


@patch.object(gaveup, "MIN_EXTRA_PASSES", 3)
class Pledges(unittest.TestCase):
    def kinds(self, run):
        return [x["kind"] for x in run.liveness]

    def test_a_pledge_settled_only_by_the_second_window_is_the_harness_giving_up(self):
        run = bare_run(FakeWallet("alice", clears_at=2))      # the budget is 0: no pass happens in it
        run._settle_pledges()
        self.assertEqual(self.kinds(run), [gaveup.GAVE_UP])
        entry = run.liveness[0]
        self.assertEqual((entry["would_be"], entry["passes"], entry["extra_passes"]), ("pledge-unsettled", 0, 2))
        self.assertIn("loadavg", entry)

    def test_a_pledge_that_never_settles_is_still_pledge_unsettled(self):
        run = bare_run(FakeWallet("alice", clears_at=None))
        run._settle_pledges()
        self.assertEqual(self.kinds(run), ["pledge-unsettled"])
        self.assertEqual(run.liveness[0]["settle"]["extra_passes"], 3)
        self.assertTrue(gaveup.fails(run.liveness[0]))

    def test_one_of_two_settles_late_and_the_other_still_fails(self):
        run = bare_run(FakeWallet("alice", clears_at=1), FakeWallet("bob", clears_at=None))
        run._settle_pledges()
        self.assertEqual(sorted(self.kinds(run)), [gaveup.GAVE_UP, "pledge-unsettled"])

    def test_a_known_unfinishable_swap_gets_no_second_window(self):
        w = FakeWallet("alice", clears_at=None)
        run = bare_run(w)
        run.swaps = [("alice", "bob", {}, {}, "t1")]
        run._settle_pledges()
        self.assertEqual((self.kinds(run), w.passes), (["known:swap-unfinishable"], 0))

    def test_a_delivery_that_succeeds_only_late_is_the_harness_giving_up(self):
        a, b = FakeWallet("alice", clears_at=None), FakeWallet("bob", clears_at=None)
        a.pledged.clear()
        b.pledged.clear()
        run = bare_run(a, b)
        run.undelivered = [("alice", "bob", "t9", [])]
        answers = iter([False, True])
        run._deliver = lambda payer, payee, tid, refs: next(answers) or bool(run.undelivered.append(
            (payer.name, payee.name, tid, refs)))
        run._settle_pledges()
        self.assertEqual([x["would_be"] for x in run.liveness], ["payment-undelivered"])


class Verdict(unittest.TestCase):
    def test_a_give_up_is_excused_only_on_a_busy_machine(self):
        self.assertFalse(gaveup.fails({"kind": gaveup.GAVE_UP, "overloaded": True}))
        self.assertTrue(gaveup.fails({"kind": gaveup.GAVE_UP, "overloaded": False}))
        self.assertTrue(gaveup.fails({"kind": gaveup.GAVE_UP}))
        self.assertFalse(gaveup.fails({"kind": "known:swap-unfinishable"}))
        for kind in ("pledge-unsettled", "final-payment-failed", "bond-unclaimed", "payment-undelivered"):
            self.assertTrue(gaveup.fails({"kind": kind, "overloaded": True}), kind)

    def test_the_load_stretches_a_budget_between_one_and_the_cap(self):
        self.assertEqual(gaveup.load_factor(IDLE), 1.0)
        self.assertEqual(gaveup.load_factor({"loadavg": [8.0, 6.0, 1.0], "cpus": 4}), 2.0)
        self.assertEqual(gaveup.load_factor(BUSY), gaveup.MAX_LOAD_FACTOR)
        with patch("os.getloadavg", return_value=(1.0, 40.0, 1.0)), patch("os.cpu_count", return_value=4):
            self.assertTrue(gaveup.machine_load()["overloaded"])


class Stamps(unittest.TestCase):
    """``StampsMode.settle``: the first rounds leave two paid orders; the second window finishes one."""

    def test_the_order_finished_late_is_a_give_up_and_the_other_stays_unfinished(self):
        run = bare_run(bound=0.0)
        mode = StampsMode.__new__(StampsMode)
        mode.run, mode.stats = run, {}
        left = [{("buyer-0", "a" * 64), ("buyer-0", "b" * 64)}]
        rounds = iter([(5, 2, 0), (5, 1, 0)])
        calls = []

        def resume(end, min_rounds, timeout):
            calls.append(timeout)
            if len(calls) == 2:
                left[0] = {("buyer-0", "b" * 64)}
            return next(rounds)

        mode._resume_rounds, mode._unfinished_paid = resume, lambda: left[0]
        mode.settle(time.monotonic())
        self.assertEqual([(x["would_be"], x["purchase_id"]) for x in run.liveness],
                         [("STAMPS-paid-order-lost", "a" * 16)])
        self.assertGreater(calls[1], calls[0])               # the second window waits longer for a desk
        self.assertEqual(mode.stats["settle-left"], 1)        # ``check`` still reports the other

    def test_nothing_left_means_no_second_window(self):
        run = bare_run()
        mode = StampsMode.__new__(StampsMode)
        mode.run, mode.stats = run, {}
        mode._resume_rounds, mode._unfinished_paid = lambda *a: (1, 0, 0), lambda: set()
        mode.settle(time.monotonic())
        self.assertEqual(run.liveness, [])


class Bonds(unittest.TestCase):
    def mode(self, claims_on_window: int):
        run = bare_run()
        mode = BondsMode.__new__(BondsMode)
        mode.run, mode.stats, mode.victims, mode.proof_seen = run, {}, [], True
        mode.receipts, mode.warps, mode.rng, mode.claimers = {}, 0, random.Random(1), [None]
        windows = []

        def claim_until(end, limit):
            windows.append(limit)
            if len(windows) == claims_on_window:
                mode.receipts["t"] = {}
            return 1

        mode._claim_until, mode._claim_once = claim_until, lambda *a, **k: "refused"
        return run, mode

    def test_a_claim_made_in_the_second_window_is_a_give_up(self):
        run, mode = self.mode(2)
        mode.settle(time.monotonic())
        self.assertEqual([x["would_be"] for x in run.liveness], ["bond-unclaimed"])

    def test_a_claim_never_made_leaves_it_to_the_check(self):
        run, mode = self.mode(3)
        mode.settle(time.monotonic())
        self.assertEqual((run.liveness, mode.receipts), ([], {}))


class SpentBondSettle(unittest.TestCase):
    """``--bonds`` seed 29 of the soak: ``bond-unclaimed`` with a claimer that held the sealed claim as pending.
    The settle loop asked another claimer first, was told "bond already spent" and stopped."""

    def settle(self, holder: int | None):
        run = bare_run()
        mode = BondsMode.__new__(BondsMode)
        mode.run, mode.stats, mode.receipts, mode.auditors, mode.claimers = run, {}, {}, [], ["cl-0", "cl-1", "cl-2"]
        asked = []

        def claim_once(cl, **kw):
            asked.append(cl)
            if holder is not None and cl == mode.claimers[holder]:
                mode.receipts["t"] = {}
                return "recovered"
            return "spent"

        mode._claim_once = claim_once
        with patch("tests.integration.chaos.mode_bonds.time.sleep", lambda s: None):
            mode._claim_until(time.monotonic() + 30, 0)
        return mode, asked

    def test_the_claimer_that_holds_the_claim_is_reached(self):
        for holder in (0, 1, 2):
            with self.subTest(holder=holder):
                self.assertIn("t", self.settle(holder)[0].receipts)

    def test_it_stops_once_every_claimer_has_seen_the_bond_spent(self):
        mode, asked = self.settle(None)
        self.assertEqual((sorted(asked), mode.receipts), (["cl-0", "cl-1", "cl-2"], {}))


@patch.object(gaveup, "MIN_EXTRA_PASSES", 2)
class FinalPayment(unittest.TestCase):
    """``_check_final_payments`` with a wallet whose seals fail a fixed number of times."""

    def run_with(self, failures: int):
        w = FakeWallet("alice", clears_at=1)
        w.pledged.clear()
        w.address = lambda: {}
        w.payment_outputs = lambda *a: ([], [])
        run = bare_run(w)
        run._holding_asset = lambda _w: Counter(asset=1)
        run._resurrected, run._holding_view = lambda _w: [], lambda _w: []
        left = [failures]

        def transact(*a):
            if left[0]:
                left[0] -= 1
                raise ValueError("too slow")
            return "t" * 64

        run._transact, run._deliver = transact, lambda *a: True
        # the deadline is past and the 30 s after it are cut to nothing
        clock = iter(range(0, 10_000, 40))
        with patch("tests.integration.chaos.run.time.monotonic", lambda: next(clock)), \
                patch("tests.integration.chaos.run.time.sleep", lambda s: None):
            run._check_final_payments(0.0)
        return run

    def test_a_payment_that_goes_through_late_is_a_give_up(self):
        run = self.run_with(1)
        self.assertEqual([x["would_be"] for x in run.liveness], ["final-payment-failed"])
        self.assertEqual(run.ops["final-payment:ok"], 1)

    def test_a_wallet_that_cannot_pay_still_fails(self):
        run = self.run_with(100)
        self.assertEqual([x["kind"] for x in run.liveness], ["final-payment-failed"])
        self.assertEqual(run.ops["final-payment:failed"], 1)


class Mallory(unittest.TestCase):
    def test_no_member_answering_is_not_a_crash_of_the_harness(self):
        """``random.choice([])``: seen as an ``IndexError`` anomaly in ``op_mallory`` on a loaded run."""
        run = bare_run()
        run.wallet_locks = {"mallory": __import__("threading").Lock()}
        run.mal_asset = "m"

        class Net:
            def witnesses(self, cid):
                return []

        class M:
            network, keys = Net(), {}
            holdings = {"x": {"parcel": {"asset": "m", "amount": 1, "home": "h", "lock": {"op": "sig", "pk": "k"},
                                         "salt": ""}, "sigil": "s", "ref": {}}}

            def address(self):
                return {"home": "h", "lock": {"op": "sig", "pk": "k"}, "salt": ""}

            def prepare(self, *a, **k):
                return {}, {}, "t"

        run.mallory, run.byz_idx, run.c = M(), set(), None
        with patch("tests.integration.chaos.run.mirror_acks", return_value=[]), \
                patch("tests.integration.chaos.run.model.parcel", return_value={}):
            self.assertEqual(run.op_mallory(random.Random(1)), "no-witnesses")


if __name__ == "__main__":
    unittest.main()
