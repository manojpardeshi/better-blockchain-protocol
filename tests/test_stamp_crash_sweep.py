"""Crash sweep of the paid-stamps flow: paid => resumable to delivered, and never charged twice.

``sigil.cli buy-stamps`` runs against real desk servers in front of real witness servers
(``tests.desk_support.MultiDeskWorld``). Each case kills the buyer, or a desk, at ONE point, rebuilds the killed
side from its files alone, runs ``buy-stamps --resume`` (the contract's recovery path) and checks, from the
buyer's wallet directory and the desks' own books:

* no order the buyer paid is left unfinished, and each one delivered valid stamps;
* the buyer was charged exactly the price of the stamps it holds (never twice, never for nothing), and each desk
  holds exactly the payment for the stamps it signed for this buyer.

The buyer's points are every event of a whole run (``tests.stamp_sweep``): each atomic write of the wallet
(including between its two files), each desk request before it leaves and after the desk answered, each witness
seal request before and after. The desks' points are ``sigil.desk.CRASH_POINTS``. Set ``SIGIL_SWEEP_DEEP=1`` for the
slow cases (every buyer event x every desk point; a second buyer crash in the resumed run).
"""

import contextlib
import os
import random
import unittest
from unittest import mock

from sigil import desk as desk_mod
from sigil import stampdesk_client
from sigil.desk import CRASH_POINTS
from sigil.stamps import verify_stamp
from tests.desk_support import MultiDeskWorld
from tests.stamp_sweep import Buyer, Crash, DeskCrash, DeskEvents, Events, PartialSeal

DEEP = os.environ.get("SIGIL_SWEEP_DEEP") == "1"
PAID_POINTS = tuple(p for p in CRASH_POINTS if p != "starter_after_commit")   # the starter path moves no money
PRICE = 5


class SweepCase(unittest.TestCase):
    N = 2
    COUNT = 2
    ENCRYPTED = False
    DESK_KW: dict = {}

    def setUp(self):
        self.w = MultiDeskWorld(self, self.N, **self.DESK_KW)
        self.buyers = []

    def buyer(self) -> Buyer:
        b = Buyer(self.w, f"bob{len(self.buyers)}", encrypted=self.ENCRYPTED)
        self.buyers.append(b)
        self.addCleanup(b.cleanup)
        return b

    # -- what a user does, and what must hold afterwards

    def unfinished(self, b: Buyer) -> list:
        return [o for o in b.orders().values() if o.get("state") != "done" and "serials" in o]

    def unfinished_paid(self, b: Buyer) -> list:
        return [o for o in self.unfinished(b) if o.get("payment_tid") is not None]

    def resume(self, b: Buyer, rounds: int = 4) -> None:
        """``buy-stamps --resume`` until no order is left (a desk that is down is restarted by the caller first)."""
        for _ in range(rounds):
            rc, out = b.run(self.COUNT, "--resume")
            self.assertEqual(rc, 0, out)
            if not self.unfinished(b):
                break

    def finish(self, b: Buyer) -> None:
        """After a crash: resume; if nothing was ordered yet, buy again."""
        self.resume(b)
        if sum(b.held()) < self.COUNT * self.N and not self.unfinished_paid(b):
            rc, out = b.run(self.COUNT)
            self.assertEqual(rc, 0, out)
            self.resume(b)

    def incomes(self) -> list:
        return [self.w.desk_balance(i) for i in range(self.N)]

    def assert_consistent(self, b: Buyer, where: str, income0: list) -> None:
        """Paid => delivered; charged once; the desks hold exactly what was paid for the stamps the buyer holds."""
        held = b.held()
        orders = b.orders()
        self.assertEqual(self.unfinished_paid(b), [], f"{where}: a paid order was left unfinished")
        done = [o for o in orders.values() if o.get("state") == "done" and not o.get("starter")]
        self.assertEqual(sum(o["count"] for o in done), sum(held), f"{where}: stamps held {held} vs orders {orders}")
        charged = b.funds - b.balance()
        self.assertEqual(charged, PRICE * sum(held), f"{where}: charged {charged} for {sum(held)} stamps (held {held})")
        now = self.incomes()
        self.assertEqual([n - o for n, o in zip(now, income0)], [PRICE * h for h in held],
                         f"{where}: desk income {now} (was {income0}) for stamps {held}")
        w = b.wallet()
        for witness in self.w.witnesses:
            for stamp in w.stamps.get(witness.pk, []):
                self.assertTrue(verify_stamp(witness.stamps.public, stamp), where)

    # -- the sweeps

    def baseline(self, *, fail: bool = False) -> Events:
        """A run without a fault: its events, in order."""
        b = self.buyer()
        ev = Events(fail=fail)
        rc, out = b.run(self.COUNT, events=ev)
        self.assertEqual((rc, out["errors"]), (0, []), out)
        self.assertEqual(b.held(), [self.COUNT] * self.N)
        return ev

    def sweep_buyer(self, *, jump: int = 0, limit: int | None = None) -> list:
        """The buyer's process dies at event k, for every event k of a whole run; the next process resumes."""
        base = self.baseline()
        fired = []
        for k in range(1, (limit or base.n) + 1):
            b = self.buyer()
            income0 = self.incomes()
            ev = Events(k)
            with self.assertRaises(Crash, msg=f"event {k} {base.log[k - 1]} never happened"):
                b.run(self.COUNT, events=ev)
            fired.append(ev.fired)
            if jump:
                self.w.clock.advance(jump)
            self.finish(b)
            self.assert_consistent(b, f"crash at event {k} ({ev.fired}), clock +{jump}", income0)
        return fired

    def sweep_lost_messages(self, *, jump: int = 0) -> None:
        """Every desk request and witness seal request fails once (the buyer lives on): the next resume ends consistent."""
        base = self.baseline(fail=True)
        self.assertGreater(base.n, 8)
        for k in range(1, base.n + 1):
            b = self.buyer()
            income0 = self.incomes()
            ev = Events(k, fail=True)
            b.run(self.COUNT, events=ev)
            self.assertEqual(ev.fired, base.log[k - 1], f"event {k} never happened")
            if jump:
                self.w.clock.advance(jump)
            self.finish(b)
            self.assert_consistent(b, f"message {k} ({ev.fired}) lost, clock +{jump}", income0)

    def sweep_desk_writes(self, i: int, *, jump: int = 0) -> list:
        """Desk ``i`` dies just before its k-th write (wallet files, database rows) of a whole purchase, for k = 1, 2,
        ... until a purchase has fewer writes than k (what a desk writes depends on what it did before, e.g. a prune)."""
        fired, k = [], 1
        while True:
            b = self.buyer()
            income0 = self.incomes()
            crash = DeskEvents(self.w, i, k)
            with crash:
                b.run(self.COUNT)
            if crash.fired is None:
                self.assertEqual(b.held(), [self.COUNT] * self.N)
                return fired
            fired.append(crash.fired)
            self.w.kill_desk(i)
            if jump:
                self.w.clock.advance(jump)
            self.w.restart_desk(i)
            self.finish(b)
            self.assert_consistent(b, f"desk {i} died before its write {k} ({crash.fired}), clock +{jump}", income0)
            k += 1
            self.assertLess(k, 200)

    def partial_seal(self, down_idx: tuple, *, jump: int = 0) -> None:
        """The payment is bound at only some witnesses of the home (the rest are down): resume once they are back."""
        members = self.w.sim.members[self.w.H]
        b = self.buyer()
        income0 = self.incomes()
        ev = PartialSeal(self.w.sim, {members[i].pk for i in down_idx})
        try:
            rc, out = b.run(self.COUNT, events=ev)
        finally:
            self.w.sim.down.clear()
        self.assertEqual(ev.fired, "seal:1:sent")
        self.assertEqual(rc, 0, out)
        if len(down_idx) >= 2:   # a quorum of the 4 is 3
            self.assertEqual(b.held(), [0, 0], "the payment cannot have completed")
        if jump:
            self.w.clock.advance(jump)
        self.finish(b)
        self.assert_consistent(b, f"payment bound at witnesses {set(range(len(members))) - set(down_idx)} only, clock +{jump}",
                               income0)

    def desk_dies(self, i: int, point: str, *, jump: int = 0) -> None:
        """Desk ``i`` dies the first time it reaches ``point``; it is rebuilt from its files; the buyer resumes."""
        b = self.buyer()
        income0 = self.incomes()
        crash = DeskCrash(self.w, i, point)
        with crash:
            b.run(self.COUNT)
        self.assertEqual(crash.fired, [point], f"desk {i} never reached {point}")
        self.w.kill_desk(i)
        if jump:
            self.w.clock.advance(jump)
        self.w.restart_desk(i)
        self.finish(b)
        self.assert_consistent(b, f"desk {i} died at {point}, clock +{jump}", income0)


class BuyerSweepBase(SweepCase):
    def whole_run(self):
        fired = self.sweep_buyer()
        self.assertGreater(len(fired), 30)
        self.assertTrue({"write:state.json", "write:dossier.json", "desk:quote:sent", "desk:quote:reply-lost",
                         "seal:1:sent", "seal:1:done", "desk:purchase:sent", "desk:purchase:reply-lost"} <= set(fired))


class BuyerCrashSweep(BuyerSweepBase):
    def test_every_buyer_event_of_a_whole_run(self):
        self.whole_run()

    def test_every_buyer_event_then_the_quotes_expire_before_the_resume(self):
        """The resume comes after the quotes ran out and the pledges expired, still inside the pay grace."""
        self.sweep_buyer(jump=self.w.desks[0].quote_ttl + 10)

    def test_every_buyer_event_then_an_hour_passes(self):
        self.sweep_buyer(jump=3600)


class EncryptedBuyerCrashSweep(BuyerSweepBase):
    """The whole-run sweep with an encrypted wallet: keys.json is rewritten only when a key was added, not in step with state.json."""

    ENCRYPTED = True

    def test_every_buyer_event_of_a_whole_run(self):
        self.whole_run()


class LostMessageSweep(SweepCase):
    def test_every_desk_and_witness_request_is_lost_once(self):
        self.sweep_lost_messages()

    def test_every_request_is_lost_once_and_the_quotes_expire_before_the_resume(self):
        self.sweep_lost_messages(jump=self.w.desks[0].quote_ttl + 10)


class PartialSealSweep(SweepCase):
    def test_a_payment_bound_at_some_witnesses_only(self):
        for down in ((0, 1), (2, 3), (0, 3), (1,), (0, 1, 2, 3)):
            with self.subTest(down=down):
                self.partial_seal(down)

    def test_a_payment_bound_at_some_witnesses_only_and_the_pledge_expires_before_the_resume(self):
        for down in ((0, 1), (2, 3), (0, 3), (1,), (0, 1, 2, 3)):
            with self.subTest(down=down):
                self.partial_seal(down, jump=600 + 120 + 10)


class DeskCrashSweep(SweepCase):
    def test_each_desk_dies_at_each_point(self):
        for i in range(self.N):
            for point in PAID_POINTS:
                with self.subTest(desk=i, point=point):
                    self.desk_dies(i, point)

    def test_each_desk_dies_at_each_point_and_the_quote_expires_before_it_is_back(self):
        for i in range(self.N):
            for point in PAID_POINTS:
                with self.subTest(desk=i, point=point):
                    self.desk_dies(i, point, jump=self.w.desks[0].quote_ttl + 10)

    def test_each_desk_dies_before_each_of_its_writes(self):
        """Every atomic write of the desk wallet (between its files too) and every row of desk.db, of a whole purchase."""
        for i in range(self.N):
            with self.subTest(desk=i):
                fired = self.sweep_desk_writes(i)
                self.assertGreater(len(fired), 12)
                self.assertTrue({"write:state.json", "write:dossier.json", "write:keys.json"} <= set(fired), fired)
                self.assertTrue(any(f.startswith("sql:INSERT") for f in fired) and any(f.startswith("sql:UPDATE") for f in fired))

    def test_each_desk_dies_before_each_of_its_writes_and_the_quote_expires_before_it_is_back(self):
        for i in range(self.N):
            with self.subTest(desk=i):
                self.sweep_desk_writes(i, jump=self.w.desks[0].quote_ttl + 10)

    def test_a_desk_dies_at_the_same_point_on_the_retry_too(self):
        """It comes back, dies at the same point again on the resumed purchase, comes back again."""
        for point in PAID_POINTS:
            with self.subTest(point=point):
                b = self.buyer()
                income0 = self.incomes()
                for flags in ((), ("--resume",)):
                    crash = DeskCrash(self.w, 0, point)
                    with crash:
                        b.run(self.COUNT, *flags)
                    self.w.kill_desk(0)
                    self.w.restart_desk(0)
                self.finish(b)
                self.assert_consistent(b, f"desk 0 died twice at {point}", income0)


class RandomWalk(SweepCase):
    """Many faults in a row, from a seed: every run of the buyer may die at a random event, a desk at a random
    point (and is rebuilt from its files), the clock may jump; whatever happens, a fault-free resume ends consistent."""

    def walk(self, seed: int, rounds: int = 25):
        r = random.Random(seed)
        self.w = MultiDeskWorld(self, self.N, **self.DESK_KW)   # a fresh world: the funds and the desks' books are the walk's own
        b = self.buyer()
        income0 = self.incomes()
        log = []
        for _ in range(rounds):
            ev = Events(r.randint(1, 45) if r.random() < 0.7 else None)
            armed = DeskCrash(self.w, r.randrange(self.N), r.choice(PAID_POINTS)) if r.random() < 0.5 else None
            flags = r.choice([(), ("--resume",), ("--top-up",), ("--resume",)])
            log.append((ev.crash_at, armed and (armed.point, self.w.desks.index(armed.desk)), flags))
            with contextlib.ExitStack() as stack:
                if armed is not None:
                    stack.enter_context(armed)
                try:
                    b.run(self.COUNT, *flags, events=ev)
                except Crash:
                    pass
            if armed is not None and armed.fired:
                i = self.w.desks.index(armed.desk)
                self.w.kill_desk(i)
                self.w.restart_desk(i)
            if r.random() < 0.3:
                self.w.clock.advance(r.choice([30, 400, 1000, 4000]))
            if not self.unfinished(b) and sum(b.held()) >= self.COUNT * self.N and r.random() < 0.5:
                break
        self.resume(b)
        rc, out = b.run(self.COUNT, "--top-up")
        self.assertEqual(rc, 0, out)
        self.resume(b)
        self.assert_consistent(b, f"walk {seed}: {log}", income0)

    def test_random_walks(self):
        for seed in range(int(os.environ.get("SIGIL_SWEEP_WALKS", "25"))):
            with self.subTest(seed=seed):
                self.walk(seed)


class SeveralOrdersAtOneDeskSweep(SweepCase):
    """One desk, batches of 2, five stamps: three orders at the same desk paid by outputs of one transition."""

    N = 1
    COUNT = 5
    DESK_KW = {"max_batch": 2}

    def test_every_buyer_event_of_a_whole_run(self):
        fired = self.sweep_buyer()
        self.assertGreater(len(fired), 40)

    def test_the_desk_dies_at_each_point(self):
        for point in PAID_POINTS:
            with self.subTest(point=point):
                self.desk_dies(0, point)

    def test_every_request_is_lost_once(self):
        self.sweep_lost_messages()


class SweepHasTeeth(SweepCase):
    """The sweep must fail for a buyer or a desk that loses a paid order or charges twice."""

    def test_a_buyer_that_forgets_its_payment_is_caught(self):
        """After a crash it treats every recorded payment as dead, so it pays the order a second time."""
        with mock.patch.object(stampdesk_client.Buyer, "_payment_status", lambda self, tid: "dead"):
            with self.assertRaises(AssertionError):
                self.sweep_buyer()

    def test_a_desk_that_forgets_a_paid_order_after_a_crash_is_caught(self):
        def _recover(desk, row, now):   # the chaos mutant ``forgetpaid``: a paying row goes back to quoted
            desk.store.transition(row["purchase_id"], "quoted", now=now, frm=("paying",), blinded=None, blinded_hash=None)
            return desk.store.get(row["purchase_id"])
        with mock.patch.object(desk_mod.Desk, "_recover", _recover):
            with self.assertRaises(AssertionError):
                self.desk_dies(0, "after_receive_save")


if __name__ == "__main__":
    unittest.main()
