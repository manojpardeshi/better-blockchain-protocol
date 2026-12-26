"""The settle phase of ``--stamps`` keeps a user's wallet in stamps.

``--stamps`` seeds 25 and 32 of the soak ended with ``pledge-unsettled`` and ``final-payment-failed`` and every
wallet's ``stamps_left`` at 0 for every desk member: the wallet's recovery re-seals each pending payment on every
pass and each request to a member costs one stamp, so a pool given once at the heal (``RECOVERY_POOL`` = 64) is
gone after a few passes over several pending payments. A user would buy more; the harness now does so between the
passes (``StampsMode.settle_tick``). Nothing about the invariants changed: a wallet with stamps that cannot settle
is still reported.
"""

import time
import unittest

from sigil.charter import quorum
from tests.integration.chaos.mode_stamps import LOW
from tests.integration.chaos.test_chaos import ChaosCase


class SettleKeepsStamps(ChaosCase):
    def run_(self):
        return self.scenario(stamps=True, manual=True, kinds="mixed")

    def pools(self, run, w):
        m = run.modes[0]
        return [len(w.stamps.get(x.pk, ())) for x in w.network.all_witnesses(m.S) if x.stamps is not None]

    def test_a_wallet_that_ran_dry_is_topped_up_between_passes(self):
        run = self.run_()
        m = run.modes[0]
        w = run.wallets["alice"]
        w.stamps.clear()                      # every pool spent by recovery passes
        self.assertEqual(max(self.pools(run, w)), 0)
        m.settle_tick()
        self.assertGreaterEqual(min(self.pools(run, w)), LOW)
        self.assertGreaterEqual(m.stats.get("settle-topup", 0), 1)
        self.assertGreaterEqual(len(self.pools(run, w)), quorum(len(run.c.indices(m.S))) - 1)

    def test_a_wallet_with_stamps_buys_nothing(self):
        run = self.run_()
        m = run.modes[0]
        for w in run.wallets.values():
            self.assertGreaterEqual(min(self.pools(run, w)), LOW)   # the set-up bought them
        before = dict(m.stats)
        m.settle_tick()
        self.assertEqual(m.stats.get("settle-topup", 0), before.get("settle-topup", 0))
        self.assertEqual(m.stats.get("buy-paid", 0), before.get("buy-paid", 0))


if __name__ == "__main__":
    unittest.main()


class DeskArmedAtTheHeal(ChaosCase):
    """A desk armed with a crash point that it reaches only during the settle stayed dead through the settle.

    Lead from a ``--stamps`` seed 2 run: ``STAMPS-paid-order-lost`` + ``STAMPS-buyer-charged-wrongly`` +
    ``STAMPS-desk-income-mismatch`` on one desk. ``Run.heal`` restarts every dead process, but a desk restarted
    armed *before* the heal is alive then, and reaches its point when a buyer's resume runs in the settle; nothing
    restarts it (``restart_desk`` gives up once the mode's ``stop`` is set). The heal now restarts armed desks unarmed.
    """

    def armed_running_desk(self):
        run = self.scenario(stamps=True, manual=True, kinds="mixed")
        m, c = run.modes[0], run.c
        i = m.desks[0]
        c.kill(i)
        m.restart_desk(i, {"SIGIL_DESK_CRASH_AT": "after_paid"})
        self.assertTrue(c.alive(i))
        self.assertIn(i, m.armed)
        return run, m, i

    def settle_resume(self, run, m):
        m._buy(run.wallets["alice"], 2)
        for _ in range(3):
            for w in run.wallets.values():
                m._buy(w, 1, resume=True)

    def test_the_heal_disarms_a_running_armed_desk_and_the_order_finishes(self):
        run, m, i = self.armed_running_desk()
        run.heal()
        self.assertTrue(run.c.alive(i))
        self.assertNotIn(i, m.armed)
        self.assertGreaterEqual(m.stats.get("desk-disarmed", 0), 1)
        self.settle_resume(run, m)
        self.assertTrue(run.c.alive(i))
        run.check()
        self.assertEqual(run.violations, [])

    def test_mutation_without_it_the_desk_dies_in_the_settle_and_the_order_is_reported_lost(self):
        run, m, i = self.armed_running_desk()
        m.revive_desks = lambda: None                  # the harness as it was
        run.heal()
        # (the heal's own stamp top-up may already have reached the crash point: either way nothing restarts it)
        self.settle_resume(run, m)
        deadline = time.monotonic() + 30
        while run.c.alive(i) and time.monotonic() < deadline:
            time.sleep(0.2)
        self.assertFalse(run.c.alive(i))               # it reached its crash point during the settle
        self.settle_resume(run, m)
        run.check()
        self.assertIn("STAMPS-paid-order-lost", {v["kind"] for v in run.violations})


class KillAfterTheHeal(ChaosCase):
    """A kill a proxy hook delayed past the heal, and a desk found dead between settle passes."""

    def test_a_desk_kill_that_lands_after_the_heal_does_nothing(self):
        run = self.scenario(stamps=True, manual=True, kinds="mixed")
        m, i = run.modes[0], run.modes[0].desks[0]
        run.heal()
        m.kill_desk(i, 0.1)
        self.assertTrue(run.c.alive(i))

    def test_a_desk_found_dead_between_settle_passes_is_started_again(self):
        run = self.scenario(stamps=True, manual=True, kinds="mixed")
        m, i = run.modes[0], run.modes[0].desks[0]
        run.heal()
        run.c.kill(i)
        self.assertFalse(run.c.alive(i))
        m.settle_tick()
        self.assertTrue(run.c.alive(i))
        self.assertGreaterEqual(m.stats.get("desk-revived", 0), 1)
