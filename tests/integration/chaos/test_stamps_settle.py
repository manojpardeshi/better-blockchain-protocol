"""The settle phase of ``--stamps`` keeps a user's wallet in stamps.

``--stamps`` seeds 25 and 32 of the soak ended with ``pledge-unsettled`` and ``final-payment-failed`` and every
wallet's ``stamps_left`` at 0 for every desk member: the wallet's recovery re-seals each pending payment on every
pass and each request to a member costs one stamp, so a pool given once at the heal (``RECOVERY_POOL`` = 64) is
gone after a few passes over several pending payments. A user would buy more; the harness now does so between the
passes (``StampsMode.settle_tick``). Nothing about the invariants changed: a wallet with stamps that cannot settle
is still reported.
"""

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
