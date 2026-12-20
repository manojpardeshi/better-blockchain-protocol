"""Product defects found by the chaos harness, each as a failing test marked expected-failure.

Kept apart from the harness tests on purpose: these describe behaviour of ``sigil/`` that is wrong, not of the
harness. When the product is fixed the decorator is removed.
"""

import time
import unittest

from sigil.stampdesk_client import refund_stamps
from tests.integration.chaos.test_chaos import ChaosCase


class RefundAddress(ChaosCase):
    """``sigil.cli refund-stamps`` and ``stampdesk_client.refund_stamps`` give the refund no choice of home.

    The refund address is ``wallet.address(change_home)`` and ``refund_stamps`` builds its ``Buyer`` without a
    ``change_home`` (``buy-stamps`` has ``--change-home``, ``refund-stamps`` has no such option), so the address is
    at the wallet's own home. A desk takes payments, and so refunds them, only at constellations it trusts
    (``Desk._address``: "the refund address is at a constellation this desk does not trust", HTTP 400, not retryable).
    A buyer whose wallet home is any constellation the desk does not trust (it paid with a coin it holds at the
    desk's home, which is all a desk accepts) can therefore never be refunded, and no option lets it say where.
    Found while writing the ``--refunds`` chaos variant: its in-process buyers had to bypass ``refund_stamps``.
    """

    @unittest.expectedFailure
    def test_a_buyer_whose_wallet_home_the_desk_does_not_trust_can_still_be_refunded(self):
        run = self.scenario(stamps=True, refunds=True, manual=True, kinds="mixed")
        m, c = run.modes[0], run.c
        i = m.desks[0]
        c.kill(i)
        m.restart_desk(i, {"SIGIL_DESK_CRASH_AT": "after_paid"})
        w = run.wallets["alice"]
        self.assertNotIn(w.home, (m.D, m.S))          # alice's own home: a constellation the desk does not trust
        m._buy(w, 2)
        deadline = time.monotonic() + 30
        while c.alive(i) and time.monotonic() < deadline:
            time.sleep(0.2)
        m.restart_desk(i)
        self.assertTrue(any(o.get("state") == "paid" for o in w.stamp_orders.values()))
        out = refund_stamps(w, lambda: None, m.S, timeout=8.0)
        self.assertTrue(any(r["refunded"] for r in out["refunds"]), out["errors"])


if __name__ == "__main__":
    unittest.main()
