"""Stamp accounting while a wallet recovers pending payments (docs/design/PAID_STAMPS.md section 16).

A witness that requires stamps burns the one a request carries on arrival, whatever it answers; a request that
never got there loses the stamp for nothing. With many pending payments and a flaky member a recovery pass used
to spend a stamp per payment per member, silently, until the pool was empty.
"""

import unittest

from sigil import Network, SealFailed, Wallet
from sigil.server import Unreachable


class World:
    def __init__(self, stamps=30, pending=6, flaky=2):
        self.net = Network()
        self.X = self.net.create_constellation("s", 4, stamps=True, stamp_bits=1024)
        self.ws = self.net.all_witnesses(self.X)
        self.a, self.b = Wallet("a", self.net, self.X), Wallet("b", self.net, self.X)
        self.coins = [self.a.issue(f"C{i}", 100) for i in range(pending)]
        self.a.buy_stamps(self.X, stamps)
        self.flaky = self.ws[4 - flaky:]
        self.calls = {w.pk: 0 for w in self.ws}
        self.spend = {w.pk: w.spend for w in self.ws}
        self.pend()

    def fail(self, cause=None):
        for w in self.flaky:
            def spend(req, w=w):
                self.calls[w.pk] += 1
                raise Unreachable("down") from cause
            w.spend = spend

    def pend(self):
        """Every payment fails to seal (the flaky members are down) and stays pending."""
        self.fail()
        for c in self.coins:
            refs, outs = self.a.payment_outputs_many(c, [(self.b.address(), 10)])
            try:
                self.a.transact(refs, outs)
            except SealFailed:
                continue
            raise AssertionError("the payment was sealed")
        for k in self.calls:
            self.calls[k] = 0
        self.net.clock.advance(10_000)

    def left(self, w):
        return len(self.a.stamps[w.pk])


class RecoveryStamps(unittest.TestCase):
    def test_a_member_known_unreachable_in_the_pass_is_not_asked_for_every_payment(self):
        w = World()
        self.assertEqual(len(w.a.pending), 6)
        before = w.left(w.flaky[0])
        w.a.release_expired_pledges()
        asked = w.calls[w.flaky[0].pk]
        self.assertLess(asked, 6, "every pending payment spent a stamp on a member known to be down")
        self.assertEqual(before - w.left(w.flaky[0]), asked)

    def test_the_backoff_is_bounded_and_ends_with_the_pass(self):
        w = World()
        w.a.release_expired_pledges()
        first = w.calls[w.flaky[0].pk]
        self.assertGreaterEqual(first, 1)
        w.a.release_expired_pledges()                      # a later pass asks again: the member may be back
        self.assertGreater(w.calls[w.flaky[0].pk], first)

    def test_a_refused_connection_costs_no_stamp(self):
        w = World()
        w.fail(ConnectionRefusedError())
        before = {x.pk: w.left(x) for x in w.flaky}
        w.a.release_expired_pledges()
        self.assertGreaterEqual(w.calls[w.flaky[0].pk], 1)
        self.assertEqual({x.pk: w.left(x) for x in w.flaky}, before)

    def test_a_timeout_loses_the_stamp_because_the_request_may_have_arrived(self):
        w = World()
        w.fail(TimeoutError())
        before = w.left(w.flaky[0])
        w.a.release_expired_pledges()
        self.assertLess(w.left(w.flaky[0]), before)

    def test_a_refused_stamp_cannot_be_used_twice_at_an_honest_witness(self):
        """What the witness redeemed stays redeemed whatever the client keeps: reuse is only of a stamp it never saw."""
        net = Network()
        cid = net.create_constellation("s", 4, stamps=True, stamp_bits=1024)
        alice = Wallet("a", net, cid)
        alice.buy_stamps(cid, 1)
        wit = net.all_witnesses(cid)[0]
        stamp = alice.stamps[wit.pk][-1]
        self.assertTrue(wit.stamps.redeem(dict(stamp)))
        self.assertFalse(wit.stamps.redeem(dict(stamp)))

    def test_an_exhausted_pool_is_reported_not_silent(self):
        w = World(stamps=3, pending=6)
        w.fail(TimeoutError())
        w.a.release_expired_pledges()
        w.a.release_expired_pledges()
        alerts = w.a.stamp_alerts
        self.assertEqual(alerts[w.flaky[0].pk]["state"], "exhausted", alerts)
        self.assertIn("recovery", alerts[w.flaky[0].pk]["message"])

    def test_a_low_pool_is_reported(self):
        w = World(stamps=4, pending=3)
        w.fail(TimeoutError())
        w.a.release_expired_pledges()
        self.assertIn(w.a.stamp_alerts[w.flaky[0].pk]["state"], ("low", "exhausted"))

    def test_buying_stamps_clears_the_alert(self):
        w = World(stamps=2, pending=3)
        w.fail(TimeoutError())
        w.a.release_expired_pledges()
        self.assertTrue(w.a.stamp_alerts)
        w.a.buy_stamps(w.X, 20)
        self.assertEqual(w.a.stamp_alerts, {})


if __name__ == "__main__":
    unittest.main()
