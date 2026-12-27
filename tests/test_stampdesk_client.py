"""Buying stamps through a desk: sigil.stampdesk_client against a real DeskServer and witness server."""

import copy
import unittest
from unittest import mock

from sigil import Wallet, wallet_store
from sigil.stampdesk_client import DeskClient, DeskRefusal, buy_stamps
from tests.desk_support import DeskWorld


class _Net:
    """The in-process network, except that the stamped constellation's witness is reached over HTTP."""

    def __init__(self, world):
        self._w = world

    def __getattr__(self, name):
        return getattr(self._w.sim, name)

    def all_witnesses(self, cid):
        if cid == self._w.S:
            return [self._w.remote_witness()]
        return self._w.sim.all_witnesses(cid)


class BuyerCase(unittest.TestCase):
    def setUp(self):
        self.w = DeskWorld(self, serve=True)
        self.bob = Wallet("bob", _Net(self.w), self.w.H, clock=self.w.clock)
        self.w.alice.pay(self.bob, self.w.asset, 1000)
        self.saves = 0

    def save(self):
        self.saves += 1

    def buy(self, count, **kw):
        return buy_stamps(self.bob, self.save, self.w.S, count, **kw)

    def bought(self):
        return len(self.bob.stamps.get(self.w.witness.pk, []))


class StarterOverPlainHttp(BuyerCase):
    """The starter allowance is authenticated by nothing but the connection, so it is not asked for over plain
    http off loopback (PAID_STAMPS 15.7). ``is_loopback`` is patched: the desk here listens on 127.0.0.1."""

    def starter(self, **kw):
        calls = []
        real = self.w.desk.starter

        def spy(blinded, client):
            calls.append(client)
            return real(blinded, client)
        with mock.patch.object(self.w.desk, "starter", spy), \
                mock.patch("sigil.stampdesk_client.is_loopback", return_value=False, create=True):
            return self.buy(3, starter=True, **kw), calls

    def test_nothing_is_sent_and_the_report_names_the_remedy(self):
        out, calls = self.starter()
        self.assertEqual(calls, [])
        self.assertEqual(self.bought(), 0)
        (error,) = out["errors"]
        self.assertIn("--allow-insecure-starter", error["error"])
        self.assertFalse(error["paid"])
        self.assertEqual(self.bob.stamp_orders, {}, "no order is left behind")

    def test_the_operator_of_the_wallet_can_allow_it(self):
        out, calls = self.starter(allow_insecure_starter=True)
        self.assertEqual((out["errors"], len(calls), self.bought()), ([], 1, 3))

    def test_paid_purchases_are_not_affected(self):
        with mock.patch("sigil.stampdesk_client.is_loopback", return_value=False, create=True):
            out = self.buy(2)
        self.assertEqual((out["errors"], self.bought()), ([], 2))


class StarterUrls(unittest.TestCase):
    def test_which_desk_urls_are_exposed(self):
        from sigil.stampdesk_client import cleartext_off_machine
        for url, exposed in (("http://127.0.0.1:7200", False), ("http://localhost:7200", False),
                             ("http://[::1]:7200", False), ("https://desk.example", False),
                             ("http://desk.example", True), ("HTTP://10.0.0.5:7200", True),
                             ("http://127.0.0.1.example.com", True), ("http://localhost@desk.example", True)):
            with self.subTest(url=url):
                self.assertIs(cleartext_off_machine(url), exposed)


class BuyTests(BuyerCase):
    def test_buys_and_the_stamps_redeem(self):
        out = self.buy(4)
        self.assertEqual(out["errors"], [])
        self.assertEqual(out["spent"], {self.w.asset: 20})
        self.assertEqual(self.bought(), 4)
        self.assertEqual(self.bob.balance(self.w.asset), 980)
        self.assertEqual(self.w.wallet.balance(self.w.asset), 20)
        for s in self.bob.stamps[self.w.witness.pk]:
            self.assertTrue(self.w.witness.stamps.redeem(s))
        self.assertTrue(all(o["state"] == "done" for o in self.bob.stamp_orders.values()))
        self.assertNotIn("rs", next(iter(self.bob.stamp_orders.values())), "a done order keeps only a summary")

    def test_orders_survive_a_wallet_save_and_load(self):
        self.buy(2)
        import tempfile
        d = tempfile.mkdtemp()
        self.addCleanup(__import__("shutil").rmtree, d, True)
        wallet_store.save(self.bob, d)
        again = wallet_store.load(d, self.w.sim)
        self.assertEqual(again.stamp_orders, self.bob.stamp_orders)
        self.assertEqual(again.stamps, self.bob.stamps)

    def test_max_price_refuses_before_paying(self):
        out = self.buy(4, max_price=19)
        self.assertEqual(self.bought(), 0)
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assertIn("max-price", out["errors"][0]["error"])

    def test_batches_above_max_batch_are_split(self):
        w = DeskWorld(self, serve=True, max_batch=2)
        bob = Wallet("bob", _Net(w), w.H, clock=w.clock)
        w.alice.pay(bob, w.asset, 1000)
        out = buy_stamps(bob, lambda: None, w.S, 5)
        self.assertEqual(len(bob.stamps[w.witness.pk]), 5)
        self.assertEqual(sorted(o["count"] for o in out["orders"]), [1, 2, 2])

    def test_no_desk_is_skipped(self):
        self.w.wsrv.desk = None
        out = self.buy(1)
        self.assertEqual(self.bought(), 0)
        self.assertEqual(out["skipped"][0]["reason"], "no stamp desk advertised")

    def test_a_desk_that_disagrees_with_its_witness_is_not_paid(self):
        for field, value in (("pk", "00" * 32), ("amount", 1)):
            with self.subTest(field):
                self.w.wsrv.desk = dict(self.w.advert, **{field: value})
                out = self.buy(1)
                self.assertEqual(self.bob.balance(self.w.asset), 1000)
                self.assertTrue(out["errors"])
        self.w.wsrv.desk = self.w.advert

    def test_price_above_the_advertised_one_is_refused(self):
        real = DeskClient.call

        def greedy(client, method, body):
            q = real(client, method, body)
            return dict(q, amount=q["amount"] * 2) if method == "quote" else q
        with mock.patch.object(DeskClient, "call", greedy):
            out = self.buy(2)
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assertIn("quote does not match", out["errors"][0]["error"])

    def test_invalid_signature_is_an_error_and_the_order_stays(self):
        real = DeskClient.call

        def bad(client, method, body):
            r = real(client, method, body)
            return dict(r, signatures=["1"] * len(r["signatures"])) if method == "purchase" else r
        with mock.patch.object(DeskClient, "call", bad):
            out = self.buy(2)
        self.assertEqual(self.bought(), 0)
        self.assertIn("invalid blind signature", out["errors"][0]["error"])
        self.assertTrue(out["errors"][0]["paid"])
        # The desk's answer is deterministic, so the next run delivers what was paid for.
        out = self.buy(2, resume_only=True)
        self.assertEqual((self.bought(), out["errors"]), (2, []))
        self.assertEqual(self.bob.balance(self.w.asset), 990, "paid once")

    def test_lost_purchase_reply_is_resumed_without_a_second_payment(self):
        real = DeskClient.call

        def lost(client, method, body):
            r = real(client, method, body)
            if method == "purchase":
                from sigil.server import Unreachable
                raise Unreachable("reply lost")
            return r
        with mock.patch.object(DeskClient, "call", lost):
            out = self.buy(3)
        self.assertEqual(self.bought(), 0)
        self.assertTrue(out["errors"][0]["retryable"])
        out = self.buy(3)           # without --resume: the unfinished order counts, nothing new is bought
        self.assertEqual((self.bought(), out["errors"]), (3, []))
        self.assertEqual(self.bob.balance(self.w.asset), 985)
        self.assertEqual(self.w.wallet.balance(self.w.asset), 15)

    def test_desk_down_before_quote_buys_nothing(self):
        self.w.server.stop()
        out = self.buy(1)
        self.assertEqual((self.bought(), self.bob.balance(self.w.asset)), (0, 1000))
        self.assertTrue(out["errors"])
        self.assertEqual(self.bob.stamp_orders, {})

    def test_exact_pays_with_a_coin_of_the_price(self):
        self.buy(2, exact=True)
        self.assertEqual(self.bought(), 2)
        self.assertEqual(self.bob.balance(self.w.asset), 990)

    def test_expired_quote_unpaid_is_dropped_on_resume(self):
        real = DeskClient.call

        def stop(client, method, body):
            r = real(client, method, body)
            if method == "quote":
                self.w.clock.advance(self.w.desk.quote_ttl + 1)
            return r
        with mock.patch.object(DeskClient, "call", stop):
            out = self.buy(1)
        self.assertIn("expired", out["errors"][0]["error"])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assertEqual(self.bob.stamp_orders, {})


class StarterTests(BuyerCase):
    def test_starter_gives_free_stamps_until_the_quota(self):
        out = self.buy(3, starter=True)
        self.assertEqual((self.bought(), out["spent"], out["errors"]), (3, {}, []))
        out = self.buy(1, starter=True)
        self.assertEqual(self.bought(), 3)
        self.assertEqual(out["errors"][0]["status"], 403)
        self.assertEqual(out["errors"][0]["retry_after"], 86_400)
        self.assertEqual(self.bob.balance(self.w.asset), 1000)

    def test_lost_starter_reply_drops_the_order_on_resume(self):
        real = DeskClient.call

        def lost(client, method, body):
            real(client, method, body)
            from sigil.server import Unreachable
            raise Unreachable("lost")
        with mock.patch.object(DeskClient, "call", lost):
            self.buy(2, starter=True)
        self.assertEqual(len(self.bob.stamp_orders), 1)
        out = self.buy(1, starter=True)      # the lost 2 are gone; 1 is left
        self.assertEqual((self.bought(), out["errors"]), (1, []))
        self.assertEqual(len(self.bob.stamp_orders), 1)


class RefusalTests(unittest.TestCase):
    def test_desk_refusal_carries_its_fields(self):
        w = DeskWorld(self, serve=True)
        c = DeskClient(w.public_url)
        with self.assertRaises(DeskRefusal) as e:
            c.call("quote", {"purchase_id": "x", "count": 1})
        self.assertEqual((e.exception.status, e.exception.kind), (400, "bad_request"))
        self.assertFalse(e.exception.retryable)
        self.assertEqual(copy.deepcopy(c.info())["pk"], w.key.pk)


if __name__ == "__main__":
    unittest.main()
