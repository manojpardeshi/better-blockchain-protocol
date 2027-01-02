"""One payment, many desks (docs/design/PAID_STAMPS.md section 9 and "Multi-desk purchases").

A buyer that needs stamps from every witness of a constellation pays all the desks with ONE transition with one
output per desk. These tests run the buyer (``sigil.stampdesk_client``) against real desk servers in front of
real witness servers, and drive the partial-failure states that one payment for many desks creates.
"""

import json
import os
import shutil
import tempfile
import unittest
from unittest import mock

from sigil import model, wallet_store
from sigil.desk import Conflicted, Refused
from sigil.server import Unreachable
from sigil.stampdesk_client import DeskClient, buy_stamps
from sigil.wallet import Wallet as WalletClass
from tests.desk_support import MultiDeskWorld, blinded_batch, unblind_all


def hexes(blinded):
    return [format(b, "x") for b in blinded]


class Crash(BaseException):
    """The buyer's process dies here (nothing after it runs, nothing is cleaned up)."""


class MultiDeskCase(unittest.TestCase):
    N = 3
    PRICES = None

    def setUp(self):
        self.w = MultiDeskWorld(self, self.N, prices=self.PRICES)
        self.bob = self.w.buyer()
        self.saves = 0

    def save(self):
        self.saves += 1

    def buy(self, count, wallet=None, save=None, **kw):
        return buy_stamps(wallet or self.bob, save or self.save, self.w.S, count, **kw)

    def held(self, wallet=None):
        w = wallet or self.bob
        return [len(w.stamps.get(x.pk, [])) for x in self.w.witnesses]

    def desk_url(self, i):
        return self.w.advert(i)["url"]

    def on_call(self, hook):
        """Patch ``DeskClient.call`` so ``hook(client_url, method, body)`` runs before every request."""
        real = DeskClient.call

        def call(client, method, body):
            hook(client.url, method, body)
            return real(client, method, body)
        return mock.patch.object(DeskClient, "call", call)


class OnePaymentTests(MultiDeskCase):
    def test_all_desks_are_paid_with_one_transition(self):
        seals = []
        real_seal = WalletClass.seal
        with mock.patch.object(WalletClass, "seal", lambda s, *a, **k: (seals.append(1), real_seal(s, *a, **k))[1]):
            out = self.buy(4)
        self.assertEqual(out["errors"], [])
        self.assertEqual(len(seals), 1, "one quorum round for all the desks")
        self.assertEqual(len(out["payments"]), 1)
        (p,) = out["payments"]
        self.assertEqual((p["outputs"], p["amount"]), (3, 3 * 4 * 5))
        self.assertEqual(sorted(p["witnesses"]), sorted(x.pk for x in self.w.witnesses))
        self.assertEqual({o["payment_tid"] for o in out["orders"]}, {p["tid"]})
        self.assertEqual(self.held(), [4, 4, 4])
        self.assertEqual(out["spent"], {self.w.asset: 60})
        self.assertEqual(self.bob.balance(self.w.asset), 940)
        self.assertEqual([self.w.desk_balance(i) for i in range(3)], [20, 20, 20])
        for i, witness in enumerate(self.w.witnesses):
            for s in self.bob.stamps[witness.pk]:
                self.assertTrue(witness.stamps.redeem(s))
        self.assertTrue(all(o["state"] == "done" for o in self.bob.stamp_orders.values()))
        self.assertEqual((self.bob.completed, self.bob.outgoing_payments), ([], set()))

    def test_prices_may_differ_per_desk(self):
        self.w.prices = [5, 7, 9]
        for i, p in enumerate((5, 7, 9)):
            self.w.desks[i].price = p
            self.w.wsrv[i].desk = self.w.advert(i)
        out = self.buy(2)
        self.assertEqual(out["errors"], [])
        self.assertEqual([self.w.desk_balance(i) for i in range(3)], [10, 14, 18])
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 42)
        self.assertEqual(out["payments"][0]["outputs"], 3)

    def test_large_batches_become_several_orders_in_the_same_payment(self):
        w = MultiDeskWorld(self, 2, max_batch=2)
        bob = w.buyer()
        out = buy_stamps(bob, self.save, w.S, 5)
        self.assertEqual(out["errors"], [])
        self.assertEqual([len(bob.stamps[x.pk]) for x in w.witnesses], [5, 5])
        self.assertEqual(len(out["payments"]), 1)
        self.assertEqual(out["payments"][0]["outputs"], 6)   # 2 desks x batches of 2, 2 and 1

    def test_the_n_equals_one_case_is_the_same_code(self):
        w = MultiDeskWorld(self, 1)
        bob = w.buyer()
        out = buy_stamps(bob, self.save, w.S, 3)
        self.assertEqual((out["errors"], len(out["payments"]), out["payments"][0]["outputs"]), ([], 1, 1))
        self.assertEqual(len(bob.stamps[w.witnesses[0].pk]), 3)

    def test_the_whole_payment_dossier_is_shown_to_every_desk_but_each_desk_gets_its_own_output(self):
        seen = {}

        def spy(url, method, body):
            if method == "purchase":
                seen[url] = body["payment"]
        with self.on_call(spy):
            out = self.buy(1)
        self.assertEqual(out["errors"], [])
        self.assertEqual(len(seen), 3)
        tids = {p["refs"][0]["tx"] for p in seen.values()}
        self.assertEqual(len(tids), 1, "the same transition")
        self.assertEqual(sorted(p["refs"][0]["i"] for p in seen.values()), [0, 1, 2])
        self.assertTrue(all(len(p["refs"]) == 1 for p in seen.values()))


class QuoteFailureTests(MultiDeskCase):
    def test_a_desk_that_is_down_at_quote_time_is_left_out_and_nothing_is_lost(self):
        self.w.kill_desk(2)
        out = self.buy(2)
        self.assertEqual(self.held(), [2, 2, 0])
        self.assertEqual(out["payments"][0]["outputs"], 2)
        self.assertEqual(self.bob.balance(self.w.asset), 980)
        self.assertEqual({e["witness"] for e in out["errors"]}, {self.w.witnesses[2].pk})
        self.assertTrue(all(e["paid"] is False for e in out["errors"]))
        self.w.restart_desk(2)
        out = self.buy(2, top_up=True)    # only the missing desk is bought from
        self.assertEqual((out["errors"], self.held()), ([], [2, 2, 2]))
        self.assertEqual(len(out["payments"]), 1)
        self.assertEqual(out["payments"][0]["outputs"], 1)
        self.assertEqual(self.bob.balance(self.w.asset), 970)

    def test_a_desk_that_quotes_another_price_than_advertised_is_not_paid(self):
        real = DeskClient.call
        greedy = self.desk_url(1)

        def call(client, method, body):
            q = real(client, method, body)
            return dict(q, amount=q["amount"] * 2) if method == "quote" and client.url == greedy else q
        with mock.patch.object(DeskClient, "call", call):
            out = self.buy(2)
        self.assertEqual(self.held(), [2, 0, 2])
        self.assertEqual(self.bob.balance(self.w.asset), 980)
        self.assertIn("quote does not match", next(e["error"] for e in out["errors"]
                                                 if e["witness"] == self.w.witnesses[1].pk))
        self.assertEqual(out["payments"][0]["outputs"], 2)

    def test_a_quote_about_to_expire_is_left_out_of_the_payment(self):
        """Quotes with different expiry: the payment is made only for those with time left."""
        self.w.desks[1].quote_ttl = 30            # under the buyer's margin
        out = self.buy(1)
        self.assertEqual(self.held(), [1, 0, 1])
        self.assertEqual(out["payments"][0]["outputs"], 2)
        self.assertEqual(self.bob.balance(self.w.asset), 990)
        self.assertIn("expir", next(e["error"] for e in out["errors"] if e["witness"] == self.w.witnesses[1].pk))
        self.assertTrue(all(o["quote"]["expires"] > 0 for o in self.bob.stamp_orders.values() if "quote" in o and o["quote"]))

    def test_without_funds_nothing_is_paid_and_every_desk_is_told(self):
        poor = self.w.buyer("poor", funds=10)
        out = self.buy(4, wallet=poor)
        self.assertEqual(self.held(poor), [0, 0, 0])
        self.assertEqual(poor.balance(self.w.asset), 10)
        self.assertEqual(len(out["errors"]), 3)
        self.assertEqual(out["payments"], [])
        self.assertEqual(poor.stamp_orders, {})

    def test_max_price_applies_to_each_desk(self):
        out = self.buy(4, max_price=19)
        self.assertEqual((self.held(), out["payments"]), ([0, 0, 0], []))
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        out = self.buy(4, max_price=20)
        self.assertEqual((out["errors"], self.held()), ([], [4, 4, 4]))


class PartialDeliveryTests(MultiDeskCase):
    """The payment is final; some desks do not deliver. Each desk's order is resumable on its own."""

    def fail_purchase_at(self, i, times=1):
        left = [times]
        url = self.desk_url(i)

        def hook(u, method, body):
            if method == "purchase" and u == url and left[0] > 0:
                left[0] -= 1
                raise Unreachable("desk is down")
        return self.on_call(hook)

    def test_one_desk_does_not_answer_and_resumes_alone_without_a_second_payment(self):
        with self.fail_purchase_at(1):
            out = self.buy(3)
        self.assertEqual(self.held(), [3, 0, 3])
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 45, "all three desks were paid, once")
        (err,) = out["errors"]
        self.assertEqual((err["witness"], err["paid"], err["retryable"]), (self.w.witnesses[1].pk, True, True))
        # The payment's history stays until the last desk has delivered: it is shown to the one that is left.
        (tid,) = {o["payment_tid"] for o in self.bob.stamp_orders.values()}
        self.assertIn(tid, self.bob.completed)
        self.assertIn(tid, self.bob.dossier.transitions)
        again = self.buy(3, resume_only=True)
        self.assertEqual((again["errors"], self.held()), ([], [3, 3, 3]))
        self.assertEqual(again["payments"], [], "nothing was paid again")
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 45)
        self.assertEqual([self.w.desk_balance(i) for i in range(3)], [15, 15, 15])
        self.assertEqual((self.bob.completed, self.bob.outgoing_payments), ([], set()))

    def test_a_run_without_resume_counts_the_unfinished_order_and_does_not_pay_that_desk_again(self):
        with self.fail_purchase_at(1):
            self.buy(3)
        out = self.buy(3)     # not --resume: desk 1's unfinished order counts toward its 3; the others sell 3 more
        self.assertEqual(out["errors"], [])
        self.assertEqual(self.held(), [6, 3, 6])
        self.assertEqual(out["payments"][0]["outputs"], 2)
        self.assertEqual(self.w.desk_balance(1), 15, "the desk that was paid once is paid once")

    def test_a_desk_that_is_killed_and_restarted_mid_purchase_delivers_the_same_signatures(self):
        killed = []

        def hook(url, method, body):
            if method == "purchase" and url == self.desk_url(1) and not killed:
                killed.append(1)
                self.w.kill_desk(1)
        with self.on_call(hook):
            out = self.buy(2)
        self.assertEqual(self.held(), [2, 0, 2])
        self.assertTrue(out["errors"])
        self.w.restart_desk(1)
        out = self.buy(2, resume_only=True)
        self.assertEqual((out["errors"], self.held()), ([], [2, 2, 2]))
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 30)
        self.assertEqual(self.w.desk_balance(1), 10)

    def test_a_desk_that_took_the_payment_and_cannot_reach_its_witness_signs_once_the_witness_is_back(self):
        """The desk has the money (state paid) when the witness is gone; the resumed purchase signs, once."""
        stopped = []

        def hook(url, method, body):
            if method == "purchase" and url == self.desk_url(1) and not stopped:
                stopped.append(1)
                self.w.wsrv[1].stop()   # the witness of desk 1 goes down: the desk takes the payment, cannot sign
        with self.on_call(hook):
            out = self.buy(2)
        self.assertEqual(self.held(), [2, 0, 2])
        err = next(e for e in out["errors"] if e["witness"] == self.w.witnesses[1].pk)
        self.assertEqual((err["status"], err["retryable"]), (503, True))
        self.assertEqual(self.w.desk_balance(1), 10, "the desk holds the payment")
        from sigil.server import WitnessServer
        from tests.desk_support import ADMIN, TOKEN
        port = self.w.wsrv[1].httpd.server_address[1]
        srv = WitnessServer(self.w.witnesses[1], port=port, stamp_token=TOKEN, admin_token=ADMIN,
                            desk=self.w.advert(1)).start()
        self.addCleanup(srv.stop)
        out = self.buy(2, resume_only=True)
        self.assertEqual((out["errors"], self.held()), ([], [2, 2, 2]))
        self.assertEqual(self.w.desk_balance(1), 10)
        self.assertEqual(self.bob.balance(self.w.asset), 970)

    def test_a_quote_that_expired_before_the_desk_saw_the_payment_is_honoured_within_the_grace_period(self):
        killed = []

        def hook(url, method, body):
            if method == "purchase" and url == self.desk_url(2) and not killed:
                killed.append(1)
                self.w.kill_desk(2)
        with self.on_call(hook):
            self.buy(1)
        self.w.clock.advance(self.w.desks[0].quote_ttl + 3600)       # well past the quote, inside the grace period
        self.w.restart_desk(2)
        out = self.buy(1, resume_only=True)
        self.assertEqual((out["errors"], self.held()), ([], [1, 1, 1]))
        self.assertEqual(self.w.desk_balance(2), 5)

    def test_a_payment_shown_after_the_grace_period_is_refused_loudly_and_the_order_is_kept(self):
        killed = []

        def hook(url, method, body):
            if method == "purchase" and url == self.desk_url(2) and not killed:
                killed.append(1)
                self.w.kill_desk(2)
        with self.on_call(hook):
            self.buy(1)
        d = self.w.desks[0]
        self.w.clock.advance(d.quote_ttl + d.pay_grace + 1)
        self.w.restart_desk(2)
        out = self.buy(1, resume_only=True)
        (err,) = out["errors"]
        self.assertEqual((err["status"], err["paid"], err.get("stuck")), (403, True, True))
        self.assertIn("quote expired", err["error"])
        self.assertEqual(self.held(), [1, 1, 0])
        # The record keeps the order (with its payment) so the operator can be shown it.
        (order,) = [o for o in self.bob.stamp_orders.values() if o.get("state") != "done"]
        self.assertEqual(order["witness"], self.w.witnesses[2].pk)
        self.assertIsNotNone(order["payment_tid"])
        self.assertIn(order["payment_tid"], self.bob.completed)

    def test_a_desk_that_changes_its_price_after_quoting_still_honours_the_quote(self):
        with self.fail_purchase_at(1):
            self.buy(2)
        self.w.desks[1].price = 500
        self.w.prices[1] = 500
        self.w.wsrv[1].desk = self.w.advert(1)       # the desk and its witness now advertise 500 a stamp
        out = self.buy(2, resume_only=True)
        self.assertEqual((out["errors"], self.held()), ([], [2, 2, 2]))
        self.assertEqual(self.w.desk_balance(1), 10, "the quoted price, not the new one")
        self.assertEqual(self.bob.balance(self.w.asset), 970)

    def test_the_hand_out_of_completed_payments_leaves_a_payment_a_desk_still_needs(self):
        from sigil import cli
        with self.fail_purchase_at(0):
            self.buy(1)
        (tid,) = {o["payment_tid"] for o in self.bob.stamp_orders.values() if o.get("state") != "done"}
        args = mock.Mock(out=os.path.join(tempfile.mkdtemp(), "pay"), wallet="unused")
        self.addCleanup(shutil.rmtree, os.path.dirname(args.out), True)
        with mock.patch.object(cli.wallet_store, "save"):
            handed = cli._hand_out_completed(self.bob, args)
        self.assertEqual(handed, [])
        self.assertIn(tid, self.bob.completed)


class DurabilityTests(MultiDeskCase):
    """The buyer's process dies at each step: the wallet on disk resumes, and never pays twice."""

    def setUp(self):
        super().setUp()
        self.dir = tempfile.mkdtemp(prefix="sigil-buyer-")
        self.addCleanup(shutil.rmtree, self.dir, True)
        self.saved = []
        wallet_store.save(self.bob, self.dir)
        self.disk_save = lambda: wallet_store.save(self.bob, self.dir)

    def reload(self):
        w = wallet_store.load(self.dir, self.bob.network)
        w.clock = self.w.clock
        return w

    def test_crash_after_sealing_before_any_desk_is_contacted(self):
        def hook(url, method, body):
            if method == "purchase":
                raise Crash()
        with self.on_call(hook), self.assertRaises(Crash):
            self.buy(2, save=self.disk_save)
        bob = self.reload()
        self.assertEqual(bob.balance(self.w.asset), 1000 - 30, "the payment is final and recorded")
        out = self.buy(2, wallet=bob, save=lambda: wallet_store.save(bob, self.dir))
        self.assertEqual((out["errors"], out["payments"]), ([], []))
        self.assertEqual(self.held(bob), [2, 2, 2])
        self.assertEqual(bob.balance(self.w.asset), 970)
        self.assertEqual([self.w.desk_balance(i) for i in range(3)], [10, 10, 10])

    def test_crash_after_the_witnesses_bound_the_payment_before_it_was_finalised(self):
        real = WalletClass.seal

        def seal_then_die(self_, *a, **k):
            real(self_, *a, **k)
            raise Crash()
        with mock.patch.object(WalletClass, "seal", seal_then_die), self.assertRaises(Crash):
            self.buy(2, save=self.disk_save)
        bob = self.reload()
        orders = [o for o in bob.stamp_orders.values()]
        self.assertTrue(orders and all(o["payment_tid"] for o in orders), "the intent was recorded before sealing")
        out = self.buy(2, wallet=bob, save=lambda: wallet_store.save(bob, self.dir))
        self.assertEqual(out["errors"], [], out)
        self.assertEqual(self.held(bob), [2, 2, 2])
        self.assertEqual(bob.balance(self.w.asset), 970, "paid once")
        self.assertEqual([self.w.desk_balance(i) for i in range(3)], [10, 10, 10])

    def test_crash_after_the_first_desk_delivered(self):
        calls = []

        def hook(url, method, body):
            if method == "purchase":
                calls.append(url)
                if len(calls) == 2:
                    raise Crash()
        with self.on_call(hook), self.assertRaises(Crash):
            self.buy(2, save=self.disk_save)
        bob = self.reload()
        out = self.buy(2, wallet=bob, save=lambda: wallet_store.save(bob, self.dir), resume_only=True)
        self.assertEqual((out["errors"], self.held(bob)), ([], [2, 2, 2]))
        self.assertEqual(bob.balance(self.w.asset), 970)

    def test_crash_while_the_quotes_are_being_collected_pays_nothing(self):
        calls = []

        def hook(url, method, body):
            if method == "quote":
                calls.append(url)
                if len(calls) == 2:
                    raise Crash()
        with self.on_call(hook), self.assertRaises(Crash):
            self.buy(2, save=self.disk_save)
        bob = self.reload()
        self.assertEqual(bob.balance(self.w.asset), 1000)
        out = self.buy(2, wallet=bob, save=lambda: wallet_store.save(bob, self.dir))
        self.assertEqual((out["errors"], self.held(bob)), ([], [2, 2, 2]))
        self.assertEqual(bob.balance(self.w.asset), 970)
        self.assertEqual(len(out["payments"]), 1)


class DeskSideTests(MultiDeskCase):
    """What each desk does with a payment that pays others too."""

    def payment_for(self, quotes):
        """One transition paying ``quotes`` (desk index -> quote, with optional amount override)."""
        pays = [(q["address"], amount if amount is not None else q["amount"]) for q, amount in quotes]
        refs, outputs = self.w.alice.payment_outputs_many(self.w.asset, pays)
        tid = self.w.alice.transact(refs, outputs)
        return tid, json.loads(self.w.alice.dossier.ancestry([tid]).to_json())

    def quotes(self, count=2):
        return [self.w.desks[i].quote(self.w.new_id(), count) for i in range(3)]

    def test_each_desk_takes_only_its_own_output_whatever_refs_it_is_shown(self):
        qs = self.quotes()
        tid, dossier = self.payment_for([(q, None) for q in qs])
        all_refs = [model.ref(tid, i) for i in range(3)]
        for i, q in enumerate(qs):
            serials, rs, b = blinded_batch(self.w.desks[i].witness.stamps.public, 2)
            reply = self.w.desks[i].purchase(q["purchase_id"], {"dossier": dossier, "refs": all_refs}, hexes(b))
            unblind_all(self.w.desks[i].witness.stamps.public, serials, rs, reply["signatures"])
            self.assertEqual(self.w.desk_balance(i), 10, "each desk took one output of 10")
            held = [h["ref"] for h in self.w.wallets[i].holdings.values()]
            self.assertEqual(held, [model.ref(tid, i)])

    def test_one_invalid_output_in_an_otherwise_valid_payment_fails_only_its_desk(self):
        qs = self.quotes()
        tid, dossier = self.payment_for([(qs[0], None), (qs[1], qs[1]["amount"] - 1), (qs[2], None)])
        for i, q in enumerate(qs):
            _, _, b = blinded_batch(self.w.desks[i].witness.stamps.public, 2)
            payment = {"dossier": dossier, "refs": [model.ref(tid, i)]}
            if i == 1:
                with self.assertRaises(Refused) as e:
                    self.w.desks[i].purchase(q["purchase_id"], payment, hexes(b))
                self.assertIn("does not match the quote", str(e.exception))
                self.assertEqual(self.w.wallets[1].holdings, {}, "nothing was taken")
            else:
                self.assertEqual(len(self.w.desks[i].purchase(q["purchase_id"], payment, hexes(b))["signatures"]), 2)
        # The short output stays at desk 1's address; its quote is still unpaid and can be paid correctly.
        self.assertEqual(self.w.desks[1].store.get(qs[1]["purchase_id"])["state"], "quoted")

    def test_an_output_cannot_pay_two_orders(self):
        a = self.w.desks[0].quote(self.w.new_id(), 2)
        b = self.w.desks[0].quote(self.w.new_id(), 2)
        tid, dossier = self.payment_for([(a, None)])
        _, _, blinded = blinded_batch(self.w.desks[0].witness.stamps.public, 2)
        for q in (b, a):   # first presented under the wrong order, then under its own
            payment = {"dossier": dossier, "refs": [model.ref(tid, 0)]}
            if q is b:
                with self.assertRaises(Refused) as e:
                    self.w.desks[0].purchase(q["purchase_id"], payment, hexes(blinded))
                self.assertIn("not addressed to this quote", str(e.exception))
                self.assertEqual(self.w.wallets[0].holdings, {})
            else:
                self.assertEqual(len(self.w.desks[0].purchase(q["purchase_id"], payment, hexes(blinded))["signatures"]), 2)
        self.assertEqual(self.w.desks[0].store.get(b["purchase_id"])["state"], "quoted")

    def test_an_output_for_another_desk_buys_nothing_here(self):
        qs = self.quotes()
        tid, dossier = self.payment_for([(q, None) for q in qs])
        _, _, b = blinded_batch(self.w.desks[0].witness.stamps.public, 2)
        for other in (1, 2):
            with self.assertRaises(Refused):
                self.w.desks[0].purchase(qs[0]["purchase_id"], {"dossier": dossier, "refs": [model.ref(tid, other)]},
                                         hexes(b))
        self.assertEqual(self.w.wallets[0].holdings, {})

    def test_the_same_payment_replayed_to_the_same_desk_returns_the_same_stamps(self):
        qs = self.quotes()
        tid, dossier = self.payment_for([(q, None) for q in qs])
        _, _, b = blinded_batch(self.w.desks[1].witness.stamps.public, 2)
        payment = {"dossier": dossier, "refs": [model.ref(tid, 1)]}
        first = self.w.desks[1].purchase(qs[1]["purchase_id"], payment, hexes(b))
        again = self.w.desks[1].purchase(qs[1]["purchase_id"], payment, hexes(b))
        self.assertEqual(first, again)
        self.assertEqual(self.w.desk_balance(1), 10, "one charge")
        # Fresh blinded values under the same payment would be fresh stamps for one price: refused.
        _, _, fresh = blinded_batch(self.w.desks[1].witness.stamps.public, 2)
        with self.assertRaises(Conflicted):
            self.w.desks[1].purchase(qs[1]["purchase_id"], payment, hexes(fresh))
        self.assertEqual(self.w.witnesses[1].stamps.public, self.w.desks[1].witness.stamps.public)

    def test_the_same_payment_replayed_before_delivery_completes_never_signs_fresh_values(self):
        """State ``paid`` (the witness was down): another blinded list is refused, the original one is signed."""
        qs = self.quotes()
        tid, dossier = self.payment_for([(q, None) for q in qs])
        payment = {"dossier": dossier, "refs": [model.ref(tid, 0)]}
        _, _, b = blinded_batch(self.w.desks[0].witness.stamps.public, 2)
        _, _, fresh = blinded_batch(self.w.desks[0].witness.stamps.public, 2)
        self.w.wsrv[0].stop()
        from sigil.desk import Unavailable
        with self.assertRaises(Unavailable):
            self.w.desks[0].purchase(qs[0]["purchase_id"], payment, hexes(b))
        with self.assertRaises(Conflicted):
            self.w.desks[0].purchase(qs[0]["purchase_id"], payment, hexes(fresh))

    def test_a_payment_with_more_outputs_than_the_limit_is_refused_cheaply(self):
        q = self.w.desks[0].quote(self.w.new_id(), 1)
        tid, dossier = self.payment_for([(q, None)])
        body = dossier["transitions"][tid]["body"]
        body["outputs"] = body["outputs"] * 300     # more outputs than the validator allows
        _, _, b = blinded_batch(self.w.desks[0].witness.stamps.public, 1)
        with self.assertRaises(Refused) as e:
            self.w.desks[0].purchase(q["purchase_id"], {"dossier": dossier, "refs": [model.ref(tid, 0)]}, hexes(b))
        self.assertIn("too large", str(e.exception))


class Desk0Info(MultiDeskCase):
    N = 1

    def test_info_advertises_the_payment_grace(self):
        self.assertEqual(self.w.desks[0].info()["pay_grace"], self.w.desks[0].pay_grace)


if __name__ == "__main__":
    unittest.main()
