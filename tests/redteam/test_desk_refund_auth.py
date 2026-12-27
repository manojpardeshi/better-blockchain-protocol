"""Red team: a refund goes only where the buyer's own payment says it may (docs/design/PAID_STAMPS.md 15.6).

The attacker is on the path between a buyer and a plain-http desk: it reads every request, rewrites any of
them and sends its own. Before this change nothing authenticated the refund address. The payment's memo now
commits to a refund key of the buyer's per order, and the desk pays such an order's refund only on a request
that key signed.
"""

import json
import unittest
from unittest import mock

from sigil import Wallet, model
from sigil.desk import ORDERS_MEMO, PAY_GRACE, BadRequest, Conflicted, Refused, Unavailable
from sigil.encoding import digest
from sigil.stampdesk_client import DeskClient, buy_stamps, refund_stamps
from sigil.witness import Rejected
from tests.desk_support import MultiDeskWorld, blinded_batch

SIGNED = "refund key"      # what every refusal of an unsigned or wrongly signed refund says


class Case(unittest.TestCase):
    N = 1

    def setUp(self):
        self.w = MultiDeskWorld(self, self.N)
        self.bob = self.w.buyer()
        self.thief = Wallet("thief", self.w.sim, self.w.H, clock=self.w.clock)
        self.sent = []          # (method, body) of every request the buyer put on the wire

    def save(self):
        pass

    def buy_unserved(self, count=2, *, late=False):
        """The buyer pays and no desk signs; ``late``: no desk even saw the payment."""
        from sigil.server import Unreachable
        real = DeskClient.call

        def call(client, method, body):
            self.sent.append((method, json.loads(json.dumps(body))))
            if late and method == "purchase":
                raise Unreachable("desk down")
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", call):
            patches = [mock.patch.object(d.witness, "sell_stamp", side_effect=Rejected("down")) for d in self.w.desks]
            for p in patches:
                p.start()
            try:
                buy_stamps(self.bob, self.save, self.w.S, count)
            finally:
                for p in patches:
                    p.stop()
        purchases = [b for m, b in self.sent if m == "purchase"]
        self.assertEqual(len(purchases), self.N)
        return purchases

    def state(self, i, pid):
        return self.w.desks[i].store.get(pid)["state"]

    def refund_wire(self):
        """Run the buyer's refund, recording the requests; returns ``(report, refund bodies)``."""
        real, seen = DeskClient.call, []

        def call(client, method, body):
            if method == "refund":
                seen.append(json.loads(json.dumps(body)))
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", call):
            return refund_stamps(self.bob, self.save, self.w.S), seen

    def attack(self, i, body, exc=Refused, **changes):
        req = dict(body, **changes)
        args = [req.get(k) for k in ("purchase_id", "blinded", "address", "payment", "commitments",
                                     "refund_key", "refund_sig")]
        with self.assertRaises(exc) as e:
            self.w.desks[i].refund(*args)
        return str(e.exception)

    def assert_thief_has_nothing(self):
        self.assertEqual(self.thief.balance(self.w.asset), 0)


class Substitution(Case):
    def test_a_thief_who_saw_the_purchase_cannot_be_refunded_first(self):
        body, = self.buy_unserved()
        addr = self.thief.address(self.w.H)
        for extra in ({}, {"refund_key": self.thief.fresh_key().pk, "refund_sig": "00" * 64}):
            with self.subTest(extra=list(extra)):
                self.assertIn(SIGNED, self.attack(0, body, address=addr, **extra))
        key = self.thief.fresh_key()
        sig = key.sign("desk-refund", {"desk": self.w.keys[0].pk, "purchase_id": body["purchase_id"],
                                       "blinded": digest("desk-blinded", body["blinded"]), "address": addr})
        self.assertIn(SIGNED, self.attack(0, body, address=addr, refund_key=key.pk, refund_sig=sig))
        # stripping or forging the commitment list breaks the memo
        self.attack(0, body, address=addr, commitments=None)
        self.attack(0, body, address=addr, commitments=body["commitments"][:1])
        self.attack(0, body, address=addr, commitments=body["commitments"][:2]
                    + [digest("desk-refund-key", key.pk)], refund_key=key.pk, refund_sig=sig)
        self.assertEqual(self.state(0, body["purchase_id"]), "paid")
        r, _ = self.refund_wire()
        self.assertEqual(r["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assert_thief_has_nothing()

    def test_the_address_of_the_buyers_own_refund_request_cannot_be_rewritten(self):
        self.buy_unserved()
        real, thief = DeskClient.call, self.thief.address(self.w.H)

        def mitm(client, method, body):
            if method == "refund":
                body = dict(body, address=thief)
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", mitm):
            r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(len(r["errors"]), 1)
        self.assertIn(SIGNED, r["errors"][0]["error"])
        self.assertIsNone(self.w.desks[0].store.get_refund(next(iter(self.bob.stamp_orders))))
        r, _ = self.refund_wire()                  # the attacker leaves: the buyer is paid
        self.assertEqual(r["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assert_thief_has_nothing()

    def test_a_late_payment_shown_by_a_thief_is_neither_taken_nor_refunded(self):
        body, = self.buy_unserved(late=True)
        self.w.clock.advance(self.w.desks[0].quote_ttl + PAY_GRACE + 10)
        thief = self.thief.address(self.w.H)
        self.assertIn(SIGNED, self.attack(0, body, address=thief))
        # the memo cannot be edited out of the shown payment: the transaction ID is the hash of its body
        payment = json.loads(json.dumps(body["payment"]))
        tid = payment["refs"][0]["tx"]
        payment["dossier"]["transitions"][tid]["body"]["memo"] = ""
        self.attack(0, body, address=thief, payment=payment)
        self.assertEqual(self.state(0, body["purchase_id"]), "quoted")
        self.assertEqual(self.w.desk_balance(0), 0)
        r, _ = self.refund_wire()
        self.assertEqual(r["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)

    def test_swapped_blinded_values_are_refused(self):
        body, = self.buy_unserved()
        _s, _r, mine = blinded_batch(self.w.witnesses[0].stamps.public, 2)
        self.attack(0, body, Conflicted, address=self.thief.address(self.w.H), blinded=[format(b, "x") for b in mine])


class Replays(Case):
    N = 2

    def test_a_captured_refund_request_only_repeats_the_same_payment(self):
        self.buy_unserved()
        r, reqs = self.refund_wire()
        self.assertEqual(r["errors"], [])
        self.assertEqual(len(reqs), 2)
        for i, req in enumerate(reqs):
            again = self.w.desks[i].refund(req["purchase_id"], req["blinded"], req["address"], req["payment"],
                                           req["commitments"], req["refund_key"], req["refund_sig"])
            self.assertEqual(again["refund"]["refs"],
                             self.w.desks[i].refund(req["purchase_id"], req["blinded"], req["address"])["refund"]["refs"])
            self.attack(i, req, Conflicted, address=self.thief.address(self.w.H))
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assertEqual((self.w.desk_balance(0), self.w.desk_balance(1)), (0, 0))
        self.assert_thief_has_nothing()

    def test_a_signed_request_is_good_for_its_own_order_and_desk_only(self):
        bodies = self.buy_unserved()
        from sigil.stampdesk_client import Buyer
        with mock.patch.object(Buyer, "_take_refund", side_effect=ValueError("lost")):
            with mock.patch.object(DeskClient, "call", autospec=True) as call:
                call.side_effect = lambda client, method, body: self._capture(client, method, body)
                refund_stamps(self.bob, self.save, self.w.S)
        a, b = self.captured
        for i, mine, other in ((0, a, b), (1, b, a)):
            with self.subTest(desk=i):
                # the other order's key and signature on this order
                self.assertIn(SIGNED, self.attack(i, mine, refund_key=other["refund_key"],
                                                  refund_sig=other["refund_sig"], address=other["address"]))
                # this order's key, but the signature of the other request
                self.assertIn(SIGNED, self.attack(i, mine, refund_sig=other["refund_sig"]))
                # the whole other request at this desk: it has no such purchase (or values beyond its stamp key)
                self.attack(i, other, (Refused, BadRequest))
                self.assertEqual(self.state(i, mine["purchase_id"]), "paid")
        self.assertEqual(len(bodies), 2)

    def _capture(self, client, method, body):
        if method == "refund":
            self.captured = getattr(self, "captured", []) + [json.loads(json.dumps(body))]
            raise ValueError("held back")
        return REAL_CALL(client, method, body)


REAL_CALL = DeskClient.call


class Compatibility(Case):
    N = 2

    def test_the_commitment_list_still_satisfies_a_desk_that_knows_only_blinded_values(self):
        """An older desk checks ``memo == desk-orders:H(commitments)`` and ``commitments[i] == H(blinded)``."""
        for i, body in enumerate(self.buy_unserved()):
            tx = body["payment"]["dossier"]["transitions"][body["payment"]["refs"][0]["tx"]]
            c, at = body["commitments"], body["payment"]["refs"][0]["i"]
            self.assertEqual(tx["body"]["memo"], ORDERS_MEMO + digest("desk-orders", c))
            self.assertEqual(c[at], digest("desk-blinded", body["blinded"]))
            self.assertTrue(len(c) == 5 and all(len(x) == 64 for x in c), (i, c))

    def _old_buyer(self, memo_for):
        """A buyer from before this change: pays one quote itself, with the memo ``memo_for(commitments)``."""
        desk = self.w.desks[0]
        pid = self.w.new_id()
        q = desk.quote(pid, 2)
        _s, _r, blinded = blinded_batch(self.w.witnesses[0].stamps.public, 2)
        blinded = [format(b, "x") for b in blinded]
        commitments = [digest("desk-blinded", blinded)]
        refs, outputs = self.bob.payment_outputs(self.w.asset, q["amount"], q["address"])
        header, body, tid = self.bob.prepare(refs, outputs, memo_for(commitments))
        unlocks = self.bob.authorise(header, body)
        self.bob.seal(header, body, unlocks)
        self.bob.finalise(header, body, unlocks)
        payment = {"dossier": json.loads(self.bob.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}
        with mock.patch.object(desk.witness, "sell_stamp", side_effect=Rejected("down")):
            with self.assertRaises(Unavailable):
                desk.purchase(pid, payment, blinded, commitments)
        return desk, pid, blinded, payment, commitments

    def test_orders_without_a_refund_commitment_keep_the_old_behaviour(self):
        for memo_for in (lambda c: "", lambda c: ORDERS_MEMO + digest("desk-orders", c)):
            with self.subTest(memo=memo_for(["0" * 64])[:12]):
                desk, pid, blinded, payment, commitments = self._old_buyer(memo_for)
                addr = self.bob.address(self.w.H)
                reply = desk.refund(pid, blinded, addr, payment, commitments)
                self.assertEqual(reply["purchase_id"], pid)

    def test_a_desk_that_requires_refund_keys_refuses_unsigned_refunds_and_takes_nothing(self):
        """``--require-refund-key``: the old behaviour ends for buyers from before the refund key, and a payment the
        desk refuses this way is not taken into its wallet. Their purchase itself still delivers."""
        for memo_for in (lambda c: "", lambda c: ORDERS_MEMO + digest("desk-orders", c)):
            with self.subTest(memo=memo_for(["0" * 64])[:12]):
                desk, pid, blinded, payment, commitments = self._old_buyer(memo_for)     # paid, not delivered
                desk.require_refund_key = True
                addr = self.bob.address(self.w.H)
                with self.assertRaisesRegex(Refused, "refunds only payments that commit to a refund key"):
                    desk.refund(pid, blinded, addr, payment, commitments)
                self.assertEqual(desk.store.get(pid)["state"], "paid")
                self.assertEqual(len(desk.purchase(pid, payment, blinded, commitments)["signatures"]), 2)
                desk.require_refund_key = False

    def test_a_desk_that_requires_refund_keys_takes_no_late_payment_it_will_not_refund(self):
        desk = self.w.desks[0]
        desk.require_refund_key = True
        pid = self.w.new_id()
        q = desk.quote(pid, 2)
        _s, _r, blinded = blinded_batch(self.w.witnesses[0].stamps.public, 2)
        blinded = [format(b, "x") for b in blinded]
        refs, outputs = self.bob.payment_outputs(self.w.asset, q["amount"], q["address"])
        tid = self.bob.transact(refs, outputs)
        payment = {"dossier": json.loads(self.bob.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}
        with self.assertRaisesRegex(Refused, "refund key"):
            desk.refund(pid, blinded, self.bob.address(self.w.H), payment, [digest("desk-blinded", blinded)])
        self.assertEqual(desk.store.get(pid)["state"], "quoted")

    def test_a_desk_that_requires_refund_keys_refunds_a_buyer_that_commits_to_one(self):
        self.buy_unserved()
        for d in self.w.desks:
            d.require_refund_key = True
        r, _ = self.refund_wire()
        self.assertEqual(r["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)

    def test_a_malformed_signature_or_key_is_refused_not_a_crash(self):
        body = self.buy_unserved()[0]
        addr = self.thief.address(self.w.H)
        for key, sig in ((5, "x"), ("zz" * 32, "00"), (["a"], {}), ("00" * 32, None)):
            with self.subTest(key=key):
                self.attack(0, body, (Refused, BadRequest), address=addr, refund_key=key, refund_sig=sig)


class ForgedReplies(Case):
    def test_a_forged_400_does_not_strand_a_refund_already_bound(self):
        """The desk binds and pays; the attacker answers 400 instead. The buyer must still be able to fetch it."""
        from sigil.stampdesk_client import DeskRefusal
        self.buy_unserved()
        real = DeskClient.call

        def forge(client, method, body):
            reply = real(client, method, body)
            if method == "refund":
                raise DeskRefusal(400, "bad_request", "the refund address is at a constellation this desk does not trust")
            return reply
        with mock.patch.object(DeskClient, "call", forge):
            refund_stamps(self.bob, self.save, self.w.S)
        for _ in range(2):
            r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(r["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)


if __name__ == "__main__":
    unittest.main()
