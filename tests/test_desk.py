"""The stamp desk state machine (docs/design/PAID_STAMPS.md tests D1-D15), driven by direct calls."""

import json
import unittest
from unittest import mock

from sigil import Wallet, model
from sigil.desk import (BadRequest, Conflicted, DeskStore, Refused, Unavailable, UNPAID_RETENTION, verify_quote)
from sigil.stamps import verify_stamp
from sigil.witness import Rejected
from tests.desk_support import DeskWorld, blinded_batch, fdh, unblind_all


def hexes(blinded):
    return [format(b, "x") for b in blinded]


class QuoteTests(unittest.TestCase):
    def setUp(self):
        self.w = DeskWorld(self)

    def test_quote_is_idempotent(self):
        """D1"""
        pid = self.w.new_id()
        q1 = self.w.desk.quote(pid, 10)
        q2 = self.w.desk.quote(pid, 10)
        self.assertEqual(q1, q2)
        self.assertEqual((q1["amount"], q1["count"], q1["asset"]), (50, 10, self.w.asset))
        with self.assertRaises(Conflicted):
            self.w.desk.quote(pid, 11)
        # A retried quote after a restart is the same quote too (it is stored, not remembered).
        self.assertEqual(self.w.restart_desk().quote(pid, 10), q1)

    def test_quote_signature_verifies_and_binds_address(self):
        """D2"""
        q = self.w.desk.quote(self.w.new_id(), 3)
        self.assertTrue(verify_quote(q, self.w.key.pk))
        self.assertFalse(verify_quote(q, "00" * 32))
        for field, other in (("purchase_id", "ab" * 32), ("count", 4), ("asset", "x"), ("amount", 1),
                             ("expires", q["expires"] + 1), ("desk", "00" * 32), ("sig", "00" * 64)):
            self.assertFalse(verify_quote(dict(q, **{field: other}), self.w.key.pk), field)
        other = self.w.alice.address(self.w.H)
        self.assertFalse(verify_quote(dict(q, address=other), self.w.key.pk), "the signature binds the address")
        self.assertEqual(q["address"]["home"], self.w.H)
        self.assertIn(model.sigil_of(q["address"]), self.w.wallet.issued)

    def test_quote_validation(self):
        for pid in (None, 5, "ab", "AB" * 32, "g" * 64, "ab" * 33):
            with self.assertRaises(BadRequest, msg=pid):
                self.w.desk.quote(pid, 1)
        for count in (0, -1, 65, "3", None, True, 1.5):
            with self.assertRaises(BadRequest, msg=count):
                self.w.desk.quote(self.w.new_id(), count)

    def test_quote_caps(self):
        """D14"""
        d = self.w.desk
        for _ in range(8):
            d.quote(self.w.new_id(), 1, "a")
        with self.assertRaises(Refused) as e:
            d.quote(self.w.new_id(), 1, "a")
        self.assertIn("too many open quotes", str(e.exception))
        d.quote(self.w.new_id(), 1, "b")                       # another client has its own cap
        d.max_open_total = 9
        with self.assertRaises(Refused):
            d.quote(self.w.new_id(), 1, "c")                    # the total cap
        # Expired quotes stop counting at once; unpaid rows are deleted a day after they expired.
        d.max_open_total = 10_000
        self.w.clock.advance(d.quote_ttl + 1)
        d.quote(self.w.new_id(), 1, "a")
        self.w.clock.advance(UNPAID_RETENTION)
        d._pruned = float("-inf")
        d.quote(self.w.new_id(), 1, "a")
        left = d.store._rows("SELECT * FROM purchases")
        self.assertEqual(len(left), 2, "the day-old unpaid rows are gone")


class PurchaseTests(unittest.TestCase):
    def setUp(self):
        self.w = DeskWorld(self)

    def test_purchase_happy_path(self):
        """D3"""
        before = self.w.wallet.balance(self.w.asset)
        q, _, serials, rs, _, reply = self.w.buy(10)
        self.assertEqual(len(reply["signatures"]), 10)
        stamps = unblind_all(self.w.public, serials, rs, reply["signatures"])
        # The witness redeems what the desk had it sign.
        for s in stamps:
            self.assertTrue(self.w.witness.stamps.redeem(s))
        self.assertEqual(self.w.wallet.balance(self.w.asset), before + q["amount"])
        self.assertEqual(self.w.desk.store.get(q["purchase_id"])["state"], "delivered")

    def test_replay_same_purchase_returns_same_signatures_no_second_charge(self):
        """D4"""
        q, payment, _, _, blinded, reply = self.w.buy(4)
        bal = self.w.wallet.balance(self.w.asset)
        for _ in range(3):
            again = self.w.desk.purchase(q["purchase_id"], payment, hexes(blinded))
            self.assertEqual(again, reply)
        self.assertEqual(self.w.wallet.balance(self.w.asset), bal)
        # The same holds after the desk restarted.
        d = self.w.restart_desk()
        self.assertEqual(d.purchase(q["purchase_id"], payment, hexes(blinded)), reply)
        self.assertEqual(self.w.wallet.balance(self.w.asset), bal)

    def test_payment_cannot_buy_two_batches(self):
        """D5"""
        q1 = self.w.desk.quote(self.w.new_id(), 2)
        q2 = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q1)
        _, _, b = blinded_batch(self.w.public, 2)
        with self.assertRaises(Refused) as e:
            self.w.desk.purchase(q2["purchase_id"], payment, hexes(b))
        self.assertIn("not addressed to this quote", str(e.exception))
        self.assertEqual(self.w.wallet.balance(self.w.asset), 0)
        # ... and once delivered, a replay under the other id is refused the same way.
        self.w.desk.purchase(q1["purchase_id"], payment, hexes(b))
        with self.assertRaises(Refused):
            self.w.desk.purchase(q2["purchase_id"], payment, hexes(b))

    def test_wrong_amount_or_asset_is_rejected_and_nothing_is_taken(self):
        """D6"""
        other = self.w.alice.issue("EUR", 1000)
        for label, kw in (("underpay", {"amount": 9}), ("overpay", {"amount": 11}), ("wrong asset", {"asset": other})):
            with self.subTest(label):
                q = self.w.desk.quote(self.w.new_id(), 2)           # 10
                payment = self.w.pay(q, **kw)
                _, _, b = blinded_batch(self.w.public, 2)
                with self.assertRaises(Refused) as e:
                    self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
                self.assertIn("does not match the quote", str(e.exception))
                self.assertEqual(self.w.wallet.holdings, {})
                self.assertEqual(self.w.desk.store.get(q["purchase_id"])["state"], "quoted")
        self.assertEqual(self.w.wallet.balance(self.w.asset), 0)

    def test_different_blinded_list_after_binding_conflicts(self):
        """D7"""
        q, payment, _, _, blinded, reply = self.w.buy(3)
        _, _, other = blinded_batch(self.w.public, 3)
        with self.assertRaises(Conflicted):
            self.w.desk.purchase(q["purchase_id"], payment, hexes(other))
        # Bound but not delivered (the witness was down): the binding holds as well.
        self.w.wsrv.stop()
        q2 = self.w.desk.quote(self.w.new_id(), 3)
        pay2 = self.w.pay(q2)
        _, _, b2 = blinded_batch(self.w.public, 3)
        with self.assertRaises(Unavailable):
            self.w.desk.purchase(q2["purchase_id"], pay2, hexes(b2))
        self.assertEqual(self.w.desk.store.get(q2["purchase_id"])["state"], "paid")
        _, _, b3 = blinded_batch(self.w.public, 3)
        with self.assertRaises(Conflicted):
            self.w.desk.purchase(q2["purchase_id"], pay2, hexes(b3))

    def test_blinded_validation(self):
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        n = self.w.public["n"]
        _, _, b = blinded_batch(self.w.public, 3)
        for bad in (None, [], "ab", [5], ["zz", "1"], ["1", "1"], ["0", "1"], [format(n, "x"), "1"], hexes(b)):
            with self.assertRaises(BadRequest, msg=bad):   # the last: 3 values for a count-2 quote
                self.w.desk.purchase(q["purchase_id"], payment, bad)
        self.assertEqual(self.w.wallet.balance(self.w.asset), 0)

    def test_unknown_purchase_and_bad_payment_shapes(self):
        _, _, b = blinded_batch(self.w.public, 1)
        with self.assertRaises(Refused) as e:
            self.w.desk.purchase(self.w.new_id(), {"dossier": {"transitions": {}, "seals": {}, "charters": {}}, "refs": [{"tx": "a", "i": 0}]}, hexes(b))
        self.assertIn("unknown purchase", str(e.exception))
        q = self.w.desk.quote(self.w.new_id(), 1)
        for bad in (None, {}, {"refs": []}, {"dossier": {}, "refs": [{"tx": "a", "i": 0}]},
                    {"dossier": {"transitions": {}, "seals": {}, "charters": {}}, "refs": [{"tx": 5, "i": 0}]},
                    {"dossier": {"transitions": {}, "seals": {}, "charters": {}}, "refs": [{"tx": "a", "i": True}]}):
            with self.assertRaises(BadRequest, msg=bad):
                self.w.desk.purchase(q["purchase_id"], bad, hexes(b))
        with self.assertRaises(Refused):   # a ref that points nowhere is not addressed to the quote
            self.w.desk.purchase(q["purchase_id"], {"dossier": {"transitions": {}, "seals": {}, "charters": {}},
                                                    "refs": [{"tx": "a", "i": 0}]}, hexes(b))

    def test_expired_quote_unpaid_is_refused_but_paid_one_completes(self):
        """D8"""
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        _, _, b = blinded_batch(self.w.public, 2)
        self.w.clock.advance(self.w.desk.quote_ttl + self.w.desk.pay_grace + 1)   # past the grace period too
        with self.assertRaises(Refused) as e:
            self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertIn("quote expired", str(e.exception))
        self.assertEqual(self.w.wallet.holdings, {})
        # Paid just before the deadline, the witness unreachable until after it: the purchase completes.
        q2 = self.w.desk.quote(self.w.new_id(), 2)
        pay2 = self.w.pay(q2)
        _, _, b2 = blinded_batch(self.w.public, 2)
        port = self.w.wsrv.httpd.server_address[1]
        self.w.wsrv.stop()
        with self.assertRaises(Unavailable):
            self.w.desk.purchase(q2["purchase_id"], pay2, hexes(b2))
        self.w.clock.advance(self.w.desk.quote_ttl + 1)
        from sigil.server import WitnessServer
        from tests.desk_support import ADMIN, TOKEN
        srv = WitnessServer(self.w.witness, port=port, stamp_token=TOKEN, admin_token=ADMIN, desk=self.w.advert).start()
        self.addCleanup(srv.stop)
        reply = self.w.desk.purchase(q2["purchase_id"], pay2, hexes(b2))
        self.assertEqual(len(reply["signatures"]), 2)

    def test_payment_for_an_expired_quote_is_honoured_within_the_grace_period(self):
        """One payment can pay many desks and one of them can be down: a payment is honoured for ``pay_grace``
        after its quote expired, at the quoted price (PAID_STAMPS 5, "Grace")."""
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        serials, rs, b = blinded_batch(self.w.public, 2)
        self.w.clock.advance(self.w.desk.quote_ttl + self.w.desk.pay_grace)   # the last second of the grace period
        reply = self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        unblind_all(self.w.public, serials, rs, reply["signatures"])
        self.assertEqual(self.w.wallet.balance(self.w.asset), q["amount"])

    def test_grace_is_shorter_than_the_time_an_unpaid_quote_keeps_its_key(self):
        from sigil.desk import Desk
        with self.assertRaises(ValueError):
            Desk(self.w.wallet, self.w.wallet_dir, DeskStore(":memory:"), self.w.remote_witness(), self.w.key,
                 asset=self.w.asset, price=5, payment_home=self.w.H, public_url=self.w.public_url,
                 pay_grace=UNPAID_RETENTION)

    def test_spent_parcel_is_rejected(self):
        """D9: the parcel's sigil is already consumed at its home (the desk key spent it elsewhere)."""
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        scratch = Wallet("scratch", self.w.sim, self.w.H, clock=self.w.clock)
        for pk, kp in self.w.wallet.keys.items():
            scratch.keys[pk], scratch.seeds[pk] = kp, self.w.wallet.seeds[pk]
        from sigil.validate import Dossier
        scratch.watch(Dossier.from_json(json.dumps(payment["dossier"])), payment["refs"][0])
        scratch.pay(Wallet("carol", self.w.sim, self.w.H), self.w.asset, q["amount"])
        _, _, b = blinded_batch(self.w.public, 2)
        with self.assertRaises(Refused) as e:
            self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertRegex(str(e.exception), "already consumed|already spent")
        self.assertEqual(self.w.wallet.holdings, {})
        self.assertEqual(self.w.desk.store.get(q["purchase_id"])["state"], "quoted")
        self.assertEqual(self.w.witness.stamps._redeemed, set())

    def test_home_unreachable_is_retryable(self):
        """D10"""
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        _, _, b = blinded_batch(self.w.public, 2)
        down = {w.pk for w in self.w.sim.all_witnesses(self.w.H)}
        self.w.sim.down |= down
        with self.assertRaises(Unavailable) as e:
            self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertTrue(e.exception.retryable)
        self.assertEqual(self.w.wallet.holdings, {})
        self.assertEqual(self.w.desk.store.get(q["purchase_id"])["state"], "quoted")
        self.w.sim.down -= down
        self.assertEqual(len(self.w.desk.purchase(q["purchase_id"], payment, hexes(b))["signatures"]), 2)

    def test_witness_down_after_payment_resumes(self):
        """D11"""
        q = self.w.desk.quote(self.w.new_id(), 3)
        payment = self.w.pay(q)
        serials, rs, b = blinded_batch(self.w.public, 3)
        port = self.w.wsrv.httpd.server_address[1]
        self.w.wsrv.stop()
        with self.assertRaises(Unavailable):
            self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertEqual(self.w.desk.store.get(q["purchase_id"])["state"], "paid")
        self.assertEqual(self.w.wallet.balance(self.w.asset), q["amount"])
        from sigil.server import WitnessServer
        from tests.desk_support import ADMIN, TOKEN
        srv = WitnessServer(self.w.witness, port=port, stamp_token=TOKEN, admin_token=ADMIN, desk=self.w.advert).start()
        self.addCleanup(srv.stop)
        reply = self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        unblind_all(self.w.public, serials, rs, reply["signatures"])
        self.assertEqual(self.w.wallet.balance(self.w.asset), q["amount"], "one charge")
        # RSA blind signing is deterministic: signing again yields the same values.
        self.assertEqual(self.w.desk._signatures(hexes(b)), reply["signatures"])

    def test_invalid_signature_from_the_witness_is_not_delivered(self):
        q = self.w.desk.quote(self.w.new_id(), 1)
        payment = self.w.pay(q)
        _, _, b = blinded_batch(self.w.public, 1)
        with mock.patch.object(self.w.desk.witness, "sell_stamp", return_value=12345):
            with self.assertRaises(Unavailable):
                self.w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertEqual(self.w.desk.store.get(q["purchase_id"])["state"], "paid")
        self.assertEqual(len(self.w.desk.purchase(q["purchase_id"], payment, hexes(b))["signatures"]), 1)

    def test_blinding_hides_serials(self):
        """D12"""
        serials, rs, blinded = blinded_batch(self.w.public, 100)
        self.assertEqual(len(set(blinded)), 100)
        for serial, b in zip(serials, blinded):
            self.assertNotEqual(b, fdh(self.w.public, serial))
        pid = self.w.new_id()
        q = self.w.desk.quote(pid, 64)
        payment = self.w.pay(q)
        reply = self.w.desk.purchase(pid, payment, hexes(blinded[:64]))
        stamps = unblind_all(self.w.public, serials[:64], rs[:64], reply["signatures"])
        row = self.w.desk.store.get(pid)
        stored = {int(x, 16) for x in json.loads(row["blinded"])}
        for s in stamps:   # what the desk stored is unrelated to anything a spend will show
            self.assertNotIn(fdh(self.w.public, s["serial"]), stored)
            self.assertNotIn(int(s["sig"], 16), {int(x, 16) for x in reply["signatures"]})
            self.assertTrue(verify_stamp(self.w.public, s))

    def test_oversized_payment_is_refused_cheaply(self):
        """D15"""
        w = DeskWorld(self, max_transitions=1)
        q = w.desk.quote(w.new_id(), 1)
        payment = w.pay(q)
        self.assertGreater(len(payment["dossier"]["transitions"]), 1)
        _, _, b = blinded_batch(w.public, 1)
        calls = []
        real = w.wallet.verifier.verify_parcel
        w.wallet.verifier.verify_parcel = lambda *a, **k: (calls.append(1), real(*a, **k))[1]
        with self.assertRaises(Refused) as e:
            w.desk.purchase(q["purchase_id"], payment, hexes(b))
        self.assertIn("payment too large", str(e.exception))
        self.assertEqual(calls, [], "refused before any verification")
        # A payment with too many charter chains is refused the same way.
        w.desk.max_transitions = 2000
        big = dict(payment, dossier=dict(payment["dossier"], charters={str(i): [] for i in range(65)}))
        with self.assertRaises(Refused):
            w.desk.purchase(q["purchase_id"], big, hexes(b))
        self.assertEqual(calls, [])


class RecoveryTests(unittest.TestCase):
    """The crash matrix of PAID_STAMPS section 5 at the state-machine level (tests/integration/test_desk_crash.py
    kills the real process at the same points)."""

    def setUp(self):
        self.w = DeskWorld(self)

    def test_crash_after_bind_before_receive(self):
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        serials, rs, b = blinded_batch(self.w.public, 2)
        pid = q["purchase_id"]
        # State on disk after P1 and before the receive: paying, wallet lacks the parcel.
        from sigil.encoding import digest
        self.w.desk.store.transition(pid, "paying", now=1, frm=("quoted",), blinded=json.dumps(hexes(b)),
                                     blinded_hash=digest("desk-blinded", hexes(b)))
        d = self.w.restart_desk()
        self.assertEqual(d.store.get(pid)["state"], "quoted")
        reply = d.purchase(pid, payment, hexes(b))
        unblind_all(self.w.public, serials, rs, reply["signatures"])

    def test_crash_after_receive_save_before_paid(self):
        q = self.w.desk.quote(self.w.new_id(), 2)
        payment = self.w.pay(q)
        serials, rs, b = blinded_batch(self.w.public, 2)
        pid = q["purchase_id"]
        from sigil.validate import Dossier
        from sigil.encoding import digest
        self.w.desk.store.transition(pid, "paying", now=1, frm=("quoted",), blinded=json.dumps(hexes(b)),
                                     blinded_hash=digest("desk-blinded", hexes(b)))
        self.w.wallet.receive(Dossier.from_json(json.dumps(payment["dossier"])), payment["refs"], deep=True)
        from sigil import wallet_store
        wallet_store.save(self.w.wallet, self.w.wallet_dir)
        d = self.w.restart_desk()
        self.assertEqual(d.store.get(pid)["state"], "paid")
        reply = d.purchase(pid, payment, hexes(b))
        unblind_all(self.w.public, serials, rs, reply["signatures"])
        self.assertEqual(self.w.wallet.balance(self.w.asset), q["amount"], "no second charge")


class StarterTests(unittest.TestCase):
    def setUp(self):
        self.w = DeskWorld(self)

    def batch(self, n):
        return hexes(blinded_batch(self.w.public, n)[2])

    def test_starter_quota(self):
        """D13"""
        d = self.w.desk
        out = d.starter(self.batch(2), "a")
        self.assertEqual((len(out["signatures"]), out["remaining"]), (2, 1))
        with self.assertRaises(Refused) as e:                  # 2 more than the 1 left
            d.starter(self.batch(2), "a")
        self.assertEqual(e.exception.retry_after, 86_400)
        self.assertEqual(d.starter(self.batch(1), "a")["remaining"], 0)
        with self.assertRaises(Refused):
            d.starter(self.batch(1), "a")
        self.assertEqual(len(d.starter(self.batch(3), "b")["signatures"]), 3)   # its own quota
        with self.assertRaises(BadRequest):
            d.starter(self.batch(4), "c")
        # The quota survives a restart, and a new window starts after starter.window.
        d = self.w.restart_desk()
        with self.assertRaises(Refused):
            d.starter(self.batch(1), "a")
        self.w.clock.advance(86_400)
        self.assertEqual(d.starter(self.batch(3), "a")["remaining"], 0)

    def test_crash_after_commit_loses_allowance_but_never_adds(self):
        d = self.w.desk
        with mock.patch.object(d.witness, "sell_stamp", side_effect=Rejected("down")):
            with self.assertRaises(Unavailable):
                d.starter(self.batch(2), "a")
        out = d.starter(self.batch(1), "a")                    # the 2 are gone, 1 is left
        self.assertEqual(out["remaining"], 0)
        with self.assertRaises(Refused):
            d.starter(self.batch(1), "a")

    def test_starter_can_be_disabled(self):
        w = DeskWorld(self, starter_count=0)
        self.assertIsNone(w.desk.info()["starter"])
        with self.assertRaises(Refused):
            w.desk.starter(hexes(blinded_batch(w.public, 1)[2]), "a")

    def test_starter_stamps_are_valid(self):
        serials, rs, b = blinded_batch(self.w.public, 3)
        out = self.w.desk.starter(hexes(b), "a")
        for s in unblind_all(self.w.public, serials, rs, out["signatures"]):
            self.assertTrue(self.w.witness.stamps.redeem(s))


class DeskSetupTests(unittest.TestCase):
    def test_check_witness_pins_and_compares(self):
        w = DeskWorld(self)
        info = w.desk.info()
        self.assertEqual(info["witness_pk"], w.witness.pk)
        self.assertEqual(info["constellation"], w.S)
        self.assertEqual(info["price"], {"asset": w.asset, "amount": 5})
        self.assertEqual(info["stamp_key"], {"n": format(w.public["n"], "x"), "e": format(w.public["e"], "x")})
        # Another price than advertised, or none at all.
        w.wsrv.desk = dict(w.advert, amount=6)
        from sigil.desk import DeskConfigError
        with self.assertRaises(DeskConfigError):
            w.make_desk()
        w.wsrv.desk = None
        with self.assertRaises(DeskConfigError):
            w.make_desk()
        w.wsrv.desk = w.advert
        w.make_desk()
        # A different stamp key than the one pinned.
        w.desk.store.set_meta("stamp_key", "{}")
        with self.assertRaises(DeskConfigError):
            w.make_desk()

    def test_store_schema_and_reopen(self):
        w = DeskWorld(self)
        store = DeskStore(w.db_path)
        self.assertEqual(store.meta("schema"), "2")
        store.set_meta("schema", "9")
        store.close()
        from sigil.desk import DeskConfigError
        with self.assertRaises(DeskConfigError):
            DeskStore(w.db_path)


if __name__ == "__main__":
    unittest.main()
