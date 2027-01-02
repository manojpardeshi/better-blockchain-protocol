"""Refunds (docs/design/PAID_STAMPS.md section 15): a payer who paid and was not served gets the money back,
exactly once, and never stamps AND money.

Direct calls on the desk state machine (``DeskWorld``), a crash at every refund crash point, and the buyer
(``sigil.stampdesk_client.refund_stamps``) against real desk servers (``MultiDeskWorld``).
"""

import os
import unittest
from unittest import mock

from sigil.desk import (REFUND_CRASH_POINTS, BadRequest, Conflicted, DeskStore, Refused, Unavailable,
                        PAY_GRACE)
from sigil.stampdesk_client import buy_stamps, refund_stamps
from sigil.witness import Rejected
from tests.desk_support import DeskWorld, MultiDeskWorld, blinded_batch, unblind_all


def hexes(blinded):
    return [format(b, "x") for b in blinded]


class Crash(BaseException):
    pass


class RefundBase(unittest.TestCase):
    def setUp(self):
        self.w = DeskWorld(self)
        self.alice = self.w.alice
        self.start = self.alice.balance(self.w.asset)

    def paid_but_unserved(self, count=3):
        """The witness is dead: the desk takes the payment and cannot sign. Returns the order."""
        pid = self.w.new_id()
        q = self.w.desk.quote(pid, count)
        payment = self.w.pay(q)
        serials, rs, blinded = blinded_batch(self.w.public, count)
        with mock.patch.object(self.w.desk.witness, "sell_stamp", side_effect=Rejected("witness down")):
            with self.assertRaises(Unavailable):
                self.w.desk.purchase(pid, payment, hexes(blinded))
        self.assertEqual(self.w.desk.store.get(pid)["state"], "paid")
        return {"pid": pid, "quote": q, "payment": payment, "serials": serials, "rs": rs, "blinded": hexes(blinded)}

    def new_address(self):
        return self.alice.address(self.w.H)

    def take(self, reply, address):
        pay = reply["refund"]
        from sigil.validate import Dossier
        import json
        d = Dossier.from_json(json.dumps(pay["dossier"]), self.alice.policy.limits)
        self.alice.receive(d, pay["refs"], deep=True)
        out = d.output(pay["refs"][0])
        self.assertEqual((out["home"], out["lock"], out["salt"]), (address["home"], address["lock"], address["salt"]))


class Refunds(RefundBase):
    def test_a_paid_unserved_order_is_refunded_in_full_and_signs_nothing_afterwards(self):
        o = self.paid_but_unserved()
        self.assertEqual(self.alice.balance(self.w.asset), self.start - 15)
        addr = self.new_address()
        reply = self.w.desk.refund(o["pid"], o["blinded"], addr, o["payment"])
        self.take(reply, addr)
        self.assertEqual(self.alice.balance(self.w.asset), self.start)
        self.assertEqual(self.w.wallet.balance(self.w.asset), 0)
        self.assertEqual(self.w.desk.store.get(o["pid"])["state"], "refunded")
        # the witness comes back, and the same purchase now signs nothing: stamps XOR money
        with self.assertRaises(Refused) as e:
            self.w.desk.purchase(o["pid"], o["payment"], o["blinded"])
        self.assertIn("refunded", str(e.exception))
        self.assertEqual(self.w.witness.stamps.public["n"], self.w.public["n"])

    def test_the_refund_is_idempotent_and_only_ever_goes_to_the_first_address(self):
        o = self.paid_but_unserved()
        addr = self.new_address()
        r1 = self.w.desk.refund(o["pid"], o["blinded"], addr, o["payment"])
        r2 = self.w.desk.refund(o["pid"], o["blinded"], addr)          # a lost reply: asked again, no payment needed
        self.assertEqual(r1["refund"]["refs"], r2["refund"]["refs"])
        self.take(r1, addr)
        self.assertEqual(self.alice.balance(self.w.asset), self.start)   # paid back once, not twice
        self.assertEqual(self.w.wallet.balance(self.w.asset), 0)
        with self.assertRaises(Conflicted):
            self.w.desk.refund(o["pid"], o["blinded"], self.new_address())
        with self.assertRaises(Conflicted):
            self.w.desk.refund(o["pid"], hexes(blinded_batch(self.w.public, 3)[2]), addr)

    def test_the_requester_must_know_the_blinded_list(self):
        o = self.paid_but_unserved()
        with self.assertRaises(Conflicted):
            self.w.desk.refund(o["pid"], hexes(blinded_batch(self.w.public, 3)[2]), self.new_address())
        self.assertEqual(self.w.desk.store.get(o["pid"])["state"], "paid")

    def test_a_delivered_purchase_is_not_refunded_and_still_re_delivers(self):
        q, payment, serials, rs, blinded, reply = self.w.buy(2)
        with self.assertRaises(Refused) as e:
            self.w.desk.refund(q["purchase_id"], hexes(blinded), self.new_address(), payment)
        self.assertIn("delivered", str(e.exception))
        again = self.w.desk.purchase(q["purchase_id"], payment, hexes(blinded))
        self.assertEqual(again["signatures"], reply["signatures"])
        self.assertEqual(len(unblind_all(self.w.public, serials, rs, again["signatures"])), 2)
        self.assertEqual(self.w.wallet.balance(self.w.asset), 10)

    def test_an_unpaid_quote_has_nothing_to_refund(self):
        pid = self.w.new_id()
        self.w.desk.quote(pid, 2)
        _s, _r, blinded = blinded_batch(self.w.public, 2)
        with self.assertRaises(Refused):
            self.w.desk.refund(pid, hexes(blinded), self.new_address())
        with self.assertRaises(Refused):
            self.w.desk.refund(self.w.new_id(), hexes(blinded), self.new_address())

    def test_a_payment_shown_after_the_grace_period_is_taken_and_refunded(self):
        pid = self.w.new_id()
        q = self.w.desk.quote(pid, 2)
        payment = self.w.pay(q)
        self.w.clock.advance(q["expires"] - int(self.w.clock()) + PAY_GRACE + 5)
        _s, _r, blinded = blinded_batch(self.w.public, 2)
        with self.assertRaises(Refused) as e:
            self.w.desk.purchase(pid, payment, hexes(blinded))
        self.assertIn("expired", str(e.exception))
        self.assertEqual(self.alice.balance(self.w.asset), self.start - 10)   # stuck at the desk's address
        addr = self.new_address()
        self.take(self.w.desk.refund(pid, hexes(blinded), addr, payment), addr)
        self.assertEqual(self.alice.balance(self.w.asset), self.start)
        self.assertEqual(self.w.wallet.balance(self.w.asset), 0)

    def test_bad_addresses_are_refused_before_anything_moves(self):
        o = self.paid_but_unserved()
        good = self.new_address()
        for bad in (None, {}, dict(good, home="nope" * 16), dict(good, lock={"op": "sig", "pk": "zz"}),
                    dict(good, lock={"op": "multi", "k": 1, "pks": [good["lock"]["pk"]]}), dict(good, salt=5),
                    dict(good, extra=1)):
            with self.subTest(bad=bad), self.assertRaises(BadRequest):
                self.w.desk.refund(o["pid"], o["blinded"], bad, o["payment"])
        self.assertEqual(self.w.desk.store.get(o["pid"])["state"], "paid")

    def test_a_refund_to_a_foreign_buyer_s_payment_is_impossible(self):
        """The desk acts only on the output of the quote: another purchase's payment is not this one's."""
        a, b = self.paid_but_unserved(2), self.paid_but_unserved(2)
        with self.assertRaises(Conflicted):
            self.w.desk.refund(a["pid"], b["blinded"], self.new_address(), b["payment"])

    def test_schema_one_databases_are_upgraded(self):
        path = os.path.join(self.w.dir, "old.db")
        store = DeskStore(path)
        store.set_meta("schema", "1")
        store.close()
        s2 = DeskStore(path)
        self.assertEqual(s2.meta("schema"), "2")
        s2.close()

    def test_old_refunds_release_their_history(self):
        o = self.paid_but_unserved()
        addr = self.new_address()
        self.take(self.w.desk.refund(o["pid"], o["blinded"], addr, o["payment"]), addr)
        self.assertTrue(self.w.wallet.completed)
        self.w.clock.advance(self.w.desk.retention + 10)
        self.w.desk._pruned = 0.0
        self.w.desk.quote(self.w.new_id(), 1)     # any call prunes
        self.assertEqual(self.w.wallet.completed, [])
        self.assertIsNone(self.w.desk.store.get(o["pid"]))


class RefundCrashSweep(RefundBase):
    def test_a_crash_at_every_refund_point_pays_back_exactly_once(self):
        for point in REFUND_CRASH_POINTS:
            with self.subTest(point=point):
                self.w = DeskWorld(self)
                self.alice = self.w.alice
                start = self.alice.balance(self.w.asset)
                o = self.paid_but_unserved()
                addr = self.new_address()
                fired = []

                def hook(p, point=point, fired=fired):
                    if p == point and not fired:
                        fired.append(p)
                        raise Crash(p)
                self.w.desk.crash_hook = hook
                with self.assertRaises(Crash):
                    self.w.desk.refund(o["pid"], o["blinded"], addr, o["payment"])
                self.w.desk.crash_hook = None
                # the desk process is gone: a new one on the same files recovers, then the payer asks again
                desk = self.w.restart_desk()
                self.assertIn(desk.store.get(o["pid"])["state"], ("refunding", "refunded"), "no signing is possible any more")
                with self.assertRaises(Refused):
                    desk.purchase(o["pid"], o["payment"], o["blinded"])
                reply = desk.refund(o["pid"], o["blinded"], addr, o["payment"])
                self.take(reply, addr)
                self.assertEqual(self.alice.balance(self.w.asset), start, point)
                self.assertEqual(self.w.wallet.balance(self.w.asset), 0, point)
                again = desk.refund(o["pid"], o["blinded"], addr)
                self.assertEqual(again["refund"]["refs"], reply["refund"]["refs"])
                self.assertEqual(desk.store.get(o["pid"])["state"], "refunded")

    def test_recovery_alone_finishes_a_bound_refund(self):
        o = self.paid_but_unserved()
        addr = self.new_address()
        self.w.desk.crash_hook = lambda p: (_ for _ in ()).throw(Crash(p)) if p == "refund_after_bind" else None
        with self.assertRaises(Crash):
            self.w.desk.refund(o["pid"], o["blinded"], addr, o["payment"])
        desk = self.w.restart_desk()          # recover() runs at start
        self.assertEqual(desk.store.get(o["pid"])["state"], "refunded")
        self.take(desk.refund(o["pid"], o["blinded"], addr), addr)
        self.assertEqual(self.alice.balance(self.w.asset), self.start)


class BuyerRefunds(unittest.TestCase):
    def setUp(self):
        self.w = MultiDeskWorld(self, 2)
        self.bob = self.w.buyer()
        self.saves = 0

    def save(self):
        self.saves += 1

    def test_a_buyer_whose_desk_could_not_sign_is_refunded_and_the_other_desk_is_unaffected(self):
        with mock.patch.object(self.w.desks[0].witness, "sell_stamp", side_effect=Rejected("down")):
            out = buy_stamps(self.bob, self.save, self.w.S, 2)
        self.assertEqual(len(self.bob.stamps[self.w.witnesses[1].pk]), 2)
        self.assertNotIn(self.w.witnesses[0].pk, self.bob.stamps)
        self.assertEqual(len(out["errors"]), 1)
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 20)
        r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(r["errors"], [])
        self.assertEqual([x["refunded"] for x in r["refunds"]], [True])
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 10)       # only the served desk keeps its price
        self.assertEqual(self.w.desk_balance(0), 0)
        self.assertEqual(self.w.desk_balance(1), 10)
        # nothing left unfinished, and the buyer cannot be refunded a second time
        self.assertTrue(all(o.get("state") == "done" for o in self.bob.stamp_orders.values()))
        again = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(again["refunds"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 10)
        # and a later run buys the missing stamps normally
        out = buy_stamps(self.bob, self.save, self.w.S, 2, top_up=True)
        self.assertEqual(out["errors"], [])
        self.assertEqual([len(self.bob.stamps[x.pk]) for x in self.w.witnesses], [2, 2])

    def test_a_lost_refund_reply_is_repeated_with_the_same_address(self):
        with mock.patch.object(self.w.desks[0].witness, "sell_stamp", side_effect=Rejected("down")):
            buy_stamps(self.bob, self.save, self.w.S, 1)
        from sigil.stampdesk_client import Buyer
        real = Buyer._take_refund
        calls = []

        def lose(b, t, order, reply):
            calls.append(order["refund_address"])
            if len(calls) == 1:
                raise ValueError("reply lost")
            return real(b, t, order, reply)
        with mock.patch.object(Buyer, "_take_refund", lose):
            first = refund_stamps(self.bob, self.save, self.w.S)
            self.assertEqual(len(first["errors"]), 1)
            second = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(second["errors"], [])
        self.assertEqual(calls[0], calls[1])
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 5)   # one desk was served by the first run

    def test_a_payment_the_desk_never_saw_in_time_is_taken_late_and_refunded(self):
        """The buyer paid, then every desk was unreachable until the grace period ended."""
        from sigil.server import Unreachable
        from sigil.stampdesk_client import DeskClient
        real = DeskClient.call

        def down(client, method, body):
            if method == "purchase":
                raise Unreachable("desk down")
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", down):
            out = buy_stamps(self.bob, self.save, self.w.S, 1)
        self.assertEqual(len(out["errors"]), 2)
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 10)
        self.w.clock.advance(self.w.desks[0].quote_ttl + PAY_GRACE + 10)
        late = buy_stamps(self.bob, self.save, self.w.S, 1, resume_only=True)
        self.assertTrue(all(e.get("stuck") for e in late["errors"]), late["errors"])
        r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(r["errors"], [])
        self.assertEqual([x["refunded"] for x in r["refunds"]], [True, True])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)
        self.assertEqual((self.w.desk_balance(0), self.w.desk_balance(1)), (0, 0))

    def test_a_delivered_order_is_not_refunded_by_the_buyer(self):
        buy_stamps(self.bob, self.save, self.w.S, 1)
        self.assertEqual(refund_stamps(self.bob, self.save, self.w.S)["refunds"], [])


class RefundHome(unittest.TestCase):
    """The refund address's home (PAID_STAMPS 15.2): one the desk trusts, chosen by ``change_home`` or automatically."""

    def setUp(self):
        self.w = MultiDeskWorld(self, 1)
        self.bob = self.w.buyer()
        self.X = self.w.sim.create_constellation("elsewhere", 4)    # a constellation no desk trusts
        self.bob.trust(self.X)
        self.bob.home = self.X
        with mock.patch.object(self.w.desks[0].witness, "sell_stamp", side_effect=Rejected("down")):
            buy_stamps(self.bob, self.save, self.w.S, 1)
        self.assertEqual([o["state"] for o in self.bob.stamp_orders.values()], ["paid"])

    def save(self):
        pass

    def test_the_default_home_falls_back_to_one_the_desk_trusts(self):
        r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(r["errors"], [])
        self.assertEqual([x["refunded"] for x in r["refunds"]], [True])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)

    def test_an_explicit_change_home_is_used(self):
        r = refund_stamps(self.bob, self.save, self.w.S, change_home=self.w.H)
        self.assertEqual(r["errors"], [])
        order = next(iter(self.bob.stamp_orders.values()))
        self.assertTrue(order["refunded"])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)

    def test_an_untrusted_change_home_is_refused_before_anything_is_sent(self):
        from sigil.stampdesk_client import DeskClient
        with mock.patch.object(DeskClient, "call", side_effect=AssertionError("sent")) as call:
            r = refund_stamps(self.bob, self.save, self.w.S, change_home=self.X)
        refunds = [c for c in call.call_args_list if c.args and c.args[0] == "refund"]
        self.assertEqual(refunds, [])
        self.assertEqual(len(r["errors"]), 1)
        self.assertIn("nothing was sent", r["errors"][0]["error"])
        self.assertIsNone(next(iter(self.bob.stamp_orders.values())).get("refund_address"))
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 5)

    def test_no_acceptable_home_is_refused_clearly(self):
        from sigil.stampdesk_client import Buyer
        real = Buyer._check_desk

        def none_trusted(b, witness, client):
            info = real(b, witness, client)
            b.trusted[witness.pk] = {"f" * 64}
            return info
        with mock.patch.object(Buyer, "_check_desk", none_trusted):
            r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(len(r["errors"]), 1)
        self.assertIn("no refund address is possible", r["errors"][0]["error"])
        self.assertEqual(self.bob.balance(self.w.asset), 1000 - 5)

    def test_a_400_forgets_the_unbound_address_so_a_retry_can_choose_again(self):
        from sigil.stampdesk_client import DeskClient, DeskRefusal
        real = DeskClient.call

        def refuse(client, method, body):
            if method == "refund":
                raise DeskRefusal(400, "bad_request", "the refund address is at a constellation this desk does not trust")
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", refuse):
            r = refund_stamps(self.bob, self.save, self.w.S)
        self.assertEqual(r["errors"][0]["status"], 400)
        order = next(iter(self.bob.stamp_orders.values()))
        self.assertIsNone(order["refund_address"])
        again = refund_stamps(self.bob, self.save, self.w.S, change_home=self.w.H)
        self.assertEqual(again["errors"], [])
        self.assertEqual(self.bob.balance(self.w.asset), 1000)

    def test_a_409_keeps_the_recorded_address(self):
        from sigil.stampdesk_client import DeskClient, DeskRefusal
        real = DeskClient.call

        def conflict(client, method, body):
            if method == "refund":
                raise DeskRefusal(409, "conflict", "this purchase is being refunded to another address")
            return real(client, method, body)
        with mock.patch.object(DeskClient, "call", conflict):
            refund_stamps(self.bob, self.save, self.w.S)
        self.assertIsNotNone(next(iter(self.bob.stamp_orders.values()))["refund_address"])


if __name__ == "__main__":
    unittest.main()
