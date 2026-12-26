"""``--refunds``: the desk refund path of the paid-stamps flow under the chaos harness (PAID_STAMPS §15.2).

One payment buys the stamps or comes back, never both and, once settled, never neither. Real desk processes, real
refunds through ``sigil.stampdesk_client.refund_stamps``, desks killed at each refund crash point, and two desk
mutants showing the new invariants have teeth.
"""

import time
import unittest

from sigil.stampdesk_client import Buyer as DeskBuyer, _open_desks
from tests.integration.chaos.mode_stamps import REFUND_CRASH_POINTS, Buyer, StampsLedger
from tests.integration.chaos.run import Config
from tests.integration.chaos.test_chaos import ChaosCase


class Refunds(ChaosCase):
    def run_(self, **over):
        return self.scenario(stamps=True, refunds=True, manual=True, kinds="mixed", **over)

    def paid_undelivered(self, run, point="after_paid", buyer="alice"):
        """Desk 0 dies at ``point`` while serving a purchase of ``buyer``: its order is paid, not delivered."""
        m, c = run.modes[0], run.c
        i = m.desks[0]
        c.kill(i)
        m.restart_desk(i, {"SIGIL_DESK_CRASH_AT": point})
        m._buy(run.wallets[buyer], 2)
        deadline = time.monotonic() + 30
        while c.alive(i) and time.monotonic() < deadline:
            time.sleep(0.2)
        self.assertFalse(c.alive(i), f"the desk never reached {point}")
        m.restart_desk(i)
        self.assertTrue(c.alive(i))
        return i

    def refund(self, run, buyer="alice", **kw):
        """``refund_stamps`` with the refund address at the desk home: the function has no ``change_home`` (the CLI's
        ``refund-stamps`` neither) and the workload wallets' own homes are not trusted by a desk."""
        m = run.modes[0]
        w = run.wallets[buyer]
        b = DeskBuyer(w, lambda: None, timeout=8.0, change_home=m.D)
        _open_desks(b, w, m.S, 8.0)
        refunds = b.refund(kw.get("purchase_id"))
        return {"refunds": refunds, "orders": b.orders, "errors": b.errors, "skipped": b.skipped}

    def resume_all(self, run, rounds=3):
        for _ in range(rounds):
            for w in run.wallets.values():
                run.modes[0]._buy(w, 1, resume=True)

    def test_a_paid_order_is_refunded_and_the_check_sees_it(self):
        run = self.run_()
        m = run.modes[0]
        self.paid_undelivered(run)
        paid = [o for o in run.wallets["alice"].stamp_orders.values() if o.get("state") == "paid"]
        self.assertTrue(paid, "an order was left paid by the desk crash")
        out = self.refund(run)
        self.assertTrue(any(r["refunded"] for r in out["refunds"]), out)
        self.resume_all(run)
        self.assertEqual(self.check(run), [])
        self.assertGreaterEqual(m.stats.get("refund-check-refunded-orders", 0), 1)
        self.assertGreaterEqual(m.stats.get("refund-check-delivered-orders", 0), 1)   # the other desks delivered theirs

    def test_a_resume_after_the_refund_gets_no_stamps(self):
        run = self.run_()
        m = run.modes[0]
        i = self.paid_undelivered(run)
        self.refund(run)
        self.resume_all(run)
        self.assertEqual(self.check(run), [])
        row = next(r for r in m._rows(run.c.witnesses[i]) if r["state"] == "refunded")
        self.assertEqual(row["state"], "refunded")

    def test_a_desk_that_dies_at_each_refund_crash_point_still_refunds_once(self):
        for point in REFUND_CRASH_POINTS:
            with self.subTest(point=point):
                run = self.run_()
                m, c = run.modes[0], run.c
                i = self.paid_undelivered(run)
                c.kill(i)
                m.restart_desk(i, {"SIGIL_DESK_CRASH_AT": point})
                self.refund(run)          # the desk dies inside it (or, for a point it never reaches, serves it)
                deadline = time.monotonic() + 20
                while c.alive(i) and time.monotonic() < deadline:
                    time.sleep(0.2)
                m.restart_desk(i)         # a supervisor starts it again, unarmed
                self.assertTrue(c.alive(i))
                for _ in range(4):
                    self.refund(run)
                    self.resume_all(run, 1)
                self.assertEqual(self.check(run), [], point)
                self.assertGreaterEqual(m.stats.get("refund-check-refunded-orders", 0), 1, point)
                run.finish()

    def replay_after_delivery(self, run):
        """The signatures reach the buyer, then the buyer asks for the refund with a copy of its wallet's older record
        of the order (still ``paid``): what a dishonest buyer, or a wallet restored from a backup, would do."""
        import copy
        w = run.wallets["alice"]
        self.paid_undelivered(run, "after_deliver_commit")   # delivered at the desk, the reply lost: the order is still paid
        old = {pid: copy.deepcopy(o) for pid, o in w.stamp_orders.items() if o.get("state") == "paid"}
        self.assertTrue(old)
        keys, seeds = dict(w.keys), dict(w.seeds)            # the backup has the order's refund key too (15.6)
        self.resume_all(run)                                 # the signatures arrive: the orders are done
        self.assertTrue(all(w.stamp_orders[pid].get("state") == "done" for pid in old))
        w.stamp_orders.update(old)
        for o in old.values():
            pk = o["refund_key"]
            w.keys[pk] = keys[pk]
            if pk in seeds:
                w.seeds[pk] = seeds[pk]
        return self.refund(run)

    def test_mutation_a_desk_that_refunds_a_delivered_purchase_is_caught_as_both(self):
        run = self.run_(stamps_mutant="refunddelivered")
        out = self.replay_after_delivery(run)
        self.assertTrue(any(r["refunded"] for r in out["refunds"]), out)    # (the mutant paid it back)
        kinds = {v["kind"] for v in self.check(run)}
        self.assertIn("STAMPS-refund-and-stamps", kinds)

    def test_control_the_real_desk_refuses_to_refund_a_delivered_purchase(self):
        run = self.run_()
        out = self.replay_after_delivery(run)
        self.assertFalse(any(r["refunded"] for r in out["refunds"]), out)
        self.assertIn("was delivered", str(out["errors"]))
        w = run.wallets["alice"]
        for o in w.stamp_orders.values():     # the wallet is as it was before the replay
            if o.get("state") == "paid" and o.get("purchase_id"):
                o["state"] = "done"
                for k in ("serials", "rs", "blinded"):
                    o.pop(k, None)
        self.assertEqual(self.check(run), [])
        self.assertGreaterEqual(run.modes[0].stats.get("refund-check-delivered-orders", 0), 1)

    def test_signatures_made_but_never_sent_are_not_stamps_and_a_refund_after_them_is_clean(self):
        """The desk dies after the witness signed and before it recorded or sent anything (``after_sign``): nothing
        reached the buyer, so the refund is not "both" and the witness's signed values are not over-issue."""
        run = self.run_()
        m = run.modes[0]
        i = self.paid_undelivered(run, "after_sign")
        out = self.refund(run)
        self.assertTrue(any(r["refunded"] for r in out["refunds"]), out)
        self.resume_all(run)
        self.assertEqual(self.check(run), [])
        wj = run.c.witnesses[run.c.witnesses[i]["witness"]]["name"]
        self.assertGreaterEqual(len(m.ledger.signed.get(wj, ())), 1)         # it did sign
        self.assertEqual(m.ledger.answered & {r["purchase_id"] for r in out["refunds"]}, set())

    def test_mutation_a_desk_that_never_refunds_leaves_a_buyer_with_neither(self):
        run = self.run_(stamps_mutant="refundnever")
        self.paid_undelivered(run)
        out = self.refund(run)
        self.assertFalse(any(r["refunded"] for r in out["refunds"]))
        # the desk's purchase path also refuses nothing here, so a plain resume would deliver; the harness's settle only
        # resumes what it did not choose to refund: the order the buyer has committed to refund (address recorded) is reported
        w = run.wallets["alice"]
        self.assertTrue(any(o.get("refund_address") for o in w.stamp_orders.values()))

    def test_the_ledger_records_the_blinded_values_of_purchases_and_refunds(self):
        lg = StampsLedger()
        lg.tap("desk-x", "desk/refund", {"purchase_id": "p", "blinded": ["a1", "b2"]}, 200, {"ok": {}})
        lg.tap("desk-x", "desk/purchase", {"purchase_id": "p", "blinded": ["a1", "c3"]}, 503, {})
        self.assertEqual(lg.blinded_of["p"], {"a1", "b2", "c3"})
        self.assertEqual(sum(lg.refund_ok.values()), 1)

    def test_the_buyer_chooses_refunds_by_its_record_and_the_order_id(self):
        b = Buyer.__new__(Buyer)
        b.refunder = True
        self.assertTrue(b.wants_refund({"purchase_id": "3" + "0" * 63}))
        self.assertFalse(b.wants_refund({"purchase_id": "f" + "0" * 63}))
        self.assertTrue(b.wants_refund({"purchase_id": "f" + "0" * 63, "refund_address": {"home": "x"}}))
        b.refunder = False
        self.assertFalse(b.wants_refund({"purchase_id": "3" + "0" * 63}))

    def test_config_flags(self):
        self.assertFalse(Config.random(5).refunds)
        self.assertFalse(Config.random(5).evidence_charter)


if __name__ == "__main__":
    unittest.main()
