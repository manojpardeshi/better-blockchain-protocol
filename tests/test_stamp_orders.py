"""Client-side pieces of paid stamps: payment_outputs_many and the wallet's stamp orders (design tests C1-C3)."""

import json
import os
import tempfile
import unittest

from sigil import Network, Wallet, model, wallet_store


class PaymentOutputsManyTests(unittest.TestCase):
    def setUp(self):
        self.sim = Network()
        self.H = self.sim.create_constellation("h", 4)
        self.alice = Wallet("alice", self.sim, self.H)
        self.usd = self.alice.issue("USD", 100)
        self.a, self.b = Wallet("a", self.sim, self.H).address(), Wallet("b", self.sim, self.H).address()

    def test_conserves_value_with_one_change(self):
        """C1"""
        refs, outputs = self.alice.payment_outputs_many(self.usd, [(self.a, 10), (self.b, 25)])
        self.assertEqual([o["amount"] for o in outputs], [10, 25, 65])
        self.assertEqual(sum(o["amount"] for o in outputs), 100)
        self.assertEqual([o["lock"] for o in outputs[:2]], [self.a["lock"], self.b["lock"]])
        tid = self.alice.transact(refs, outputs)
        self.assertEqual(self.alice.balance(self.usd), 65)
        self.assertEqual(model.ref(tid, 0)["i"], 0)

    def test_exact_cover_has_no_change_and_refs_are_checked(self):
        refs, outputs = self.alice.payment_outputs_many(self.usd, [(self.a, 100)])
        self.assertEqual(len(outputs), 1)
        with self.assertRaises(ValueError):
            self.alice.payment_outputs_many(self.usd, [(self.a, 101)])
        with self.assertRaises(ValueError):
            self.alice.payment_outputs_many(self.usd, [(self.a, 101)], refs=refs)
        for bad in ([], [(self.a, 0)], [(self.a, -1)], [(self.a, True)]):
            with self.assertRaises(ValueError):
                self.alice.payment_outputs_many(self.usd, bad)
        other = self.alice.issue("EUR", 5)
        with self.assertRaises(ValueError):
            self.alice.payment_outputs_many(other, [(self.a, 1)], refs=refs)


class StampOrderStoreTests(unittest.TestCase):
    def setUp(self):
        self.sim = Network()
        self.H = self.sim.create_constellation("h", 4)
        self.dir = tempfile.mkdtemp()
        self.addCleanup(__import__("shutil").rmtree, self.dir, True)

    def test_stamp_orders_roundtrip_in_wallet_store(self):
        """C2"""
        w = Wallet("w", self.sim, self.H)
        w.stamp_orders["ab" * 32] = {"state": "quoted", "serials": ["x"], "rs": ["1f"], "quote": None}
        wallet_store.save(w, self.dir)
        self.assertEqual(wallet_store.load(self.dir, self.sim).stamp_orders, w.stamp_orders)

    def test_old_wallet_without_stamp_orders_loads(self):
        """C3"""
        w = Wallet("w", self.sim, self.H)
        wallet_store.save(w, self.dir)
        path = os.path.join(self.dir, "state.json")
        with open(path) as f:
            state = json.load(f)
        del state["stamp_orders"]
        with open(path, "w") as f:
            json.dump(state, f)
        self.assertEqual(wallet_store.load(self.dir, self.sim).stamp_orders, {})
        state["stamp_orders"] = []
        with open(path, "w") as f:
            json.dump(state, f)
        with self.assertRaises(Exception):
            wallet_store.load(self.dir, self.sim)


if __name__ == "__main__":
    unittest.main()
