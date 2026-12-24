"""Scenario: stamps are sold only through desks (docs/design/PAID_STAMPS.md), on a mixed Rust and Python constellation.

A home constellation H (no stamps) is where the desks are paid. S is stamp-requiring: two Rust and two Python
witnesses, each with its own desk process. The wallets are real CLI processes.
"""

import unittest

from sigil.server import RemoteWitness
from sigil.witness import Rejected
from tests.integration.desk_harness import DeskCase


class StampDeskTests(DeskCase):
    PRICE = 5

    def test_sell_stamp_is_closed_to_the_public(self):
        self.build()
        for i in self.sidx:
            w = RemoteWitness(self.c.url(i))
            with self.assertRaises(Rejected) as e:
                w.sell_stamp(2)
            self.assertIn("admin", str(e.exception))

    def test_every_witness_signs_its_desk_advertisement_rust_and_python_alike(self):
        """The Python buyer verifies the Rust witness's signature over the same bytes (sigil/advert.py)."""
        import time
        self.build()
        for i in self.sidx:
            w = RemoteWitness(self.c.url(i))
            self.assertIsNotNone(w.desk_auth, f"witness {i} did not sign its advertisement")
            self.assertIsNone(w.desk_problem(int(time.time())), self.c.url(i))
            tampered = dict(w.desk, amount=w.desk["amount"] + 1)
            w.desk = tampered
            self.assertIn("signature", w.desk_problem(int(time.time())))

    def test_every_witness_answers_a_buyers_challenge_rust_and_python_alike(self):
        """``/v0/info?nonce=``: the reply signs the nonce; without one, or with a bad one, it is as before."""
        import secrets
        self.build()
        for i in self.sidx:
            w = RemoteWitness(self.c.url(i))
            self.assertIsNone(w.challenge_desk(), f"witness {i} did not answer")
            nonce = secrets.token_hex(32)
            self.assertEqual(w._get(f"info?x=1&nonce={nonce}")["desk_fresh"]["nonce"], nonce, self.c.url(i))
            for query in ("", "?nonce=", "?nonce=" + "AB" * 32, "?nonce=" + "a" * 63, "?other=1"):
                self.assertNotIn("desk_fresh", w._get("info" + query), (self.c.url(i), query))

    def test_cli_buys_from_desks_and_pays_in_the_stamped_constellation(self):
        self.build()
        self.cli("bob", "init", "--home", self.S, "--name", "bob")
        out = self.cli("alice", "buy-stamps", self.S, "2")
        self.assertEqual(out["errors"], [], out)
        self.assertEqual(sorted(out["stamps"].values()), [2, 2, 2, 2])
        self.assertEqual(out["spent"], {self.usd: 4 * 2 * self.PRICE})
        (payment,) = out["payments"]   # one transition pays the four desks (PAID_STAMPS section 9)
        self.assertEqual((payment["outputs"], payment["amount"]), (4, 4 * 2 * self.PRICE))
        self.assertEqual(self.cli("alice", "balance", self.usd)[self.usd], 1000 - 40)
        # The desks were paid: each holds its price (read the desk wallets read-only).
        for d in self.fleet.desks.values():
            self.assertEqual(self.cli_desk_balance(d), 2 * self.PRICE)
        self.move_to_stamped("alice", 960)
        pay, _ = self.cli_pay("alice", "bob", self.usd, 10)
        self.cli("bob", "receive", pay)
        self.assertEqual(self.cli("bob", "balance", self.usd)[self.usd], 10)
        # The payment spent one stamp at every witness of S.
        self.assertEqual(sorted(self.cli("alice", "buy-stamps", self.S, "1", "--resume")["stamps"].values()), [1] * 4)
        self.check_invariants({"alice": self.load_wallet("alice"), "bob": self.load_wallet("bob"), **self.desk_wallets()})

    def test_starter_allowance_bootstraps_a_wallet_with_no_stamps(self):
        self.build(starter_count=5)
        self.cli("bob", "init", "--home", self.S, "--name", "bob")
        self.move_to_stamped("alice", 1000)                     # alice's coin lives at S: spending it needs stamps
        out = self.cli("alice", "buy-stamps", self.S, "5", "--starter")
        self.assertEqual((out["errors"], sorted(out["stamps"].values())), ([], [5, 5, 5, 5]))
        self.assertEqual(out["spent"], {})
        out = self.cli("alice", "buy-stamps", self.S, "1")
        self.assertEqual(out["errors"], [], out)
        pay, _ = self.cli_pay("alice", "bob", self.usd, 10)
        self.cli("bob", "receive", pay)
        self.assertEqual(self.cli("bob", "balance", self.usd)[self.usd], 10)
        self.check_invariants({"alice": self.load_wallet("alice"), "bob": self.load_wallet("bob"), **self.desk_wallets()})
        # The allowance is per client key and window: asking again is refused with a retry time.
        out = self.cli("alice", "buy-stamps", self.S, "1", "--starter")
        self.assertEqual({e["status"] for e in out["errors"]}, {403})


if __name__ == "__main__":
    unittest.main()
