"""Scenario: stamps are sold only through desks (docs/design/PAID_STAMPS.md), on a mixed Rust and Python constellation.

A home constellation H (no stamps) is where the desks are paid. S is stamp-requiring: two Rust and two Python
witnesses, each with its own desk process. The wallets are real CLI processes.
"""

import json
import unittest

from sigil import wallet_store
from sigil.server import RemoteWitness
from sigil.witness import Rejected
from tests.integration.desk_harness import DeskFleet
from tests.integration.harness import MIXED, IntegrationCase


class StampDeskTests(IntegrationCase):
    PRICE = 5

    def build(self, *, starter_count: int = 3, extra_env: dict | None = None):
        c = self.c
        self.H, hidx = c.constellation("home", ["python"] * 4)
        home_dir = self.write_directory({self.H: c.urls(hidx)}, path=self.file("home-directory.json"))
        self.write_directory({self.H: c.urls(hidx)})
        self.cli("alice", "init", "--home", self.H, "--name", "alice")
        self.usd = self.cli("alice", "issue", "USD", "1000")["asset"]
        self.S, self.sidx = c.constellation("stamped", MIXED, extra={"rust": ["--stamps"], "python": ["--stamps"]},
                                            start=False)
        self.write_directory({self.H: c.urls(hidx), self.S: c.urls(self.sidx)})
        self.fleet = DeskFleet(self, self.S, self.sidx, self.H, home_dir, self.usd, self.PRICE,
                               run_directory=self.directory_file,
                               starter_count=starter_count, extra_env=extra_env)
        self.fleet.setup()

    def move_to_stamped(self, who: str, amount: int) -> None:
        """Pay ``who`` an address at S (stamps are needed only to spend what lives at S)."""
        self.cli(who, "trust", self.S)
        addr = self.cli(who, "address", "--home", self.S)
        path = self.file(f"addr-{who}-s.json")
        with open(path, "w") as f:
            json.dump(addr, f)
        out = self.file(f"self-{who}.json")
        self.cli(who, "pay", path, self.usd, amount, "--out", out)
        self.cli(who, "receive", out)

    def test_sell_stamp_is_closed_to_the_public(self):
        self.build()
        for i in self.sidx:
            w = RemoteWitness(self.c.url(i))
            with self.assertRaises(Rejected) as e:
                w.sell_stamp(2)
            self.assertIn("admin", str(e.exception))

    def test_cli_buys_from_desks_and_pays_in_the_stamped_constellation(self):
        self.build()
        self.cli("bob", "init", "--home", self.S, "--name", "bob")
        out = self.cli("alice", "buy-stamps", self.S, "2")
        self.assertEqual(out["errors"], [], out)
        self.assertEqual(sorted(out["stamps"].values()), [2, 2, 2, 2])
        self.assertEqual(out["spent"], {self.usd: 4 * 2 * self.PRICE})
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

    def desk_wallets(self) -> dict:
        with open(self.fleet.passphrase_file) as f:
            pw = f.read().strip()
        return {name: wallet_store.load(d["wallet"], self.net(), pw) for name, d in
                ((d["name"], d) for d in self.fleet.desks.values())}

    def cli_desk_balance(self, d) -> int:
        import subprocess
        import sys
        from tests.integration.harness import ROOT, _env
        with open(self.fleet.passphrase_file) as f:
            pw = f.read().strip()
        code = ("import sys;from sigil import wallet_store;from sigil.network import Network;"
                "w=wallet_store.load(sys.argv[1],Network(),sys.argv[2]);print(w.balance(sys.argv[3]))")
        r = subprocess.run([sys.executable, "-c", code, d["wallet"], pw, self.usd], cwd=ROOT, env=_env(),
                           capture_output=True, text=True)
        return int(r.stdout.strip())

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
