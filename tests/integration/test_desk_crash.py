"""Crash matrix of the stamp desk (docs/design/PAID_STAMPS.md section 5): kill the desk process at each persisted step.

``SIGIL_DESK_CRASH_AT`` makes the desk SIGKILL itself at a named point. Each case runs a CLI ``buy-stamps``
against such a desk, restarts the desk, runs the command again, and requires the stamps, exactly one charge
and a conserved supply.
"""

import unittest

from tests.integration.desk_harness import DeskCase


class DeskCrashTests(DeskCase):
    PRICE = 7

    def crash_case(self, point: str, kinds: list):
        self.build(kinds=kinds, extra_env={"SIGIL_DESK_CRASH_AT": point})
        self.cli("bob", "init", "--home", self.S, "--name", "bob")
        # The desk kills itself at ``point``: the buyer sees an error, never a half-charged success.
        out = self.cli("alice", "buy-stamps", self.S, "2")
        self.assertTrue(out["errors"], out)
        self.assertLess(sum(out["stamps"].values()), 2 * len(self.sidx))
        for i in self.sidx:
            self.fleet.restart_desk(i, env={"SIGIL_DESK_CRASH_AT": ""})
        out = self.cli("alice", "buy-stamps", self.S, "2")
        self.assertEqual(out["errors"], [], out)
        self.assertEqual(sorted(out["stamps"].values()), [2] * len(self.sidx))
        charged = 2 * self.PRICE * len(self.sidx)
        self.assertEqual(self.cli("alice", "balance", self.usd)[self.usd], 1000 - charged)
        for d in self.fleet.desks.values():
            self.assertEqual(self.cli_desk_balance(d), 2 * self.PRICE)
        again = self.cli("alice", "buy-stamps", self.S, "2", "--resume")
        self.assertEqual((again["errors"], again["orders"]), ([], []), "nothing is left to resume")
        self.check_invariants({"alice": self.load_wallet("alice"), "bob": self.load_wallet("bob"),
                               **self.desk_wallets()})


def _case(point):
    def test(self):
        self.crash_case(point, ["python"])
    return test


for _point in ("after_quote_address", "after_quote_insert", "after_bind", "after_receive_save", "after_paid",
               "after_sign", "after_deliver_commit"):
    setattr(DeskCrashTests, f"test_crash_at_{_point}", _case(_point))

# One payment for several desks, every desk killed at the same point: the payment is final, each desk's order resumes.
for _point in ("after_receive_save", "after_paid", "after_sign"):
    setattr(DeskCrashTests, f"test_three_desks_crash_at_{_point}", lambda self, p=_point: self.crash_case(p, ["python"] * 3))


if __name__ == "__main__":
    unittest.main()
