"""Checks the worksheet's arithmetic and scenario input, not protocol safety."""

from decimal import Decimal, localcontext
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from research.economics import evaluate


def member(name, bond, price="1", gate=True):
    row = {"id": name, "assumed_collectible_bond": bond,
           "paid_stamp_gate": gate, "stamp_price": price,
           "variable_sale_cost": "0.1", "variable_spend_cost": "0.2",
           "allocated_fixed_cost_per_stamp": "0.3"}
    if bond != "0":
        row["bond_id"] = f"bond-{name}"
    return row


class EconomicsWorksheetTests(unittest.TestCase):
    def test_cli_preserves_unquoted_decimal_inputs(self):
        script = Path(__file__).resolve().parents[1] / "research" / "economics.py"
        base = {"witnesses": [member("A", "50")], "max_concurrent_loss": "40.000000000000001"}
        text = json.dumps(base)
        with tempfile.TemporaryDirectory() as directory:
            scenario = Path(directory) / "scenario.json"
            for token in ('"40.000000000000001"', '40.000000000000001', '40000000000000001e-15'):
                with self.subTest(token=token):
                    scenario.write_text(text.replace('"40.000000000000001"', token), encoding="utf-8")
                    result = json.loads(subprocess.check_output([sys.executable, str(script), str(scenario)]))
                    self.assertEqual(result["max_concurrent_loss"], "40.000000000000001")
                    self.assertEqual(result["collateral_minus_exposure"], "9.999999999999999")
            for token in ("1e1000000", "1e1000000000000000000000"):
                with self.subTest(token=token):
                    scenario.write_text(text.replace('"40.000000000000001"', token), encoding="utf-8")
                    result = subprocess.run([sys.executable, str(script), str(scenario)], capture_output=True, text=True)
                    self.assertEqual(result.returncode, 2)
                    self.assertEqual(result.stdout, "")
                    self.assertIn("decimal arithmetic range", result.stderr)

    def test_cli_preserves_small_deficits_and_rejects_impractical_precision(self):
        script = Path(__file__).resolve().parents[1] / "research" / "economics.py"
        witness = member("A", "0." + "9" * 29)
        witness.update(variable_sale_cost="1", variable_spend_cost="1e-28", allocated_fixed_cost_per_stamp="0")
        scenario = {"witnesses": [witness], "max_concurrent_loss": "1"}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "scenario.json"
            path.write_text(json.dumps(scenario), encoding="utf-8")
            report = json.loads(subprocess.check_output([sys.executable, str(script), str(path)]))
            self.assertEqual(Decimal(report["collateral_minus_exposure"]), Decimal("-1e-29"))
            self.assertEqual(Decimal(report["stamp_rows"][0]["effective_margin_per_redeemed_stamp"]), Decimal("-1e-28"))

            witness["variable_spend_cost"] = "1e-999999"
            path.write_text(json.dumps(scenario), encoding="utf-8")
            cmd = subprocess.run([sys.executable, str(script), str(path)], capture_output=True, text=True)
            self.assertEqual(cmd.returncode, 2)
            self.assertEqual(cmd.stdout, "")
            self.assertIn("arithmetic range or precision", cmd.stderr)

    def test_exact_margin_is_independent_of_callers_precision(self):
        witness = member("A", "1")
        witness.update(variable_sale_cost="1", variable_spend_cost="1e-27", allocated_fixed_cost_per_stamp="0")
        with localcontext() as caller:
            caller.prec = 2
            row = evaluate({"witnesses": [witness], "max_concurrent_loss": "1"})["stamp_rows"][0]
            self.assertEqual(Decimal(row["effective_margin_per_redeemed_stamp"]), Decimal("-1e-27"))
            self.assertEqual(caller.prec, 2)

    def test_cli_rejects_duplicate_json_keys_before_calculating(self):
        scenarios = (
            ('{"max_concurrent_loss":"100","max_concurrent_loss":"1","witnesses":[]}',
             "max_concurrent_loss"),
            ('{"max_concurrent_loss":"10","witnesses":[{"id":"A",'
             '"assumed_collectible_bond":"0","assumed_collectible_bond":"50"}]}',
             "assumed_collectible_bond"),
        )
        script = Path(__file__).resolve().parents[1] / "research" / "economics.py"
        with tempfile.TemporaryDirectory() as directory:
            scenario = Path(directory) / "scenario.json"
            for contents, duplicate in scenarios:
                with self.subTest(duplicate=duplicate):
                    scenario.write_text(contents, encoding="utf-8")
                    completed = subprocess.run(
                        [sys.executable, str(script), str(scenario)],
                        capture_output=True, text=True, check=False,
                    )
                    self.assertEqual(completed.returncode, 2)
                    self.assertEqual(completed.stdout, "")
                    self.assertIn(f"duplicate JSON key: {duplicate}", completed.stderr)

    def test_uses_cheapest_quorum_intersection(self):
        result = evaluate({"max_concurrent_loss": "29", "witnesses": [
            member("a", "10"), member("b", "20"),
            member("c", "30"), member("d", "40")]})
        self.assertEqual((result["f"], result["q"], result["minimum_quorum_intersection"]), (1, 3, 2))
        self.assertIn("one charter membership/version", result["intersection_scope"])
        self.assertEqual(result["least_assumed_collectible_bonds"], ["a", "b"])
        self.assertEqual(result["assumed_collectible_collateral_floor"], "30")
        self.assertEqual(result["collateral_minus_exposure"], "1")
        self.assertEqual(result["stamp_rows"][0]["estimated_cost_per_redeemed_stamp"], "0.6")
        self.assertEqual(result["stamp_rows"][0]["effective_revenue_per_redeemed_stamp"], "1")
        self.assertEqual(result["stamp_rows"][0]["effective_margin_per_redeemed_stamp"], "0.4")

    def test_open_sale_is_reported_even_with_nominal_price(self):
        result = evaluate({"max_concurrent_loss": "0", "witnesses": [member("a", "0", gate=False)]})
        row = result["stamp_rows"][0]
        self.assertTrue(row["sale_is_open"])
        self.assertEqual(row["stamp_price"], "1")
        self.assertEqual(row["effective_revenue_per_redeemed_stamp"], "0")
        self.assertEqual(row["effective_margin_per_redeemed_stamp"], "-0.6")

    def test_rejects_duplicate_members_and_negative_amounts(self):
        with self.assertRaisesRegex(ValueError, "unique"):
            evaluate({"max_concurrent_loss": "1", "witnesses": [member("a", "1"), member("a", "2")]})
        with self.assertRaisesRegex(ValueError, "non-negative"):
            evaluate({"max_concurrent_loss": "1", "witnesses": [member("a", "-1")]})

    def test_positive_bond_requires_nonempty_id(self):
        witness = member("a", "10")
        del witness["bond_id"]
        with self.assertRaisesRegex(ValueError, "a.bond_id is required"):
            evaluate({"max_concurrent_loss": "0", "witnesses": [witness]})
        witness["bond_id"] = "  "
        with self.assertRaisesRegex(ValueError, "a.bond_id must be a non-empty string"):
            evaluate({"max_concurrent_loss": "0", "witnesses": [witness]})

    def test_rejects_duplicate_positive_bond_ids(self):
        witnesses = [member("a", "10"), member("b", "20")]
        witnesses[1]["bond_id"] = " bond-a "
        with self.assertRaisesRegex(ValueError, "duplicate positive bond_id: bond-a"):
            evaluate({"max_concurrent_loss": "0", "witnesses": witnesses})

    def test_distinct_positive_bonds_and_zero_allocation(self):
        witnesses = [member("a", "10"), member("b", "20"),
                     member("c", "0"), member("d", "0")]
        witnesses[3]["bond_id"] = "bond-a"  # A shared bond is counted only for a.
        result = evaluate({"max_concurrent_loss": "5", "witnesses": witnesses})
        self.assertEqual(result["assumed_collectible_collateral_floor"], "0")
        self.assertEqual(result["least_assumed_collectible_bonds"], ["c", "d"])


if __name__ == "__main__":
    unittest.main()
