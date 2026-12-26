"""The local operator drills (testnet/drills.py): the fast mode, one constellation of four witnesses."""

import contextlib
import io
import json
import os
import tempfile
import unittest

from testnet.drills import Drills, main


class DrillTests(unittest.TestCase):
    def test_fast_mode_records_every_drill_and_the_lost_store_finding(self):
        with tempfile.TemporaryDirectory(prefix="sigil-drills-test-") as d:
            out = os.path.join(d, "drills.json")
            with contextlib.redirect_stdout(io.StringIO()) as shown:
                code = main(["--out", out, "--keep", os.path.join(d, "work")])
            with open(out) as f:
                record = json.load(f)
        failed = [(x["name"], x.get("error")) for x in record["drills"] if not x["passed"]]
        self.assertEqual((code, failed), (0, []), shown.getvalue())
        self.assertTrue(record["success"])
        self.assertEqual(record["schema_version"], 1)
        self.assertEqual([x["name"] for x in record["drills"]], [name for name, _, _ in Drills.DRILLS])
        self.assertEqual({x["gate"] for x in record["drills"]}, {"A1", "A4", "B2"})
        for x in record["drills"]:
            self.assertTrue(x["observations"], x["name"])
        # The finding: an explicit init-store on a lost store gives the old key an empty store.
        self.assertEqual([f["id"] for f in record["findings"]], ["lost-store-explicit-reinit"])
        self.assertTrue(record["findings"][0]["observed_forgot_vote"])
        quarantine = next(x for x in record["drills"] if x["name"] == "lost_store_quarantine")["observations"]
        self.assertTrue(any("refused by default" in o["step"] for o in quarantine), quarantine)
        self.assert_bond_drill(next(x for x in record["drills"] if x["name"] == "bond"))
        self.assert_paid_stamps_drill(next(x for x in record["drills"] if x["name"] == "paid_stamps"))

    def assert_bond_drill(self, drill):
        """The claim drill's evidence, and that the runbook lists exactly the commands it ran."""
        ev = drill["detail"]
        self.assertEqual(len(ev["bond_ids"]), 4)
        self.assertIn(ev["equivocator_bond"], ev["bond_ids"])
        self.assertEqual(len(ev["proof_sha256"]), 64)
        self.assertEqual(len(ev["claim_tid"]), 64)
        self.assertGreaterEqual(len(ev["auditor_signatures"]), 2)
        (asset, before), = ev["cover_before"].items()
        self.assertEqual((before, ev["cover_after"][asset]), (2000, 1000))   # 2q - n = 2 smallest, one bond gone
        self.assertFalse(any("--allow" in c or "--no-deep" in c for c in ev["commands"]))
        with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "docs", "OPERATOR_TESTNET.md")) as f:
            text = f.read()
        block = text.split("<!-- bond-drill:begin -->")[1].split("<!-- bond-drill:end -->")[0]
        lines = [ln.split(" > ")[0] for ln in block.strip().splitlines() if ln and not ln.startswith("```")]
        self.assertEqual(lines, [c.split(" > ")[0] for c in ev["commands"]], "docs/OPERATOR_TESTNET.md is not the drill")

    def assert_paid_stamps_drill(self, drill):
        """The paid-stamps drill's evidence, and that the runbook lists exactly the commands it ran."""
        ev = drill["detail"]
        price = ev["price"]
        self.assertEqual(len(ev["payment_tid"]), 64)
        self.assertEqual((ev["payment_outputs"], ev["paid"]), (4, 4 * 2 * price), "one payment, one output per desk")
        self.assertEqual(ev["desk_balances_after_first_purchase"], [2 * price] * 4)
        self.assertEqual(ev["desk_balances_final"], [4 * price] * 4, "the resumed desk was not paid twice")
        self.assertEqual(ev["starter"], [3] * 4)
        self.assertNotEqual(ev["payment_tid"], ev["second_payment_tid"])
        steps = " ".join(o["step"] for o in drill["observations"])
        for what in ("ONE payment transition", "the desk died mid-purchase", "no second charge", "stops cleanly on SIGTERM",
                     "preflight passed"):
            self.assertIn(what, steps)
        self.assertFalse(any("--no-desk-quote" in c or "--insecure" in c for c in ev["commands"]))
        with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "docs", "OPERATOR_TESTNET.md")) as f:
            text = f.read()
        block = text.split("<!-- stamps-drill:begin -->")[1].split("<!-- stamps-drill:end -->")[0]
        lines = [ln.split(" > ")[0] for ln in block.strip().splitlines() if ln and not ln.startswith("```")]
        self.assertEqual(lines, [c.split(" > ")[0] for c in ev["commands"]], "docs/OPERATOR_TESTNET.md is not the drill")

    def test_a_record_is_never_overwritten_and_names_are_checked(self):
        with tempfile.TemporaryDirectory(prefix="sigil-drills-test-") as d:
            out = os.path.join(d, "drills.json")
            with open(out, "w") as f:
                f.write("{}")
            for argv in (["--out", out], ["--out", os.path.join(d, "new.json"), "--only", "nonsense"]):
                with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                    main(argv)
            with open(out) as f:
                self.assertEqual(f.read(), "{}")


if __name__ == "__main__":
    unittest.main()
