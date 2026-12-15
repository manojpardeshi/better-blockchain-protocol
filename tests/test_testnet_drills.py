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
        self.assertEqual({x["gate"] for x in record["drills"]}, {"A1", "A4"})
        for x in record["drills"]:
            self.assertTrue(x["observations"], x["name"])
        # The finding: without --require-existing-store a lost store rejoins silently and forgets votes.
        self.assertEqual([f["id"] for f in record["findings"]], ["lost-store-silent-rejoin"])
        self.assertTrue(record["findings"][0]["observed_forgot_vote"])
        quarantine = record["drills"][-1]["observations"]
        self.assertTrue(any("refuses to start" in o["step"] for o in quarantine), quarantine)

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
