"""The CI integration matrix covers every tests/integration module exactly once (see tests/ci_parts.py)."""

import os
import re
import unittest

from tests import ci_parts

WORKFLOW = os.path.join(ci_parts.ROOT, ".github", "workflows", "test.yml")


class CiParts(unittest.TestCase):
    def test_every_module_in_exactly_one_part(self):
        self.assertEqual(ci_parts.problems(), [])

    def test_workflow_matrix_matches_parts(self):
        with open(WORKFLOW, encoding="utf-8") as f:
            text = f.read()
        block = re.search(r"\n  integration:\n(.*?)\n  [a-z]", text, re.S)
        self.assertIsNotNone(block, "no integration job in test.yml")
        parts = re.findall(r"- part:\s*(\S+)", block.group(1))
        self.assertEqual(sorted(parts), sorted(ci_parts.PARTS))
        self.assertIn("tests/ci_parts.py modules ${{ matrix.part }}", block.group(1))


if __name__ == "__main__":
    unittest.main()
