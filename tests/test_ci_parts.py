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

    def test_every_old_daemon_test_has_a_pinned_build(self):
        """A test that needs an older binary and is not listed in OLD_WITNESS would be skipped in CI for good."""
        pinned = set()
        for commit, tests in ci_parts.OLD_WITNESS.items():
            self.assertRegex(commit, r"^[0-9a-f]{40}$")
            pinned.update(tests)
        need = set()
        for module in ci_parts.modules_on_disk():
            with open(os.path.join(ci_parts.ROOT, *module.split(".")) + ".py", encoding="utf-8") as f:
                source = f.read()
            for found in re.finditer(
                    r'skipUnless\(os\.environ\.get\("SIGIL_OLD_WITNESS_BIN"\).*?\nclass (\w+)', source, re.S):
                need.add(f"{module}.{found.group(1)}")
        self.assertEqual(pinned, need)
        with open(WORKFLOW, encoding="utf-8") as f:
            self.assertIn("tests/old_witness.py test", f.read())


if __name__ == "__main__":
    unittest.main()
