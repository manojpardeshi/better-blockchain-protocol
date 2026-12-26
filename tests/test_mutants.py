"""Permanent mutation check: with a first-pass fix switched off in memory, its regression test must fail.

Each mutant runs in a child process (``python -m tests.mutants NAME TEST_ID``), so nothing leaks into this
run and nothing on disk changes. A mutant that survives means the named test no longer guards its fix.
"""

import os
import subprocess
import sys
import unittest

from tests.mutants import MUTANTS

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class MutantsAreCaught(unittest.TestCase):
    def test_every_mutant_is_caught_by_its_test(self):
        env = dict(os.environ, PYTHONPATH=ROOT)
        for name, (finding, _apply, test_id) in MUTANTS.items():
            with self.subTest(mutant=name, finding=finding):
                done = subprocess.run([sys.executable, "-m", "tests.mutants", name, test_id], cwd=ROOT, env=env,
                                      capture_output=True, text=True, timeout=300)
                self.assertIn(f"{name}: ran", done.stdout, f"{name} did not apply: {done.stderr[-800:]}")
                self.assertEqual(done.returncode, 1, f"{name} survived or broke: {done.stdout}{done.stderr[-800:]}")


if __name__ == "__main__":
    unittest.main()
