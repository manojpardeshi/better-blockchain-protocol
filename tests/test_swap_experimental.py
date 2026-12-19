"""Swaps are experimental and outside the v1 scope: using one must say so."""

import unittest
import warnings

from sigil import Network, Wallet
from sigil import swap as swap_module
from sigil.swap import ExperimentalSwapWarning, atomic_swap


class SwapIsExperimental(unittest.TestCase):
    def test_docstring_marks_it_unsupported(self):
        self.assertIn("EXPERIMENTAL", swap_module.__doc__)
        self.assertIn("NOT SUPPORTED", swap_module.__doc__)

    def test_atomic_swap_warns_with_its_own_category(self):
        net = Network()
        x = net.create_constellation("orion")
        alice, bob = Wallet("alice", net, x), Wallet("bob", net, x)
        usd, gold = alice.issue("USD", 100), bob.issue("GOLD", 10)
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            atomic_swap(alice, usd, 10, bob, gold, 1)
        swaps = [w for w in caught if issubclass(w.category, ExperimentalSwapWarning)]
        self.assertEqual(len(swaps), 1)
        self.assertIn("experimental", str(swaps[0].message))
        self.assertTrue(swaps[0].filename.endswith("test_swap_experimental.py"))  # points at the caller


if __name__ == "__main__":
    unittest.main()
