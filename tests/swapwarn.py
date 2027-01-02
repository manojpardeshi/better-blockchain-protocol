"""Tests of the experimental swap code call it through here, so the warning is filtered explicitly
(inside the call) instead of globally; ``tests/test_swap_experimental.py`` checks it is emitted."""

import warnings

from sigil.swap import ExperimentalSwapWarning, atomic_swap


def atomic_swap_quiet(*args, **kwargs):
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", ExperimentalSwapWarning)
        return atomic_swap(*args, **kwargs)
