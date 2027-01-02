"""Deliberately broken bond auditors, to show the bond mode's checks have teeth.

    python -m tests.integration.chaos.auditor_mutant <mutation> run --key ... (``sigil.auditor run`` arguments)

The real ``sigil.auditor`` runs with one thing patched in memory (the product source is never edited):

* ``secondclaim``: the auditor signs a second, different claim of a bond while an earlier one is still live
  (BOND-4 forgotten). The ledger of the bond mode must report ``BOND-auditor-second-claim``.
* ``forget``: the signed-claims table lives in memory only, so a restart forgets which claim was signed
  (the auditor state lost on restart that allows a second claim): the same violation, after a kill.
* ``anyproof``: any pair of votes counts as an equivocation proof (no signature, witness or conflict
  check): ``BOND-honest-witness-convicted`` when it signs a claim accusing an honest witness.
* ``nopolicy``: the payout is not held to the policy (50/50 is accepted next to 10/90): ``BOND-wrong-payout``.
"""

import inspect
import sys
import textwrap

from sigil import auditor as auditor_mod


def _patch_sign(old: str, new: str) -> None:
    src = textwrap.dedent(inspect.getsource(auditor_mod.Auditor._sign))
    if src.count(old) != 1:
        raise SystemExit(f"auditor mutant: {old!r} occurs {src.count(old)} times in Auditor._sign")
    ns: dict = {}
    exec(compile(src.replace(old, new), auditor_mod.__file__, "exec"), vars(auditor_mod), ns)
    auditor_mod.Auditor._sign = ns["_sign"]


def secondclaim() -> None:
    _patch_sign("elif row[1] is not None and now > row[1] + self.max_skew:", "elif True:")


def forget() -> None:
    real = auditor_mod.Auditor.__init__

    def __init__(self, key, network, policy, db_path, **kw):
        import os
        import tempfile
        # a fresh, empty database at every start: what was signed before a restart is forgotten
        real(self, key, network, policy, os.path.join(tempfile.mkdtemp(), "auditor.db"), **kw)

    auditor_mod.Auditor.__init__ = __init__


def anyproof() -> None:
    auditor_mod.Auditor._proof_is_real = lambda self, proof, info: None
    auditor_mod.Auditor._real_conflict = lambda self, proof: None


def nopolicy() -> None:
    real = auditor_mod.payout

    def payout(amount, bps):   # a fair-looking half and half, whatever the policy says
        return amount // 2, amount - amount // 2

    auditor_mod.payout = payout
    auditor_mod._real_payout = real


MUTANTS = {"secondclaim": secondclaim, "forget": forget, "anyproof": anyproof, "nopolicy": nopolicy}


def command(name: str, cmd: list) -> list:
    """``cmd`` is ``[python, -m, sigil.auditor, run, ...]``: the same, through the mutant."""
    assert cmd[1:3] == ["-m", "sigil.auditor"], cmd
    return [cmd[0], "-m", "tests.integration.chaos.auditor_mutant", name, *cmd[3:]]


def main(argv: list) -> None:
    MUTANTS[argv[0]]()
    auditor_mod.main(argv[1:])


if __name__ == "__main__":
    main(sys.argv[1:])
