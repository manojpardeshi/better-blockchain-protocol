"""Deliberately broken Python witness daemons, to show the chaos checks have teeth.

    python -m tests.integration.chaos.mutant <mutation> run --key ... (witnessd run arguments)

The real ``sigil.witnessd`` runs with one method of the real ``Witness`` patched in memory
(the product source is never edited):

* ``nopersist``: records are never written to the store (votes and bindings live only in
  memory), so a SIGKILL makes the witness forget what it voted. SPEC §5 durability.
* ``noexpiry``: SPEND newly binds a sigil on an expired authorisation. SPEC §5.1 step 4. A wallet releases such
  a payment with a release certificate, whose holders refuse it too (§5.8), so the mutant ignores that veto as well.
* ``lateanyseal``: the late bind (SPEC §5.1 step 4a) accepts any ``seal`` key as evidence, a valid seal or not
  (S6b must catch it: the harness verifies the seal of every request itself).
* ``nostampmemory``: a redeemed stamp is forgotten at once, so the same stamp pays for any number of requests
  (paid-stamp mode, ``mode_stamps.py``).
* ``noafter``: lock time conditions (``after(T)``) are not enforced when voting, so a witness bond can be taken back
  at once (bond mode, ``mode_bonds.py``).
* ``trace`` (not a mutant): print the traceback of every exception a call raises, so an
  ``internal`` (HTTP 500) reply can be diagnosed; ``SIGIL_CHAOS_TRACE=1`` runs every Python
  witness and standby member this way.

``mutate_spend_source`` applies one-line source mutations to ``Witness._spend`` and checks
that each matched exactly once, so a refactor of the product cannot silently disarm a mutant.
"""

import inspect
import sys
import textwrap

from sigil import witness as witness_mod
from sigil import witnessd

EXPIRY_CHECK = 'expired = int(self.clock()) > auth["unlock"]["expires"]'


VETO_CHECK = "if refuse and not self._sealed_for(req, sigil, gen, tid):"


def mutate_spend_source(*edits: tuple) -> None:
    # the validation body of SPEND is ``_spend`` (``spend`` wraps it with the stamp burn)
    src = textwrap.dedent(inspect.getsource(witness_mod.Witness._spend))
    for old, new in edits:
        if src.count(old) != 1:
            raise SystemExit(f"mutant: {old!r} occurs {src.count(old)} times in Witness._spend")
        src = src.replace(old, new)
    ns: dict = {}
    exec(compile(src, witness_mod.__file__, "exec"), vars(witness_mod), ns)
    witness_mod.Witness._spend = ns["_spend"]


def nopersist() -> None:
    real = witness_mod.Witness._persist

    def _persist(self, *entries):
        real(self, *(e for e in entries if e[0] != "record"))

    witness_mod.Witness._persist = _persist


def noexpiry() -> None:
    mutate_spend_source((EXPIRY_CHECK, "expired = False"), (VETO_CHECK, "if False:"))


def lateanyseal() -> None:
    """The late bind (SPEC §5.1 step 4a) takes any ``seal`` key as evidence, valid or not."""
    witness_mod.Witness._sealed_for = lambda self, req, sigil, gen, tid: isinstance(req.get("seal"), dict)


def trace() -> None:
    """Not a mutant: log the traceback of every exception a call raises (debugging aid)."""
    import traceback
    from sigil import server

    for cls in (server.WitnessServer, server.StandbyServer):
        real = cls.dispatch

        def dispatch(self, method, body, _real=real):
            try:
                return _real(self, method, body)
            except Exception:
                traceback.print_exc()
                sys.stdout.flush()
                raise

        cls.dispatch = dispatch


def nostampmemory() -> None:
    """A stamp is verified but never remembered as redeemed: the same stamp is accepted again (STAMPS-stamp-redeemed-twice)."""
    from sigil import stamps

    real = stamps.StampMint.redeem

    def redeem(self, stamp):
        ok = real(self, stamp)
        if ok:
            self._redeemed.discard(stamp["serial"])
        return ok

    stamps.StampMint.redeem = redeem


def noafter() -> None:
    """The witness never checks a time lock (``after(T)``): a bond can be unbonded before its unbond time."""
    real = witness_mod.evaluate
    witness_mod.evaluate = lambda lock, unlock, sigil, tid, now: real(lock, unlock, sigil, tid, None)


MUTANTS = {"noafter": noafter, "nopersist": nopersist, "noexpiry": noexpiry, "lateanyseal": lateanyseal, "trace": trace,
           "nostampmemory": nostampmemory}


def main(argv: list) -> None:
    MUTANTS[argv[0]]()
    witnessd.main(argv[1:])


if __name__ == "__main__":
    main(sys.argv[1:])
