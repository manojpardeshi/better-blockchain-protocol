"""The opt-in modes of the chaos harness: ``--tls``, ``--stamps`` and ``--bonds`` (combinable).

A ``Mode`` is attached to a ``ChaosRun`` (``attach``) and gets small hooks, none of which exists when no mode is on,
so a plain run (and every seed's meaning) is what it was:

* ``configure``  after the constellations are created, before any process starts: change witness arguments,
  create extra constellations or processes;
* ``setup``      after the cluster runs and the wallets exist: post bonds, start desks and auditors;
* ``ops``        extra workload operations (``{name: how many}``), with ``op_<name>(random.Random)`` methods;
* ``chaos_tick`` called every round of the chaos thread, with the mode's own seeded ``random.Random``
  (the main chaos RNG is never drawn from, so enabling a mode does not reshuffle the faults of the others);
* ``before_spend`` a wallet is about to spend (``ChaosRun._transact`` and swaps);
* ``heal_begin`` / ``heal_end``, ``settle`` (liveness after the faults stopped), ``check`` (the mode's invariants:
  a list of violation dicts; liveness findings go to ``run.liveness``), ``finish`` (stop the mode's processes);
* ``summary``    statistics for the run's result.

Order when several modes are on: tls, stamps, bonds. See each ``mode_*.py`` for what is injected and checked.
"""

import random


class Mode:
    name = "mode"

    def __init__(self, run):
        self.run = run
        self.cfg = run.cfg
        self.c = run.c
        self.rng = random.Random(run.cfg.seed * 7_000_003 + sum(map(ord, self.name)))
        self.stats: dict = {}

    def count(self, key: str, n: int = 1) -> None:
        self.stats[key] = self.stats.get(key, 0) + n

    def configure(self) -> None: ...

    def started(self) -> None:
        """The processes that were not deferred run: start those that needed them (desks, auditors, ...)."""

    def setup(self) -> None: ...

    def ops(self) -> dict:
        return {}

    def chaos_tick(self, now: float) -> None: ...

    def before_spend(self, wallet) -> None: ...

    def heal_begin(self) -> None: ...

    def heal_end(self) -> None: ...

    def settle_tick(self) -> None:
        """Called between the passes of the settle phase (and of the final payments): what a user would do meanwhile."""

    def settle(self, deadline: float) -> None: ...

    def check(self) -> list:
        return []

    def finish(self) -> None: ...

    def summary(self) -> dict:
        return dict(self.stats)

    def tap_failures(self) -> list:
        """A mode's ledger that raised while reading traffic would silently check nothing: report it."""
        ledger = type(getattr(self, "ledger", None)).__name__
        return [{"kind": f"{self.name.upper()}-ledger-failed", "note": n[:200]}
                for n in self.run.obs.notes if n.startswith("tap") and ledger in n]


def attach(run) -> None:
    """Create the modes ``run.cfg`` asks for (in the fixed order tls, stamps, bonds)."""
    cfg = run.cfg
    if cfg.tls:
        from .mode_tls import TlsMode
        run.modes.append(TlsMode(run))
    if cfg.stamps:
        from .mode_stamps import StampsMode
        run.modes.append(StampsMode(run))
    if cfg.bonds:
        from .mode_bonds import BondsMode
        run.modes.append(BondsMode(run))
