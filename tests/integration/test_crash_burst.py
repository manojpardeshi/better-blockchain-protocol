"""SIGKILL a real witness binary in the middle of a burst of SPENDs, restart it on the same store.

SPEC §5: a vote must be durable before the witness answers. The chaos harness already checks it as
invariant S5 after scheduled kills under a wallet workload (``chaos/test_chaos.py``,
``test_rust_mutants_are_caught``); this test attacks the window directly. For each seed, a burst of
concurrent SPENDs, each sigil asked for two conflicting transitions at once, runs against one witness
process (the Rust ``sigil-witness`` and the Python ``witnessd`` alike) while it is SIGKILLed at a
random moment, so some commits are in flight, some replies are lost and some are delivered. The
process is restarted on the same store, and for every sigil:

* every vote a client received is still in STATUS, byte for byte;
* STATUS never shows two transitions, and asking again (both transitions, in random order) yields
  exactly one vote: the one already issued, if any. A witness that forgot would hand out both.

This runs for several kill cycles per seed on one store. ``SIGIL_CRASH_SEEDS`` (default 3 per
implementation) and ``SIGIL_CRASH_CYCLES`` (default 2) scale it. What it does not establish:
SIGKILL leaves the operating system's page cache intact, so it cannot show that a commit reached
the disk (power loss); that rests on the store's fsync discipline (docs/VERIFICATION.md §5).

``test_mutant_*`` show the check has teeth: a Python witness that never persists its records
(``chaos/mutant.py nopersist``) fails it; the Rust equivalent runs with ``SIGIL_CHAOS_RUST_MUTANTS=1``.
"""

import os
import random
import signal
import threading
import time
import unittest

from sigil import KeyPair, locks, model
from sigil.proofs import verify_vote
from sigil.server import RemoteWitness, Unreachable
from sigil.witness import Conflict, Rejected
from tests.integration.harness import IntegrationCase

SEEDS = int(os.environ.get("SIGIL_CRASH_SEEDS", "3"))
CYCLES = int(os.environ.get("SIGIL_CRASH_CYCLES", "2"))
PAIRS = 250        # sigils per cycle; the burst is larger than what fits before the kill
WORKERS = 8


def pair_requests(owner: KeyPair, cid: str, tag: str, exp: int) -> tuple[str, list]:
    p = model.parcel(cid, "x", 1, locks.sig(owner.pk), tag)
    sigil = model.sigil_of(p)
    reqs = []
    for t in "ab":
        h = {"inputs": [[sigil, 0]], "body": t * 64}
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
        reqs.append({"sigil": sigil, "header": h, "home": cid, "lock": p["lock"], "salt": p["salt"], "unlock": u})
    return sigil, reqs


class Burst(IntegrationCase):
    def run_burst(self, kind: str, seed: int, mutant: str | None = None, rust_bin: str | None = None) -> tuple[list, dict]:
        """Run one seed; returns (violations, stats). Nothing is asserted here."""
        rng = random.Random(seed)
        cid, (i,) = self.c.constellation(f"burst{kind[:2]}{seed}x{len(self.c.witnesses)}", [kind], start=False)
        orig = self.c.command

        def command(j):
            cmd = orig(j)
            if mutant and kind == "python":
                k = cmd.index("sigil.witnessd")
                cmd[k:k + 1] = ["tests.integration.chaos.mutant", mutant]
            if rust_bin and kind == "rust":
                cmd[0] = rust_bin
            return cmd

        self.c.command = command
        self.c.start_all([i])
        owner = KeyPair.from_seed(f"burst-owner-{kind}-{seed}".encode())
        exp = int(time.time()) + 3600
        answered: dict[str, dict] = {}   # sigil -> the vote a client received
        pairs: dict[str, list] = {}
        violations: list[str] = []
        stats = {"answered": 0, "pairs": 0}
        for cycle in range(CYCLES):
            fresh = [pair_requests(owner, cid, f"{seed}-{cycle}-{n}", exp) for n in range(PAIRS)]
            pairs.update(fresh)
            tasks = [(s, r) for s, reqs in fresh for r in reqs]
            rng.shuffle(tasks)
            lock, stop = threading.Lock(), threading.Event()
            pending = iter(tasks)

            def worker():
                rw = RemoteWitness(self.c.url(i), timeout=5)
                while not stop.is_set():
                    with lock:
                        task = next(pending, None)
                    if task is None:
                        return
                    sigil, req = task
                    try:
                        vote = rw.spend(req)
                    except Conflict:
                        continue
                    except Rejected:
                        continue
                    except (Unreachable, OSError):
                        return
                    with lock:
                        old = answered.setdefault(sigil, vote)
                        if old != vote:
                            violations.append(f"cycle {cycle}: two different votes answered for {sigil[:12]}")

            threads = [threading.Thread(target=worker) for _ in range(WORKERS)]
            for t in threads:
                t.start()
            time.sleep(rng.uniform(0.03, 0.35))
            self.c.kill(i, signal.SIGKILL)
            stop.set()
            for t in threads:
                t.join(30)
            self.c.start(i)
            self.c.wait_ready(i)
            violations += self.verify(RemoteWitness(self.c.url(i), timeout=10), pairs, answered, rng, cycle)
        stats["answered"], stats["pairs"] = len(answered), len(pairs)
        return violations, stats

    @staticmethod
    def verify(rw, pairs: dict, answered: dict, rng: random.Random, cycle: int) -> list:
        bad = []
        for sigil, reqs in pairs.items():
            votes = rw.status(sigil)["votes"]
            if len({v["tid"] for v in votes}) > 1:
                bad.append(f"cycle {cycle}: STATUS shows two transitions for {sigil[:12]}")
            if sigil in answered and answered[sigil] not in votes:
                bad.append(f"cycle {cycle}: vote answered for {sigil[:12]} was forgotten")
            wins = []
            for r in rng.sample(reqs, 2):
                try:
                    v = rw.spend(r)
                except (Conflict, Rejected):
                    continue
                if not verify_vote(v):
                    bad.append(f"cycle {cycle}: unverifiable vote for {sigil[:12]}")
                wins.append(v)
            if len(wins) != 1:
                bad.append(f"cycle {cycle}: {len(wins)} transitions voted for {sigil[:12]} after the restart")
            elif sigil in answered and wins[0] != answered[sigil]:
                bad.append(f"cycle {cycle}: restarted witness contradicts the vote answered for {sigil[:12]}")
        return bad

    def check_kind(self, kind: str):
        total = {"answered": 0, "pairs": 0}
        for seed in range(SEEDS):
            with self.subTest(kind=kind, seed=seed):
                violations, stats = self.run_burst(kind, seed)
                self.assertEqual(violations, [])
                for k in total:
                    total[k] += stats[k]
                # Reset between seeds: each seed gets its own constellation, process and store.
                self.c.stop_all(signal.SIGKILL)
        # Non-vacuity: the kills landed while the burst was running, with votes already given.
        self.assertGreater(total["answered"], 0, "no vote was answered before any kill: the test checked nothing")
        self.assertLess(total["answered"], total["pairs"], "every sigil was answered: the kills landed after the burst")

    def test_rust_witness_survives_sigkill_in_a_burst(self):
        self.check_kind("rust")

    def test_python_witness_survives_sigkill_in_a_burst(self):
        self.check_kind("python")

    def test_mutant_python_witness_that_never_persists_is_caught(self):
        """The same schedule against ``mutant.py nopersist``: the restarted witness has forgotten."""
        violations, stats = self.run_burst("python", 0, mutant="nopersist")
        self.assertTrue(any("forgotten" in v or "after the restart" in v for v in violations), (violations[:3], stats))

    @unittest.skipUnless(os.environ.get("SIGIL_CHAOS_RUST_MUTANTS") == "1",
                         "builds a mutated Rust witness (minutes): set SIGIL_CHAOS_RUST_MUTANTS=1")
    def test_mutant_rust_witness_that_never_persists_is_caught(self):
        for mutant in ("nopersist", "noawait"):
            with self.subTest(mutant=mutant):
                self.rust_mutant_is_caught(mutant)

    def rust_mutant_is_caught(self, mutant: str):
        from tests.integration.chaos import rust_mutants
        work = os.environ.get("SIGIL_CHAOS_MUTANT_DIR") or os.path.join(
            os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "rust", "target", "chaos-mutants")
        os.makedirs(work, exist_ok=True)
        binary = rust_mutants.build(mutant, work)
        found = []
        for seed in range(max(SEEDS, 6)):  # a reply that beats its commit is a race: give it several kills
            violations, stats = self.run_burst("rust", seed, rust_bin=binary)
            found += violations
            self.c.stop_all(signal.SIGKILL)
            if found:
                break
        self.assertTrue(any("forgotten" in v or "after the restart" in v for v in found), (found[:3], stats))


if __name__ == "__main__":
    unittest.main()
