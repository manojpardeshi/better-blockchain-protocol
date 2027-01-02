"""Crash consistency of the Python witness store, at every write point (docs/VERIFICATION.md §5).

SPEC §5: a vote, release or freeze must be durable before the witness answers. For each of SPEND,
RELEASE, FREEZE, SETTLE and ADOPT, a child process (``tests/crash_sweep.py``) runs the operations
against a SQLite connection that counts write statements and ``os._exit``s, with no cleanup, just
before or just after the K-th one, for every K and both phases. The store is then reopened and:

* its state is exactly the state before the interrupted operation, or exactly the state after it,
  never between (so a multi-row operation is fully visible or invisible), and it is the one *after*
  only once the COMMIT has run;
* nothing the child answered is forgotten, and no answered vote can be contradicted: asking the
  restarted witness for a conflicting transition raises Conflict carrying the vote it gave;
* whatever the restarted witness is then asked, one (sigil, generation) never ends with two tids.

A last test cuts the write-ahead log at many byte offsets (a torn tail, as after power loss) and
checks that every prefix opens to the state after the last COMMIT that lies wholly inside it.

``SIGIL_CRASH_JOBS`` sets the number of parallel child processes (default 4).
"""

import json
import os
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

from sigil import KeyPair
from sigil.charter import Registry
from sigil.network import SimClock
from sigil.store import WitnessStore
from sigil.witness import SETTLED, Conflict, Rejected, Witness
from tests.crash_sweep import CRASH_EXIT, MUTANTS, state_of, test_mint

JOBS = int(os.environ.get("SIGIL_CRASH_JOBS", "4"))
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def run_child(scenario: str, directory: str, crash_at=None, phase="before", mutant: str | None = None,
              journal: str | None = None) -> int:
    cmd = [sys.executable, "-m", "tests.crash_sweep", "child", scenario, directory]
    if crash_at is not None:
        cmd += [str(crash_at), phase]
    env = dict(os.environ, PYTHONPATH=ROOT + os.pathsep + os.environ.get("PYTHONPATH", ""))
    env.pop("SIGIL_CRASH_MUTANT", None)
    env.pop("SIGIL_CRASH_JOURNAL", None)
    if journal:
        env["SIGIL_CRASH_JOURNAL"] = journal
    if mutant:
        env["SIGIL_CRASH_MUTANT"] = mutant
    return subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, timeout=120).returncode


def reopen(directory: str) -> tuple[Witness, dict]:
    with open(os.path.join(directory, "meta.json")) as f:
        meta = json.load(f)
    registry = Registry()
    for cid, chain in meta["chains"].items():
        registry.add_chain(cid, chain)
    store = WitnessStore(os.path.join(directory, "w.db"))
    mint = test_mint() if meta.get("mint") else None
    return Witness(KeyPair.from_seed(bytes.fromhex(meta["seed"])), registry, SimClock(meta["clock"]), store=store,
                   stamp_mint=mint), meta


def read_answers(directory: str) -> list:
    path = os.path.join(directory, "answers.jsonl")
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [json.loads(line) for line in f]


class Sweep:
    """Common machinery: the baseline run and the crashed runs of one scenario."""

    scenario = ""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.base = os.path.join(cls.tmp.name, "base")
        os.makedirs(cls.base)
        assert run_child(cls.scenario, cls.base, journal=cls.journal) == 0, "baseline run failed"
        with open(os.path.join(cls.base, "trace.json")) as f:
            cls.trace = json.load(f)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    journal = None  # "delete": the fallback journal mode (tests/test_durability_platform.py)
    mutant = None  # set by MutantsAreCaught: the children run a broken witness, the trace is the honest one

    def crash_runs(self):
        total = len(self.trace["kinds"])
        jobs = [(k, ph) for k in range(1, total + 1) for ph in ("before", "after")]

        def one(job):
            k, ph = job
            d = os.path.join(self.tmp.name, f"k{k}-{ph}")
            os.makedirs(d)
            return job, d, run_child(self.scenario, d, k, ph, self.mutant, self.journal)

        with ThreadPoolExecutor(JOBS) as pool:
            return list(pool.map(one, jobs))

    def test_every_write_point(self):
        runs = self.crash_runs()
        self.assertGreater(len(runs), 0)
        for (k, phase), d, code in runs:
            with self.subTest(statement=k, phase=phase):
                if code == 0:  # a broken witness that writes less never reaches statement k
                    self.verify_finished(d)
                    continue
                self.assertEqual(code, CRASH_EXIT, "the child must die at the injected point")
                self.verify(d, k, phase)

    def verify_finished(self, directory: str) -> None:
        self.assertEqual(len(read_answers(directory)), len(self.trace["bounds"]))
        probe = WitnessStore(os.path.join(directory, "w.db"))
        try:
            self.assertEqual(state_of(probe), self.trace["states"][-1], "a finished run left a different store")
        finally:
            probe.close()

    def verify(self, directory: str, k: int, phase: str) -> None:
        answers = read_answers(directory)
        bounds, kinds = self.trace["bounds"], self.trace["kinds"]
        op = next(j for j, (a, b) in enumerate(bounds) if a < k <= b)
        self.assertEqual(len(answers), op, "an answer was given for an operation that had not finished")
        last = bounds[op][1]
        self.assertEqual(kinds[last - 1], "COMMIT")
        committed = phase == "after" and k == last
        probe = WitnessStore(os.path.join(directory, "w.db"))
        state = state_of(probe)
        probe.close()
        self.assertEqual(state, self.trace["states"][op + 1 if committed else op],
                         "the store is neither wholly before nor wholly after the interrupted operation")
        w, meta = reopen(directory)
        try:
            self.check(w, meta, answers, committed)
        finally:
            w.store.close()

    def check(self, w: Witness, meta: dict, answers: list, committed: bool) -> None:
        raise NotImplementedError


class SpendSweep(Sweep, unittest.TestCase):
    scenario = "spend"

    def check(self, w, meta, answers, committed):
        reqs, order = meta["reqs"], meta["order"]
        for a in answers:
            i, j = order[a["op"]]
            r, other = reqs[str(i)][j], reqs[str(i)][1 - j]
            vote = a["answer"].get("ok")
            if vote is None:
                continue
            self.assertIn(vote, w.status(r["sigil"])["votes"], "an answered vote was forgotten")
            self.assertEqual(w.spend(r), vote)
            with self.assertRaises(Conflict) as cm:
                w.spend(other)
            self.assertEqual(cm.exception.vote, vote)
        # Whatever happens next, one (sigil, gen) never holds two tids.
        for i in "012":
            for j in (0, 1, 0):
                try:
                    w.spend(reqs[i][j])
                except Rejected:
                    pass
            tids = {v["tid"] for v in w.status(reqs[i][0]["sigil"])["votes"]}
            self.assertLessEqual(len(tids), 1)
        for a in answers:
            vote = a["answer"].get("ok")
            if vote is not None:
                self.assertIn(vote["tid"], {v["tid"] for v in w.status(vote["sigil"])["votes"]})


class ReleaseSweep(Sweep, unittest.TestCase):
    scenario = "release"

    def check(self, w, meta, answers, committed):
        s = meta["sigil"]
        self.assertIn(meta["setup_vote"], w.status(s)["votes"], "the vote from before the release was forgotten")
        st = w.status(s)
        done = {a["op"]: a["answer"] for a in answers}
        if 0 in done:  # the release was answered: it is permanent (later operations may bind gen 1 again)
            self.assertGreaterEqual(st["gen"], 1)
            if 1 not in done:
                self.assertIn(st["gen"], (1, 2))
            with self.assertRaises(Rejected):
                w.spend(meta["req_T"])  # stale generation
        if "ok" in done.get(1, {}):
            vote = done[1]["ok"]
            self.assertIn(vote, w.status(s)["votes"])
            with self.assertRaises(Conflict):
                w.spend(meta["reqs"][1])
        for r in [meta["req_T"], *meta["reqs"]]:
            try:
                w.spend(r)
            except Rejected:
                pass
        per_gen: dict = {}
        for v in w.status(s)["votes"]:
            per_gen.setdefault(v["gen"], set()).add(v["tid"])
        self.assertTrue(all(len(t) == 1 for t in per_gen.values()), per_gen)


class FreezeSweep(Sweep, unittest.TestCase):
    scenario = "freeze"

    def check(self, w, meta, answers, committed):
        s = meta["sigil"]
        self.assertIn(meta["setup_vote"], w.status(s)["votes"])
        done = {a["op"]: a["answer"] for a in answers}
        if 0 in done:
            self.assertTrue(w.frozen, "an answered freeze was forgotten")
        if w.frozen:
            self.assertEqual(w.frozen_for, meta["nxt_hash"])
            with self.assertRaises(Rejected):
                w.spend(meta["req"])
        else:
            self.assertEqual(w.spend(meta["req"]), meta["setup_vote"])


class SettleSweep(Sweep, unittest.TestCase):
    scenario = "settle"

    def check(self, w, meta, answers, committed):
        flags = [w.records[s].settled for s in meta["sigils"]]
        self.assertEqual(len(set(flags)), 1, f"half a settlement is visible: {flags}")
        if answers:
            self.assertEqual(flags, [SETTLED, SETTLED], "an answered settlement was forgotten")
        for s, r in zip(meta["sigils"], meta["reqs"]):
            vote = w.spend(r)  # the vote we hold is handed back, settled or not
            self.assertIn(vote, w.status(s)["votes"])
        with self.assertRaises(Conflict):
            w.spend(meta["other"])


class AdoptSweep(Sweep, unittest.TestCase):
    scenario = "adopt"

    def check(self, w, meta, answers, committed):
        sigils = set(meta["sigils"])
        member = w.cid is not None
        if answers:
            self.assertTrue(member, "an answered adoption was forgotten")
        # Membership and every inherited record land together or not at all.
        self.assertEqual(set(w.records), sigils if member else set())
        if member:
            self.assertEqual((w.cid, w.version), (meta["cid"], 1))
            for r in meta["rival"]:
                with self.assertRaises(Rejected):  # inherited bindings: a conflicting tid is never voted
                    w.spend(r)
        else:
            with self.assertRaises(Rejected):
                w.spend(meta["rival"][0])
        if len(answers) > 1:
            self.assertNotIn("ok", answers[1]["answer"])


class PagedAdoptSweep(AdoptSweep):
    """The same hand-over arriving in pages: adopted whole or not at all."""

    scenario = "paged_adopt"


class StampSweep(Sweep, unittest.TestCase):
    """Stamp redemption (docs/WIRE.md "Stamps"): a stamp is a bearer token redeemable once.

    Across a crash at any write point: it is never redeemable again once a client was answered about it;
    a stamp is burned together with the vote it paid for or not at all (so a crash never costs a payer a
    stamp without serving the request, and a retry with the same stamp then works); and the stamps of
    refused requests are burned (a refused request still pays) before the refusal is returned.
    """

    scenario = "stamp"

    def check(self, w, meta, answers, committed):
        reqs, stamps, sigils = meta["reqs"], meta["stamps"], meta["sigils"]
        burned = lambda n: stamps[n]["serial"] in w.stamps._redeemed  # noqa: E731
        voted = lambda n: bool(w.status(sigils[n])["votes"])  # noqa: E731
        for n in ("ok1", "ok2"):
            self.assertEqual(burned(n), voted(n), f"stamp {n}: burned without its vote, or voted without its burn")
        done = {meta["order"][a["op"]]: a["answer"] for a in answers}
        for n in ("ok1", "conflict", "bad", "ok2"):
            if n in done:
                self.assertTrue(burned(n), f"the stamp of the answered request {n} is spendable again")
        if "ok1" in done:
            self.assertEqual(w.status(sigils["ok1"])["votes"], [done["ok1"]["ok"]])
        # Whatever happens next, no stamp the witness has burned is redeemable a second time.
        for n in ("ok1", "conflict", "bad", "ok2"):
            if burned(n):
                with self.assertRaises(Rejected) as cm:
                    w.spend({**reqs["reuse"], "stamp": stamps[n]})
                self.assertEqual(str(cm.exception), "missing or spent stamp")
        # A stamp that was not burned pays for its request on retry: the vote the baseline gave.
        for n in ("ok1", "ok2"):
            if not burned(n):
                vote = w.spend(reqs[n])
                self.assertEqual(vote["sigil"], sigils[n])
                self.assertTrue(burned(n) and voted(n))


class MutantsAreCaught(unittest.TestCase):
    """The sweep has teeth: each deliberately broken durability (tests/crash_sweep.py MUTANTS) fails it."""

    def test_each_mutant_fails_its_scenario(self):
        sweeps = {"spend": SpendSweep, "release": ReleaseSweep, "freeze": FreezeSweep, "settle": SettleSweep,
                  "adopt": AdoptSweep, "paged_adopt": PagedAdoptSweep, "stamp": StampSweep}
        for name, (scenario, _mutation) in MUTANTS.items():
            with self.subTest(mutant=name):
                cls = sweeps[scenario]
                cls.setUpClass()
                try:
                    case = cls("test_every_write_point")
                    case.mutant = name
                    result = unittest.TestResult()
                    case.run(result)
                    self.assertTrue(result.failures or result.errors, f"mutant {name} was not caught")
                finally:
                    cls.tearDownClass()


class Determinism(unittest.TestCase):
    def test_baseline_runs_are_identical(self):
        """The comparison with the baseline is only meaningful if a rerun writes the same things."""
        traces = []
        for _ in range(2):
            with tempfile.TemporaryDirectory() as d:
                self.assertEqual(run_child("spend", d), 0)
                with open(os.path.join(d, "trace.json")) as f:
                    traces.append(json.load(f))
        self.assertEqual(traces[0], traces[1])


class TornWal(unittest.TestCase):
    """Cut the log mid-flight, as after a power loss that drops everything not yet synced."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.base = os.path.join(cls.tmp.name, "base")
        os.makedirs(cls.base)
        assert run_child("settle", cls.base) == 0
        with open(os.path.join(cls.base, "trace.json")) as f:
            cls.trace = json.load(f)
        with open(os.path.join(cls.base, "w.db-wal"), "rb") as f:
            cls.wal = f.read()
        cls.empty = cls.state_after(cls.wal[:0])

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    @classmethod
    def state_after(cls, wal: bytes) -> str:
        d = tempfile.mkdtemp(dir=cls.tmp.name)
        shutil.copy(os.path.join(cls.base, "w.db"), d)
        with open(os.path.join(d, "w.db-wal"), "wb") as f:
            f.write(wal)
        store = WitnessStore(os.path.join(d, "w.db"))
        try:
            return state_of(store)
        finally:
            store.close()

    def commit_ends(self) -> list:
        page = struct.unpack(">I", self.wal[8:12])[0]
        frame, ends, off = 24 + page, [], 32
        while off + frame <= len(self.wal):
            if struct.unpack(">I", self.wal[off + 4:off + 8])[0]:  # db size in pages: set on a commit frame
                ends.append(off + frame)
            off += frame
        return ends

    def test_every_prefix_is_a_committed_state(self):
        ends = self.commit_ends()
        states = self.trace["commit_states"]
        extra = len(ends) - len(states)  # commits that created the table and index
        self.assertGreaterEqual(extra, 0)
        self.assertGreater(len(states), 2)
        cuts = {0, 32, len(self.wal)}
        for e in ends:
            cuts |= {e - 1, e, e + 1, e - 2048}
        for n in range(0, len(self.wal), 997):
            cuts.add(n)
        for cut in sorted(c for c in cuts if 0 <= c <= len(self.wal)):
            done = sum(1 for e in ends if e <= cut) - extra
            expected = states[done - 1] if done >= 1 else self.empty
            with self.subTest(cut=cut):
                self.assertEqual(self.state_after(self.wal[:cut]), expected)


class Pragmas(unittest.TestCase):
    def test_store_runs_in_wal_mode_with_full_synchronous(self):
        """docs/VERIFICATION.md §5: what the durability claim rests on (WAL + synchronous=FULL)."""
        with tempfile.TemporaryDirectory() as d:
            store = WitnessStore(os.path.join(d, "w.db"))
            self.assertEqual(store.db.execute("PRAGMA journal_mode").fetchone()[0].lower(), "wal")
            self.assertEqual(store.db.execute("PRAGMA synchronous").fetchone()[0], 2)  # FULL
            store.close()
            # synchronous is per connection: a fresh connection must not be what makes it hold.
            store = WitnessStore(os.path.join(d, "w.db"))
            self.assertEqual(store.db.execute("PRAGMA synchronous").fetchone()[0], 2)
            store.close()
            self.assertIsNotNone(sqlite3.sqlite_version)


if __name__ == "__main__":
    unittest.main()
