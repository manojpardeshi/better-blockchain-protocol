"""A full disk at every write point of the Python witness store (docs/OPERATOR_TESTNET.md, disk exhaustion).

For each of SPEND, RELEASE, FREEZE, SETTLE and ADOPT (the worlds of ``tests/crash_sweep.py``), the
K-th write statement raises SQLite's "database or disk is full", before it runs and, for statements
that are not the COMMIT, after it ran too. Then, in the same process and on the same open store:

* the operation raises, so no vote, release or freeze was answered that is not stored;
* the store holds exactly what it held before the operation, and so does the witness's memory;
* once the fault is gone, the very same operation succeeds and the rest of the scenario ends in
  exactly the state of an undisturbed run, with no restart and nothing re-opened.

A second test fills a real small tmpfs (root only) with the store's own write-ahead log, which is the
way a witness really ran out of space in the chaos harness, and checks that the log stays bounded.
"""

import json
import os
import shutil
import sqlite3
import subprocess
import tempfile
import unittest
from dataclasses import asdict

from sigil import KeyPair
from sigil.store import WAL_AUTOCHECKPOINT_PAGES, WitnessStore
from tests import crash_sweep
from tests.crash_sweep import SCENARIOS, state_of

FULL = "database or disk is full"
WRITE = crash_sweep.WRITE_PREFIXES


class FullDiskConnection:
    """Passes everything to a real connection; the ``fail_at``-th write statement raises SQLITE_FULL."""

    def __init__(self, real, fail_at: int | None = None, after: bool = False):
        self.real, self.fail_at, self.after = real, fail_at, after
        self.count = 0
        self.kinds: list[str] = []
        self.failed = False

    def _run(self, name: str, sql: str, *args):
        if not sql.lstrip().upper().startswith(WRITE):
            return getattr(self.real, name)(sql, *args)
        self.count += 1
        self.kinds.append(sql.split()[0].upper())
        hit = self.count == self.fail_at and not self.failed
        if hit and not self.after:
            self.failed = True
            raise sqlite3.OperationalError(FULL)
        out = getattr(self.real, name)(sql, *args)
        if hit and self.after:
            self.failed = True
            raise sqlite3.OperationalError(FULL)
        return out

    def execute(self, sql, *args):
        return self._run("execute", sql, *args)

    def executemany(self, sql, *args):
        return self._run("executemany", sql, *args)

    def __getattr__(self, name):
        return getattr(self.real, name)


def memory_of(w) -> str:
    return json.dumps({s: asdict(r) for s, r in sorted(w.records.items())}, sort_keys=True) + \
        json.dumps([w.frozen, w.frozen_for, w.cid, w.version], sort_keys=True)


class FullDiskSweep(unittest.TestCase):
    def setUp(self):
        self._generate = KeyPair.generate
        self.addCleanup(setattr, KeyPair, "generate", self._generate)
        self.tmp = tempfile.mkdtemp(prefix="sigil-full-")
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)

    def world(self, scenario: str, name: str, fail_at=None, after=False):
        crash_sweep.seeded_keys()
        d = os.path.join(self.tmp, name)
        os.makedirs(d)
        w = SCENARIOS[scenario](d)
        w.store.db = w.fc = FullDiskConnection(w.store.db.real, fail_at, after)
        return w

    def run_scenario(self, scenario: str, fail_at=None, after=False, name="x"):
        """-> (answers per op, the failed op's index or None, store states before each op, memory before)"""
        w = self.world(scenario, name, fail_at, after)
        answers, failed = [], None
        for j, (_n, fn) in enumerate(w.ops):
            before_store, before_mem = state_of(w.store), memory_of(w.witness)
            try:
                answers.append(fn(w))
                continue
            except sqlite3.OperationalError as e:
                self.assertEqual(str(e), FULL)
            failed = j
            self.assertEqual(state_of(w.store), before_store, "a failed write left a trace in the store")
            self.assertEqual(memory_of(w.witness), before_mem, "the witness changed its state before it was stored")
            self.assertFalse(w.store.db.in_transaction, "the failed write left its transaction open")
            answers.append(fn(w))   # the disk has space again: same process, same open store
        return w, answers, failed

    def test_every_write_point(self):
        for scenario in SCENARIOS:
            base, base_answers, failed = self.run_scenario(scenario, name=f"{scenario}-base")
            self.assertIsNone(failed)
            total = base.fc.count
            final = state_of(base.store)
            self.assertGreater(total, 0)
            for k in range(1, total + 1):
                for after in (False, True):
                    if after and base.fc.kinds[k - 1] == "COMMIT":
                        continue   # a commit that ran is stored: refusing it is safe but not this test
                    with self.subTest(scenario=scenario, statement=k, after_statement=after):
                        w, answers, failed = self.run_scenario(scenario, k, after, f"{scenario}-{k}-{int(after)}")
                        self.assertIsNotNone(failed, "the injected fault never fired")
                        self.assertEqual(answers, base_answers, "the retry answered differently")
                        self.assertEqual(state_of(w.store), final)
                        w.store.close()
            base.store.close()


def can_mount(path: str) -> bool:
    os.makedirs(path, exist_ok=True)
    r = subprocess.run(["mount", "-t", "tmpfs", "-o", "size=64k", "probe", path], capture_output=True)
    if r.returncode == 0:
        subprocess.run(["umount", path], capture_output=True)
    return r.returncode == 0


class RealSmallFilesystem(unittest.TestCase):
    """The store on a 1 MiB tmpfs: a long run of writes must not grow its log past a bounded size,
    a filled filesystem refuses writes, and the same open store writes again once space is back."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="sigil-full-")
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.mnt = os.path.join(self.tmp, "mnt")
        if not can_mount(self.mnt):
            self.skipTest("cannot mount a tmpfs (needs root)")
        subprocess.run(["mount", "-t", "tmpfs", "-o", "size=1024k", "small", self.mnt], check=True)
        self.addCleanup(subprocess.run, ["umount", "-l", self.mnt], capture_output=True)

    def test_log_is_bounded_and_service_resumes(self):
        store = WitnessStore(os.path.join(self.mnt, "w.db"))
        big = "x" * 20000   # ~5 pages a write: a few hundred KiB of log before the first checkpoint
        # Far more writes than the default 4 MiB log would fit in the volume: the log must be
        # recycled, and the data (three rows) is tiny.
        for n in range(400):
            store.append([("record", f"s{n % 3}", {"n": n, "pad": big})])
        wal = os.path.getsize(os.path.join(self.mnt, "w.db-wal"))
        self.assertLess(wal, (WAL_AUTOCHECKPOINT_PAGES + 16) * 4096 * 2)
        filler = os.path.join(self.mnt, "filler")
        with open(filler, "wb") as f:
            try:
                while True:
                    f.write(b"\0" * 4096)
                    f.flush()
            except OSError:
                pass
        failures = 0
        for n in range(20):
            try:
                store.append([("record", "late", {"n": n, "pad": big})])
            except sqlite3.OperationalError:
                failures += 1
        self.assertGreater(failures, 0, "the full filesystem never refused a write")
        self.assertFalse(store.db.in_transaction)
        os.remove(filler)
        store.append([("record", "after", {"n": 1})])
        self.assertIn("after", store.load()["records"])
        store.close()
        self.assertEqual(json.loads(json.dumps(WitnessStore(os.path.join(self.mnt, "w.db")).load()["records"]["after"])), {"n": 1})


if __name__ == "__main__":
    unittest.main()
