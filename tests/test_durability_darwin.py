"""The durability primitives on a real Mac, with nothing mocked (CI job ``macos``; skipped elsewhere).

``tests/test_durability_platform.py`` pins the Darwin branches with ``sys.platform`` and ``fcntl``
mocked, so it can run on Linux. This file runs the same code on the platform it is written for:
``F_FULLFSYNC`` must exist, must be the value the fallback constant assumes, and must be accepted by the
kernel for a data file, a directory and the SQLite files of a store.
"""

import os
import sqlite3
import sys
import tempfile
import unittest

from sigil import durability
from sigil.durability import configure_sqlite, fsync_dir, fsync_fd
from sigil.store import WitnessStore

DARWIN = sys.platform == "darwin"


@unittest.skipUnless(DARWIN, "needs a real macOS")
class RealDarwin(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def test_the_constant_is_the_kernels(self):
        import fcntl
        self.assertEqual(fcntl.F_FULLFSYNC, durability.F_FULLFSYNC)

    def test_the_kernel_accepts_a_full_flush_of_a_file(self):
        import fcntl
        path = os.path.join(self.tmp.name, "f")
        with open(path, "wb") as f:
            f.write(b"x")
            f.flush()
            fcntl.fcntl(f.fileno(), fcntl.F_FULLFSYNC)   # the raw call: no fallback, so a refusal shows
            fsync_fd(f.fileno())

    def test_a_directory_is_flushed(self):
        open(os.path.join(self.tmp.name, "f"), "w").close()
        fsync_dir(self.tmp.name)

    def test_a_store_opens_with_full_fsync_pragmas_and_survives_reopen(self):
        path = os.path.join(self.tmp.name, "w.db")
        store = WitnessStore(path)
        self.assertEqual(store.db.execute("PRAGMA fullfsync").fetchone()[0], 1)
        self.assertEqual(store.db.execute("PRAGMA checkpoint_fullfsync").fetchone()[0], 1)
        self.assertEqual(store.db.execute("PRAGMA synchronous").fetchone()[0], durability.SYNC_FULL)
        store.append([("pk", "", "abc")])
        store.close()
        again = WitnessStore(path)
        self.assertEqual(again.load()["pk"], "abc")
        again.close()

    def test_configure_sqlite_on_a_plain_connection(self):
        db = sqlite3.connect(os.path.join(self.tmp.name, "a.db"))
        configure_sqlite(db, "a.db", "test store")
        self.assertEqual(db.execute("PRAGMA fullfsync").fetchone()[0], 1)
        db.close()


class AnyPlatform(unittest.TestCase):
    def test_fsync_fd_on_a_real_file_works_here(self):
        with tempfile.TemporaryFile() as f:
            f.write(b"x")
            f.flush()
            fsync_fd(f.fileno())


if __name__ == "__main__":
    unittest.main()
