"""Journal mode and platform flushes (docs/VERIFICATION.md §4d, docs/OPERATOR_TESTNET.md "Supported platforms").

* ``journal_mode=WAL`` is *requested*, and its result is read back: SQLite silently stays in another mode
  where WAL cannot work. The store then falls back to ``DELETE`` with ``synchronous=EXTRA`` (as durable,
  slower, logged) or refuses to open; the fallback is crash-swept like the default mode.
* On Darwin ``fsync`` does not reach the drive: files use ``fcntl(F_FULLFSYNC)``, SQLite
  ``fullfsync``/``checkpoint_fullfsync``. The Darwin branches are tested here by mocking
  ``sys.platform`` and ``fcntl``. ``tests/test_durability_darwin.py`` runs the real primitives on a Mac (CI job ``macos``; its first result is only known from CI).
"""

import errno
import os
import re
import sqlite3
import sys
import tempfile
import unittest
from unittest import mock

from sigil import durability
from sigil.durability import DurabilityError, configure_sqlite, fsync_dir, fsync_fd
from sigil.store import WitnessStore
from tests.test_crash_sweep import SettleSweep, SpendSweep, StampSweep

REAL_CONNECT = sqlite3.connect


class RefusesWal(sqlite3.Connection):
    """A connection on a filesystem that cannot do WAL: the request is answered with the mode kept."""

    def execute(self, sql, *args):
        if sql.strip().upper() == "PRAGMA JOURNAL_MODE=WAL":
            sql = "PRAGMA journal_mode"
        return super().execute(sql, *args)


class RefusesEverything(sqlite3.Connection):
    """Neither WAL nor DELETE can be had: the journal stays in memory."""

    def execute(self, sql, *args):
        if sql.strip().upper().startswith("PRAGMA JOURNAL_MODE="):
            return super().execute("SELECT 'memory'")
        return super().execute(sql, *args)


class WeakSync(sqlite3.Connection):
    """A build that reports a weaker ``synchronous`` than was set."""

    def execute(self, sql, *args):
        if sql.strip().upper() == "PRAGMA SYNCHRONOUS":
            return super().execute("SELECT 1")
        return super().execute(sql, *args)


def connect_as(factory):
    return mock.patch("sqlite3.connect", side_effect=lambda *a, **k: REAL_CONNECT(*a, factory=factory, **k))


class JournalMode(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = os.path.join(self.tmp.name, "w.db")

    def test_default_is_wal_full(self):
        store = WitnessStore(self.path)
        self.assertEqual(store.journal_mode, "wal")
        self.assertEqual(store.db.execute("PRAGMA synchronous").fetchone()[0], durability.SYNC_FULL)
        store.close()

    def test_wal_refused_falls_back_to_delete_extra_and_says_so(self):
        with connect_as(RefusesWal), self.assertLogs("sigil.durability", "WARNING") as logs:
            store = WitnessStore(self.path)
        self.assertEqual(store.journal_mode, "delete")
        self.assertEqual(store.db.execute("PRAGMA journal_mode").fetchone()[0].lower(), "delete")
        self.assertEqual(store.db.execute("PRAGMA synchronous").fetchone()[0], durability.SYNC_EXTRA)
        self.assertIn("refused WAL", logs.output[0])
        # ... and it works: a batch is durable and atomic in this mode.
        store.append([("pk", "", "abc"), ("record", "s", {"gen": 1})])
        store.close()
        again = WitnessStore(self.path)  # a normal start on the same file reads it back
        self.assertEqual(again.load()["pk"], "abc")
        self.assertEqual(again.load()["records"], {"s": {"gen": 1}})
        again.close()

    def test_unusable_journal_refuses_to_start(self):
        with connect_as(RefusesEverything):
            with self.assertRaises(DurabilityError) as cm:
                WitnessStore(os.path.join(self.tmp.name, "mem.db"))
        self.assertIn("not durable", str(cm.exception))

    def test_a_real_in_memory_database_is_refused(self):
        with self.assertRaises(DurabilityError):
            WitnessStore(":memory:")

    def test_weak_synchronous_refuses_to_start(self):
        with connect_as(WeakSync):
            with self.assertRaises(DurabilityError) as cm:
                WitnessStore(self.path)
        self.assertIn("synchronous", str(cm.exception))

    def test_every_sqlite_store_uses_the_check(self):
        from sigil.desk import DeskStore
        with connect_as(RefusesWal), self.assertLogs("sigil.durability", "WARNING"):
            desk = DeskStore(os.path.join(self.tmp.name, "desk.db"))
        self.assertEqual(desk.journal_mode, "delete")
        desk.db.close()
        with self.assertRaises(DurabilityError):
            DeskStore(":memory:")

    def test_auditor_store_uses_the_check(self):
        from sigil import auditor
        db = REAL_CONNECT(":memory:")
        with self.assertRaises(DurabilityError):
            auditor.configure_sqlite(db, ":memory:", "auditor store")  # the call Auditor.__init__ makes
        with open(auditor.__file__) as f:
            src = f.read()
        self.assertIn('configure_sqlite(self._db, db_path, "auditor store")', src)
        self.assertNotIn("PRAGMA journal_mode", src)

    def test_no_store_sets_a_journal_mode_on_its_own(self):
        """Every durability pragma and every fsync goes through sigil/durability.py."""
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        bad = []
        for name in sorted(os.listdir(os.path.join(root, "sigil"))):
            if name.endswith(".py") and name != "durability.py":
                with open(os.path.join(root, "sigil", name)) as f:
                    src = f.read()
                if re.search(r"PRAGMA\s+(journal_mode|synchronous|fullfsync)|os\.fsync\(", src):
                    bad.append(name)
        self.assertEqual(bad, [], "use sigil.durability.configure_sqlite / fsync_fd / fsync_dir")


class DeleteModeSpend(SpendSweep):
    """The fallback mode is held to the same crash sweep as WAL (SIGIL_CRASH_JOURNAL=delete in the child)."""
    journal = "delete"


class DeleteModeSettle(SettleSweep):
    journal = "delete"


class DeleteModeStamp(StampSweep):
    journal = "delete"


class Darwin(unittest.TestCase):
    """The Darwin branches, on Linux, with ``sys.platform`` and ``fcntl`` mocked. Untested on a real Mac."""

    def test_fsync_uses_f_fullfsync_on_darwin(self):
        with mock.patch.object(sys, "platform", "darwin"), mock.patch("fcntl.fcntl") as fcntl_, \
                mock.patch("os.fsync") as fsync:
            fsync_fd(7)
        fcntl_.assert_called_once_with(7, 51)  # F_FULLFSYNC
        fsync.assert_not_called()

    def test_fsync_is_plain_fsync_elsewhere(self):
        for plat in ("linux", "freebsd"):
            with mock.patch.object(sys, "platform", plat), mock.patch("fcntl.fcntl") as fcntl_, \
                    mock.patch("os.fsync") as fsync:
                fsync_fd(7)
            fcntl_.assert_not_called()
            fsync.assert_called_once_with(7)

    def test_unsupported_full_fsync_falls_back_to_fsync(self):
        for code in (errno.ENOTSUP, errno.ENOTTY, errno.EINVAL):
            with mock.patch.object(sys, "platform", "darwin"), \
                    mock.patch("fcntl.fcntl", side_effect=OSError(code, "no")), mock.patch("os.fsync") as fsync:
                fsync_fd(9)
            fsync.assert_called_once_with(9)

    def test_other_errors_are_raised(self):
        with mock.patch.object(sys, "platform", "darwin"), \
                mock.patch("fcntl.fcntl", side_effect=OSError(errno.EIO, "io")), mock.patch("os.fsync") as fsync:
            with self.assertRaises(OSError):
                fsync_fd(9)
        fsync.assert_not_called()

    def test_directories_are_flushed_with_it(self):
        with tempfile.TemporaryDirectory() as d, mock.patch.object(sys, "platform", "darwin"), \
                mock.patch("fcntl.fcntl") as fcntl_:
            fsync_dir(d)
        self.assertEqual(fcntl_.call_count, 1)
        self.assertEqual(fcntl_.call_args[0][1], 51)

    def test_sqlite_gets_fullfsync_on_darwin_only(self):
        with tempfile.TemporaryDirectory() as d:
            with mock.patch.object(sys, "platform", "darwin"):
                db = sqlite3.connect(os.path.join(d, "a.db"))
                configure_sqlite(db, "a.db", "test store")
                self.assertEqual(db.execute("PRAGMA fullfsync").fetchone()[0], 1)
                self.assertEqual(db.execute("PRAGMA checkpoint_fullfsync").fetchone()[0], 1)
                db.close()
            db = sqlite3.connect(os.path.join(d, "b.db"))
            # not Darwin (pinned, so that this also holds on a real Mac): the pragmas are left alone
            with mock.patch.object(sys, "platform", "linux"):
                configure_sqlite(db, "b.db", "test store")
            self.assertEqual(db.execute("PRAGMA fullfsync").fetchone()[0], 0)
            db.close()

    def test_a_sqlite_that_ignores_fullfsync_is_refused_on_darwin(self):
        class Ignores(sqlite3.Connection):
            def execute(self, sql, *args):
                if sql.strip().upper() == "PRAGMA FULLFSYNC":
                    return super().execute("SELECT 0")
                return super().execute(sql, *args)

        with tempfile.TemporaryDirectory() as d, mock.patch.object(sys, "platform", "darwin"):
            db = REAL_CONNECT(os.path.join(d, "a.db"), factory=Ignores)
            with self.assertRaises(DurabilityError):
                configure_sqlite(db, "a.db", "test store")
            db.close()

    def test_wallet_files_and_witness_keys_flush_fully_on_darwin(self):
        from sigil import wallet_store
        from sigil.witnessd import _write_new_private
        with tempfile.TemporaryDirectory() as d, mock.patch.object(sys, "platform", "darwin"), \
                mock.patch("fcntl.fcntl") as fcntl_:
            wallet_store._atomic_write(os.path.join(d, "state.json"), "{}")
            _write_new_private(os.path.join(d, "key.json"), {"seed": "00"})
        # one for each file's data and one for the directory entry, every one a full flush
        self.assertGreaterEqual(fcntl_.call_count, 4)
        self.assertTrue(all(c[0][1] == 51 for c in fcntl_.call_args_list))

    def test_key_file_is_created_exclusively_and_whole(self):
        from sigil.witnessd import _write_new_private
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "key.json")
            _write_new_private(path, {"seed": "00"})
            with self.assertRaises(FileExistsError):
                _write_new_private(path, {"seed": "11"})
            with open(path) as f:
                self.assertEqual(f.read(), '{"seed": "00"}')
            self.assertEqual(os.listdir(d), ["key.json"], "no temporary file is left behind")
            self.assertEqual(os.stat(path).st_mode & 0o777, 0o600)


if __name__ == "__main__":
    unittest.main()
