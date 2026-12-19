"""What "durable" takes on each platform, in one place.

Every file or database a witness (or the stamp desk, the auditor, the wallet) relies on surviving a
crash or a power cut goes through this module, so the platform rules are written once:

* **Linux and other POSIX systems**: ``fsync(2)`` (and SQLite's own use of it) reaches the drive's
  cache at least, and the drive is trusted to honour a flush. Nothing else is needed.
* **macOS (Darwin)**: ``fsync(2)`` only hands the data to the drive; the drive may keep it in a volatile
  cache. A flush that reaches permanent storage is ``fcntl(fd, F_FULLFSYNC)``. SQLite needs
  ``PRAGMA fullfsync=ON`` and ``PRAGMA checkpoint_fullfsync=ON`` for the same reason. The Darwin
  branches here are exercised only through mocked ``sys.platform``/``fcntl`` (``tests/test_durability.py``):
  they have **not** been run on a real Mac, and macOS is not a supported platform for a production
  witness (docs/OPERATOR_TESTNET.md "Supported platforms").
* **SQLite's journal**: the witness's safety rests on a committed transaction surviving a crash, and
  on a batch being applied entirely or not at all. SQLite gives both in ``journal_mode=WAL`` with
  ``synchronous=FULL``, and equally in the rollback journal mode ``DELETE`` with
  ``synchronous=EXTRA`` (the journal is flushed, then the database, then the journal is deleted and,
  with EXTRA, the directory is flushed so the deletion is durable). ``PRAGMA journal_mode=WAL``
  *silently* leaves the mode unchanged where WAL cannot work (some network filesystems, some
  container volume drivers), so the result must be read back: :func:`configure_sqlite` does,
  falls back to DELETE+EXTRA (slower, equally durable) with a logged warning, and refuses to go on
  in any mode it cannot vouch for (``OFF``, ``MEMORY``, a ``synchronous`` below the required level).
"""

import errno
import logging
import os
import sys

log = logging.getLogger("sigil.durability")

# SQLite's synchronous levels, as ``PRAGMA synchronous`` reports them.
SYNC_FULL, SYNC_EXTRA = 2, 3
F_FULLFSYNC = 51  # the value on Darwin; used only if the fcntl module lacks the constant


class DurabilityError(ValueError):
    """The store cannot provide the durability the daemon's safety relies on."""


def _darwin() -> bool:
    return sys.platform == "darwin"


def fsync_fd(fd: int) -> None:
    """Flush ``fd``'s data to permanent storage as far as the platform lets a program ask.

    On Darwin this is ``F_FULLFSYNC``; if the filesystem does not support it (``ENOTSUP``, ``ENOTTY``,
    ``EINVAL``: some network and FUSE volumes) it falls back to ``fsync``, the strongest flush that
    filesystem offers. Any other error is raised.
    """
    if _darwin():
        import fcntl
        try:
            fcntl.fcntl(fd, getattr(fcntl, "F_FULLFSYNC", F_FULLFSYNC))
            return
        except OSError as e:
            if e.errno not in (errno.ENOTSUP, errno.ENOTTY, errno.EINVAL):
                raise
    os.fsync(fd)


def fsync_dir(directory: str) -> None:
    """Flush the directory ``directory``, so that a file's creation, a rename or a removal in it
    survives a crash. A no-op where a directory cannot be opened for reading (Windows); a filesystem
    that cannot flush a directory (``EINVAL``/``ENOTSUP``) has nothing better to offer and is let be;
    other errors are raised."""
    if os.name == "nt":
        return
    fd = os.open(directory, os.O_RDONLY)
    try:
        fsync_fd(fd)
    except OSError as e:
        if e.errno not in (errno.EINVAL, errno.ENOTSUP):
            raise
    finally:
        os.close(fd)


def fsync_parent(path: str) -> None:
    """Flush the directory that holds ``path`` (after creating or renaming it)."""
    fsync_dir(os.path.dirname(os.path.abspath(path)) or ".")


def configure_sqlite(db, path: str, label: str) -> str:
    """Put an open SQLite connection into a mode that keeps its commits, and verify it.

    Returns the journal mode in force (``"wal"`` or ``"delete"``). Raises :class:`DurabilityError`
    with a message that says what to change if the store cannot be made safe (the connection is
    closed first). ``label`` names the store in messages ("witness store", "stamp desk database", ...).
    """
    try:
        return _configure_sqlite(db, path, label)
    except DurabilityError:
        db.close()
        raise


def _configure_sqlite(db, path: str, label: str) -> str:
    mode = str(db.execute("PRAGMA journal_mode=WAL").fetchone()[0]).lower()
    if mode == "wal":
        db.execute("PRAGMA synchronous=FULL")
        need = SYNC_FULL
    else:
        # WAL was refused (SQLite answers with the mode it kept, without an error). A rollback
        # journal is as durable provided the directory is flushed after the journal is deleted:
        # synchronous=EXTRA.
        mode = str(db.execute("PRAGMA journal_mode=DELETE").fetchone()[0]).lower()
        if mode != "delete":
            raise DurabilityError(
                f"{label} {path}: this filesystem refused journal_mode=WAL and journal_mode={mode.upper()} is "
                "not durable (an unflushed or in-memory journal can lose a committed vote); put the store on "
                "a local filesystem (ext4, xfs, APFS, ...) that supports shared-memory mapping or file locks")
        db.execute("PRAGMA synchronous=EXTRA")
        need = SYNC_EXTRA
        log.warning("%s %s: the filesystem refused WAL; using journal_mode=DELETE with synchronous=EXTRA "
                    "(as durable, slower). Prefer a local filesystem.", label, path)
    sync = db.execute("PRAGMA synchronous").fetchone()[0]
    if not isinstance(sync, int) or sync < need:
        raise DurabilityError(f"{label} {path}: SQLite reports synchronous={sync}, but {mode.upper()} mode needs "
                              f"{need} ({'FULL' if need == SYNC_FULL else 'EXTRA'}) for a commit to survive a crash")
    if _darwin():
        # fsync on macOS does not reach the platter: ask SQLite for F_FULLFSYNC on every flush.
        db.execute("PRAGMA fullfsync=ON")
        db.execute("PRAGMA checkpoint_fullfsync=ON")
        for pragma in ("fullfsync", "checkpoint_fullfsync"):
            if db.execute(f"PRAGMA {pragma}").fetchone()[0] != 1:
                raise DurabilityError(f"{label} {path}: this SQLite build does not honour PRAGMA {pragma}; "
                                      "on macOS a commit would not survive a power cut")
    return mode
