"""Durable witness state: a log of state changes in SQLite.

A witness that forgets a vote after a crash could vote again for a
different transition at the same ``(sigil, gen)``, which is equivocation.
The store makes every state change durable before the witness answers.

The log is a single table of ``(seq, kind, key, value)`` rows; the current
state is the last value per ``(kind, key)``.
Kinds:

* ``pk``      -- the witness key this store belongs to (guards against mix-ups)
* ``init``    -- the marker ``init-store`` writes last: ``{role, pk, constellation, join}``. A daemon
  starts only from a store that carries it (or, for stores written before it existed, holds
  a joined identity), so a lost or replaced store is refused instead of silently
  rejoining with no memory of its votes
* ``member``  -- ``[cid, version]`` the witness has joined
* ``frozen``  -- hash of the successor charter the witness froze for (``true`` in older stores)
* ``record``  -- key = sigil, value = the full ``Record`` as a dict
* ``stamp``   -- key = a redeemed stamp serial
* ``stamp_key`` -- public stamp key {n, e}; pins sold stamps across restarts
* ``format``  -- 2 for compacted records, 3 for a pinned stamp key; older readers
  refuse a format they cannot preserve
* ``charter`` -- key = a constellation id the registry file names, value = the
  longest verified charter chain the witness learned for it (by gossip or ADOPT;
  extensions of the file's chains only). A restarted witness
  merges these into the registry file's chains, so it never starts with a
  registry older than its own membership (stores written before have none)

Each ``append`` is one transaction committed in WAL mode with
``synchronous=FULL`` (or, where the filesystem refuses WAL, in ``DELETE`` mode
with ``synchronous=EXTRA``; the mode is read back and the store refuses to open
in any other, see ``sigil/durability.py``), so once it returns the rows survive a
crash or power loss, and a batch is applied entirely or not at all. On macOS the
flushes are full ones (``F_FULLFSYNC``). The same transaction
deletes the rows a batch supersedes, so the table keeps one row per
``(kind, key)`` (a store written before that may hold more; ``load`` still
takes the last).
"""

import json
import sqlite3

from .durability import configure_sqlite
from .encoding import canonical


WAL_AUTOCHECKPOINT_PAGES = 128


class WitnessStore:
    def __init__(self, path: str):
        # Callers serialise access (WitnessServer holds one lock per witness),
        # but its handler threads differ per request.
        self.db = sqlite3.connect(path, isolation_level=None, check_same_thread=False)
        # WAL + synchronous=FULL, or (where the filesystem refuses WAL) DELETE + EXTRA, read back and
        # verified; anything else raises DurabilityError and the daemon does not start (sigil/durability.py).
        self.journal_mode = configure_sqlite(self.db, path, "witness store")
        # SQLite's default (1000 pages, 4 MiB) lets the log fill a small volume: a checkpoint
        # has to *grow* the database file, so once the log used the last free byte no write could
        # ever succeed again, and the witness refused every vote until restarted on a larger
        # disk (found by the chaos harness's 2 MiB store tmpfs). A short log keeps the footprint
        # at a few hundred KiB over the data, for an extra fsync every few spends.
        self.db.execute(f"PRAGMA wal_autocheckpoint={WAL_AUTOCHECKPOINT_PAGES}")
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS log ("
            "seq INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, key TEXT NOT NULL, value TEXT NOT NULL)"
        )
        self.db.execute("CREATE INDEX IF NOT EXISTS log_kind_key ON log (kind, key)")

    def append(self, entries: list[tuple[str, str, object]]) -> None:
        """Durably append ``(kind, key, value)`` entries as one atomic batch.

        Older rows for the same ``(kind, key)`` are deleted in the same
        transaction: only the last value counts, and keeping every earlier
        one made a sigil's record cost the sum of all its past sizes.
        """
        rows = [(kind, key, canonical(value).decode()) for kind, key, value in entries]
        self._write(rows)

    def _write(self, rows: list) -> None:
        """One transaction. Whatever fails, it ends rolled back, so the connection stays usable."""
        try:
            self.db.execute("BEGIN IMMEDIATE")
            self.db.executemany("DELETE FROM log WHERE kind = ? AND key = ?", [r[:2] for r in rows])
            self.db.executemany("INSERT INTO log (kind, key, value) VALUES (?, ?, ?)", rows)
            self.db.execute("COMMIT")
        except BaseException:
            try:
                if self.db.in_transaction:
                    self.db.execute("ROLLBACK")
            except sqlite3.Error:
                pass
            raise

    def load(self) -> dict:
        """Replay the log into the witness state, including its pinned stamp key."""
        state = {"pk": None, "member": None, "frozen": False, "records": {}, "stamps": set(),
                 "stamp_key": None, "format": 0, "charters": {}, "init": None}
        for kind, key, value in self.db.execute("SELECT kind, key, value FROM log ORDER BY seq"):
            v = json.loads(value)
            if kind == "format":
                if not (isinstance(v, int) and not isinstance(v, bool) and 0 <= v <= 3):
                    # 3 pins the stamp key; older binaries must refuse this store.
                    raise ValueError(f"store format {v!r} is newer than this version reads")
                state["format"] = v
            elif kind == "charter":
                state["charters"][key] = v
            elif kind == "record":
                state["records"][key] = v
            elif kind == "stamp":
                state["stamps"].add(key)
            elif kind == "stamp_key":
                state["stamp_key"] = v
            elif kind in ("pk", "member", "frozen", "init"):
                state[kind] = v
        return state

    def close(self) -> None:
        self.db.close()


def restore_charters(registry, charters: dict) -> dict:
    """Merge the charter chains a store kept into ``registry``; returns ``{cid: length}`` kept.

    Only chains of constellations the registry file already names are restored (the
    store keeps no others, see ``charter_entries``; rows an older version wrote for
    others are ignored, so gossip's constellation cap never becomes permanent). Each
    chain is verified again on entry. One that does not verify, is malformed, or forks
    from the registry file's, is ignored: the registry stays as the file has it, and a
    witness that then lacks its own charter version refuses to vote (fail closed).
    """
    saved = {}
    for cid, chain in charters.items():
        if cid not in registry:
            continue
        try:
            registry.add_chain(cid, chain)
        except (ValueError, KeyError, TypeError, AttributeError):
            continue
        saved[cid] = len(chain)
    return saved


def charter_entries(registry, saved: dict, keep) -> list:
    """``charter`` entries for every chain of a constellation in ``keep`` (those the registry
    file names) that ``registry`` holds beyond what ``saved`` says the store has (and updates
    ``saved``). A chain only gossip introduced is not persisted: wallets hand it over again
    with the evidence that needs it."""
    out = []
    for cid in sorted(keep):
        chain = registry.chain(cid)
        if len(chain) > saved.get(cid, 0):
            out.append(("charter", cid, chain))
            saved[cid] = len(chain)
    return out
