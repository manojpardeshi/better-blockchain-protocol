"""The stamp desk: how a witness's stamps are paid for (docs/design/PAID_STAMPS.md, docs/WIRE.md "Stamp desk").

A witness blind-signs stamps only for its operator (``sell_stamp`` is an operator call). The desk is
the operator's process that sells them: it holds an ordinary Sigil wallet and a scoped stamp token,
quotes a one-time address, verifies and receives a Sigil payment with the normal holder-side
validator, and only then asks its witness to blind-sign the buyer's blinded serials. The witness
never sees a payment and stays blind to value; the desk never sees a serial.

``Desk`` is the state machine (no HTTP): ``quote`` -> ``purchase`` -> signatures, plus the free
``starter`` allowance that lets a wallet with no stamps pay for its first ones. ``DeskServer``
serves it over HTTP. Both are driven by ``python -m sigil.deskd``.

Durability (PAID_STAMPS section 5): ``desk.db`` holds each purchase's state machine
(``quoted`` -> ``paying`` -> ``paid`` -> ``delivered``) and the starter quota; each step is
committed before the next side effect, and the desk wallet is saved before a purchase is marked
paid. A purchase is idempotent on the client's ``purchase_id``: replaying it returns the same
signatures and never charges twice. The environment variable ``SIGIL_DESK_CRASH_AT`` names a
point at which the desk SIGKILLs itself (``CRASH_POINTS``), for the crash tests.
"""

import json
import os
import re
import signal
import sqlite3
import threading
import time

from . import model, wallet_store
from .durability import configure_sqlite
from .crypto import KeyPair, verify
from .encoding import MAX_DEPTH, digest, portable
from .gossip import MAX_CHAIN
from .ratelimit import (DEFAULT_BURST, DEFAULT_RATE, IDLE_TIMEOUT, MAX_CLIENT_CONNECTIONS, MAX_CONNECTIONS,
                        ConnectionLimiter, FORWARDED_HEADER, RateLimiter, TrustedProxies, client_key, is_loopback)
from .server import _HTTPServer, tls_server_context
from .stamps import parse_hex
from .validate import Dossier, InvalidDossier
from .witness import Rejected

SCHEMA = 1
QUOTE_TAG = "desk-quote"             # domain of the desk's signature on a quote
MAX_PURCHASE_BODY = 16 << 20         # a payment file: V1_SCOPE 5.1's dossier size cap
MAX_BODY = 64 << 10                  # every other request
MAX_PURCHASE_BYTES_IN_FLIGHT = 64 << 20  # purchase bodies being read and parsed at once, in all (DESK-6)
MAX_REFS = 256                       # outputs of one payment transition a purchase may list
MAX_TRANSITIONS = 2_000              # transitions the desk does not already hold (V1_SCOPE 5.1); never above the validator's
MAX_OPEN_PER_CLIENT = 8
MAX_OPEN_TOTAL = 10_000
UNPAID_RETENTION = 24 * 3600         # an expired, unpaid quote row is kept this long
PAY_GRACE = 12 * 3600                # a payment for an expired quote is still honoured this long (below UNPAID_RETENTION)
RETENTION = 30 * 24 * 3600           # a delivered purchase is kept this long, for late retries
PRUNE_EVERY = 60                     # seconds between prunes
PURCHASE_ID = re.compile(r"[0-9a-f]{64}")

# Points where SIGIL_DESK_CRASH_AT makes the desk kill itself (tests/integration/test_desk_crash.py).
CRASH_POINTS = ("after_quote_address", "after_quote_insert", "after_bind", "after_receive_save",
                "after_paid", "after_sign", "after_deliver_commit", "starter_after_commit")

def _crash(point: str, desk=None) -> None:
    """Die here if ``SIGIL_DESK_CRASH_AT`` names ``point``; tests set ``desk.crash_hook(point)`` instead (it may raise)."""
    hook = getattr(desk, "crash_hook", None)
    if hook is not None:
        hook(point)
    elif os.environ.get("SIGIL_DESK_CRASH_AT") == point:
        os.kill(os.getpid(), signal.SIGKILL)


# ------------------------------------------------------------------ errors

class DeskError(Exception):
    """A refusal with its HTTP answer: ``status``, ``kind`` and message (WIRE.md "Stamp desk")."""

    status, kind, retryable = 500, "internal", False

    def __init__(self, message: str, *, retry_after: int | None = None):
        super().__init__(message)
        self.retry_after = retry_after

    def body(self) -> dict:
        out = {"error": self.kind, "message": str(self), "vote": None}
        if self.retryable:
            out["retryable"] = True
        if self.retry_after is not None:
            out["retry_after"] = self.retry_after
        return out


class BadRequest(DeskError):
    status, kind = 400, "bad_request"


class Refused(DeskError):
    status, kind = 403, "rejected"


class Conflicted(DeskError):
    status, kind = 409, "conflict"


class Unavailable(DeskError):
    """A condition that clears by itself: retry the same request (HTTP 503)."""

    status, kind, retryable = 503, "rejected", True


class DeskConfigError(Exception):
    """The desk's configuration does not match its witness or its own pinned state."""


# ------------------------------------------------------------------- store

class DeskStore:
    """``desk.db``: the purchases state machine and the starter quota (SQLite, WAL, synchronous=FULL)."""

    COLUMNS = ("purchase_id", "client", "count", "asset", "amount", "address", "sigil", "expires", "created",
               "updated", "state", "blinded", "blinded_hash", "signatures")

    def __init__(self, path: str):
        self.db = sqlite3.connect(path, isolation_level=None, check_same_thread=False)
        self._lock = threading.RLock()
        self.journal_mode = configure_sqlite(self.db, path, "stamp desk database")
        self.db.execute("CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL)")
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS purchases (purchase_id TEXT PRIMARY KEY, client TEXT NOT NULL, "
            "count INTEGER NOT NULL, asset TEXT NOT NULL, amount INTEGER NOT NULL, address TEXT NOT NULL, "
            "sigil TEXT NOT NULL UNIQUE, expires INTEGER NOT NULL, created INTEGER NOT NULL, "
            "updated INTEGER NOT NULL, state TEXT NOT NULL, blinded TEXT, blinded_hash TEXT, signatures TEXT)")
        self.db.execute("CREATE INDEX IF NOT EXISTS purchases_client ON purchases (client, state, expires)")
        self.db.execute(
            "CREATE TABLE IF NOT EXISTS starter (client TEXT PRIMARY KEY, window_start INTEGER NOT NULL, "
            "used INTEGER NOT NULL)")
        schema = self.meta("schema")
        if schema is None:
            self.set_meta("schema", str(SCHEMA))
        elif schema != str(SCHEMA):
            raise DeskConfigError(f"{path}: desk database schema {schema} is not understood (this is {SCHEMA})")

    def close(self) -> None:
        with self._lock:
            self.db.close()

    def meta(self, key: str) -> str | None:
        with self._lock:
            row = self.db.execute("SELECT value FROM meta WHERE key = ?", (key,)).fetchone()
        return row[0] if row else None

    def set_meta(self, key: str, value: str) -> None:
        with self._lock:
            self.db.execute("INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)", (key, value))

    def _rows(self, sql: str, args=()) -> list[dict]:
        with self._lock:
            cur = self.db.execute(sql, args)
            names = [d[0] for d in cur.description]
            return [dict(zip(names, r)) for r in cur.fetchall()]

    def get(self, purchase_id: str) -> dict | None:
        rows = self._rows("SELECT * FROM purchases WHERE purchase_id = ?", (purchase_id,))
        return rows[0] if rows else None

    def by_state(self, state: str) -> list[dict]:
        return self._rows("SELECT * FROM purchases WHERE state = ?", (state,))

    def insert(self, row: dict) -> None:
        with self._lock:
            self.db.execute(f"INSERT INTO purchases ({', '.join(self.COLUMNS)}) VALUES ({', '.join('?' * len(self.COLUMNS))})",
                            tuple(row.get(c) for c in self.COLUMNS))

    def open_quotes(self, now: int, client: str | None = None) -> int:
        sql, args = "SELECT COUNT(*) FROM purchases WHERE state = 'quoted' AND expires >= ?", [now]
        if client is not None:
            sql, args = sql + " AND client = ?", args + [client]
        with self._lock:
            return self.db.execute(sql, args).fetchone()[0]

    def transition(self, purchase_id: str, state: str, *, now: int, frm: tuple | None = None, **cols) -> None:
        """Set ``state`` (and ``cols``) in one committed statement, only from a state in ``frm``."""
        sets = ["state = ?", "updated = ?"] + [f"{c} = ?" for c in cols]
        args = [state, now, *cols.values(), purchase_id]
        sql = f"UPDATE purchases SET {', '.join(sets)} WHERE purchase_id = ?"
        if frm:
            sql += f" AND state IN ({', '.join('?' * len(frm))})"
            args += list(frm)
        with self._lock:
            cur = self.db.execute(sql, args)
            if cur.rowcount != 1:
                raise RuntimeError(f"purchase {purchase_id[:12]} is not in state {frm}")

    def stale_unpaid(self, now: int) -> list[dict]:
        """Quoted rows that expired more than ``UNPAID_RETENTION`` ago: nothing can be bought with them."""
        return self._rows("SELECT * FROM purchases WHERE state = 'quoted' AND expires < ?", (now - UNPAID_RETENTION,))

    def prune(self, now: int, retention: int, starter_window: int) -> int:
        with self._lock:
            a = self.db.execute("DELETE FROM purchases WHERE state = 'quoted' AND expires < ?",
                                (now - UNPAID_RETENTION,)).rowcount
            b = self.db.execute("DELETE FROM purchases WHERE state = 'delivered' AND updated < ?",
                                (now - retention,)).rowcount
            self.db.execute("DELETE FROM starter WHERE window_start < ?", (now - 2 * starter_window,))
        return a + b

    def starter_take(self, client: str, n: int, now: int, count: int, window: int) -> tuple[bool, int, int]:
        """Take ``n`` of ``client``'s allowance and commit: ``(taken, remaining, retry_after)``."""
        with self._lock:
            self.db.execute("BEGIN IMMEDIATE")
            try:
                row = self.db.execute("SELECT window_start, used FROM starter WHERE client = ?", (client,)).fetchone()
                start, used = (now, 0) if row is None or now >= row[0] + window else row
                remaining = max(0, count - used)
                if n > remaining:
                    self.db.execute("COMMIT")
                    return False, remaining, max(1, start + window - now)
                self.db.execute("INSERT OR REPLACE INTO starter (client, window_start, used) VALUES (?, ?, ?)",
                                (client, start, used + n))
            except BaseException:
                self.db.execute("ROLLBACK")
                raise
            self.db.execute("COMMIT")
            return True, remaining - n, 0


# -------------------------------------------------------------------- desk

def _hex(x: int) -> str:
    return format(x, "x")


def quote_payload(q: dict) -> dict:
    """What the desk signs (domain ``desk-quote``): the terms of one purchase and its address's sigil."""
    return {k: q[k] for k in ("purchase_id", "count", "asset", "amount", "sigil", "expires")}


def verify_quote(q: dict, desk_pk: str) -> bool:
    """Is ``q`` a well-formed quote signed by ``desk_pk``? Its ``sigil`` is computed from its address."""
    try:
        payload = quote_payload(dict(q, sigil=model.sigil_of(q["address"])))
        return q["desk"] == desk_pk and isinstance(q["sig"], str) and verify(desk_pk, QUOTE_TAG, payload, q["sig"])
    except (KeyError, TypeError, ValueError):
        return False


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _dossier_of(obj) -> Dossier:
    if not isinstance(obj, dict) or not all(isinstance(obj.get(k), dict) for k in ("transitions", "seals", "charters")):
        raise BadRequest("payment.dossier must hold transitions, seals and charters objects")
    d = Dossier()
    d.transitions, d.seals, d.charters = obj["transitions"], obj["seals"], obj["charters"]
    return d


class Desk:
    """The stamp desk of one witness. All methods are thread-safe.

    ``wallet`` is the desk's ordinary wallet (``wallet_dir`` is where it is saved; it must have
    ``on_pledge`` set if it ever spends), ``witness`` a client of its stamp-selling witness
    (``RemoteWitness`` with the scoped stamp token), ``key`` the desk's Ed25519 key. ``asset`` and
    ``price`` are the price of one stamp; quotes' addresses live at ``payment_home``.
    """

    def __init__(self, wallet, wallet_dir: str, store: DeskStore, witness, key: KeyPair, *, asset: str,
                 price: int, payment_home: str, public_url: str, max_batch: int = 64, quote_ttl: int = 900,
                 starter_count: int = 3, starter_window: int = 86_400, retention: int = RETENTION,
                 max_open_per_client: int = MAX_OPEN_PER_CLIENT, max_open_total: int = MAX_OPEN_TOTAL,
                 max_transitions: int = MAX_TRANSITIONS, pay_grace: int = PAY_GRACE, clock=None, save=None):
        if not (_is_int(price) and price > 0 and 1 <= max_batch <= 1024 and quote_ttl > 0 and starter_count >= 0
                and starter_window > 0):
            raise ValueError("price, max_batch (1..1024), quote_ttl and starter settings must be positive")
        if not (_is_int(pay_grace) and 0 <= pay_grace < UNPAID_RETENTION):
            raise ValueError("pay_grace must be from 0 to less than the unpaid-quote retention (the key is forgotten then)")
        self.pay_grace = pay_grace
        self.crash_hook = None   # tests: called with the name of each crash point; it may raise
        self.wallet, self.wallet_dir, self.store, self.witness, self.key = wallet, wallet_dir, store, witness, key
        self.asset, self.price, self.payment_home, self.public_url = asset, price, payment_home, public_url.rstrip("/")
        self.max_batch, self.quote_ttl = max_batch, quote_ttl
        self.starter_count, self.starter_window, self.retention = starter_count, starter_window, retention
        self.max_open_per_client, self.max_open_total, self.max_transitions = max_open_per_client, max_open_total, max_transitions
        self.clock = clock or (lambda: int(time.time()))
        self._save = save or (lambda: wallet_store.save(self.wallet, self.wallet_dir))
        self._wallet_lock = threading.RLock()
        self._quote_lock = threading.Lock()   # the open-quote caps are checked and the quote inserted under it
        self._plocks = [threading.Lock() for _ in range(64)]
        self._pruned = 0.0
        if not self.wallet.policy.trusts(payment_home):
            raise DeskConfigError("the desk wallet does not trust the payment home")

    # ------------------------------------------------------------- setup

    def advertisement(self) -> dict:
        """What the witness must advertise as ``desk`` in ``/v0/info`` (``witnessd --desk-config``)."""
        return {"url": self.public_url, "pk": self.key.pk, "asset": self.asset, "amount": self.price,
                "max_batch": self.max_batch}

    def check_witness(self) -> None:
        """Refuse to run unless the witness is the one this desk is pinned to and advertises this desk.

        The first start pins the witness key and its stamp key in ``desk.db``; a later start with
        another key (a swapped sidecar, a different witness) is refused, because every stamp
        signed under the old key would be worthless.
        """
        w = self.witness
        if w.stamps is None:
            raise DeskConfigError("the witness does not sell stamps (it was started without --stamps)")
        stamp_key = {"n": _hex(w.stamps.public["n"]), "e": _hex(w.stamps.public["e"])}
        for key, now in (("desk_pk", self.key.pk), ("witness_pk", w.pk), ("stamp_key", json.dumps(stamp_key, sort_keys=True))):
            pinned = self.store.meta(key)
            if pinned is None:
                self.store.set_meta(key, now)
            elif pinned != now:
                raise DeskConfigError(f"{key} differs from the one pinned in the desk database "
                                      "(a desk serves one witness and one stamp key for good)")
        if getattr(w, "desk", None) != self.advertisement():
            raise DeskConfigError("the witness does not advertise this desk in /v0/info "
                                  f"(it advertises {getattr(w, 'desk', None)!r}, expected {self.advertisement()!r}): "
                                  "start it with --desk-config")

    def info(self) -> dict:
        w = self.witness
        return {"pk": self.key.pk, "witness_pk": w.pk, "constellation": w.cid,
                "stamp_key": {"n": _hex(w.stamps.public["n"]), "e": _hex(w.stamps.public["e"])},
                "price": {"asset": self.asset, "amount": self.price}, "payment_home": self.payment_home,
                "max_batch": self.max_batch, "quote_ttl": self.quote_ttl, "pay_grace": self.pay_grace,
                "trusted": sorted(self.wallet.policy.trusted),
                "starter": {"count": self.starter_count, "window": self.starter_window} if self.starter_count else None}

    def _plock(self, purchase_id: str) -> threading.Lock:
        return self._plocks[int(purchase_id[:8], 16) % len(self._plocks)]

    def _prune(self, now: int) -> None:
        if time.monotonic() - self._pruned >= PRUNE_EVERY:
            self._pruned = time.monotonic()
            self._forget_stale_quotes(now)
            self.store.prune(now, self.retention, self.starter_window)

    def _forget_stale_quotes(self, now: int) -> None:
        """Drop the key and the issued sigil of every unpaid quote about to be deleted (DESK-4).

        Otherwise each quote, paid or not, leaves a key in the desk wallet for good, and a flood of
        unauthenticated quotes grows ``keys.json`` and ``state.json`` (rewritten whole on every save)
        without bound. The wallet is saved *before* the rows go: a crash in between leaves rows whose
        keys are already gone, which is harmless (they are expired and are pruned next time).
        """
        stale = self.store.stale_unpaid(now)
        if not stale:
            return
        with self._wallet_lock:
            held = {h["sigil"] for h in self.wallet.holdings.values()}
            for row in stale:
                if row["sigil"] in held:
                    continue
                self.wallet.issued.discard(row["sigil"])
                try:
                    pk = json.loads(row["address"])["lock"]["pk"]
                except (KeyError, TypeError, ValueError):
                    continue
                self.wallet.keys.pop(pk, None)
                self.wallet.seeds.pop(pk, None)
            self._save()

    # ------------------------------------------------------------- quote

    def _quote_of(self, row: dict) -> dict:
        q = {"purchase_id": row["purchase_id"], "count": row["count"], "asset": row["asset"], "amount": row["amount"],
             "address": json.loads(row["address"]), "sigil": row["sigil"], "expires": row["expires"]}
        q["desk"] = self.key.pk
        q["sig"] = self.key.sign(QUOTE_TAG, quote_payload(q))
        del q["sigil"]
        return q

    def quote(self, purchase_id, count, client: str = "local") -> dict:
        if not (isinstance(purchase_id, str) and PURCHASE_ID.fullmatch(purchase_id)):
            raise BadRequest("purchase_id must be 64 lowercase hex characters")
        if not (_is_int(count) and 1 <= count <= self.max_batch):
            raise BadRequest(f"count must be an integer from 1 to {self.max_batch}")
        now = int(self.clock())
        self._prune(now)
        with self._plock(purchase_id):
            row = self.store.get(purchase_id)
            if row is not None:
                if row["count"] != count:
                    raise Conflicted("purchase_id is already quoted for a different count")
                return self._quote_of(row)
            with self._quote_lock:  # DESK-1: the caps and the insert are one step, or racing quotes all pass
                if (self.store.open_quotes(now, client) >= self.max_open_per_client
                        or self.store.open_quotes(now) >= self.max_open_total):
                    raise Refused("too many open quotes")
                with self._wallet_lock:
                    address = self.wallet.address(self.payment_home)
                    self._save()  # the key and the issued sigil are durable before the address leaves (Q1)
                _crash("after_quote_address", self)
                self.store.insert({"purchase_id": purchase_id, "client": client, "count": count, "asset": self.asset,
                                   "amount": count * self.price, "address": json.dumps(address, sort_keys=True),
                                   "sigil": model.sigil_of(address), "expires": now + self.quote_ttl, "created": now,
                                   "updated": now, "state": "quoted"})
            _crash("after_quote_insert", self)
            return self._quote_of(self.store.get(purchase_id))

    # ---------------------------------------------------------- purchase

    def _blinded(self, blinded) -> list[int]:
        n = self.witness.stamps.public["n"]
        if not isinstance(blinded, list) or not blinded or len(blinded) > self.max_batch:
            raise BadRequest(f"blinded must be a list of 1 to {self.max_batch} hex values")
        try:
            vals = [parse_hex(b) for b in blinded]
        except ValueError as e:
            raise BadRequest(str(e)) from None
        if len(set(vals)) != len(vals) or not all(0 < v < n for v in vals):
            raise BadRequest("blinded values must be distinct integers in (0, n)")
        return vals

    def _refs(self, payment) -> tuple[Dossier, list]:
        if not isinstance(payment, dict) or not isinstance(payment.get("refs"), list):
            raise BadRequest("payment must hold a dossier and refs")
        refs = payment["refs"]
        if not 1 <= len(refs) <= MAX_REFS or not all(
                isinstance(r, dict) and set(r) == {"tx", "i"} and isinstance(r["tx"], str) and _is_int(r["i"])
                and r["i"] >= 0 for r in refs):
            raise BadRequest(f"payment.refs must list 1 to {MAX_REFS} {{tx, i}} references")
        return _dossier_of(payment.get("dossier")), refs

    def _within_limits(self, dossier: Dossier) -> bool:
        """The validator's own limits (the wallet policy's ``Limits``), applied before any verification (DESK-5).

        These need no signature work: how many transitions are new to the desk, how many charter chains
        and versions, how many inputs and outputs each transition lists, how many votes a seal carries,
        and no more seals than there are inputs to seal. ``max_transitions`` of the desk can only tighten
        the validator's bound.
        """
        lim = self.wallet.policy.limits
        held = self.wallet.dossier.transitions
        try:
            fresh = sum(1 for t in dossier.transitions if t not in held)
            if (fresh > min(self.max_transitions, lim.max_transitions) or len(dossier.charters) > lim.max_charter_chains
                    or not all(isinstance(c, list) and len(c) <= min(MAX_CHAIN, lim.max_charter_versions)
                               for c in dossier.charters.values())):
                return False
            inputs = 0
            for tx in dossier.transitions.values():
                body = tx["body"]
                if len(body["inputs"]) > lim.max_inputs or len(body["outputs"]) > lim.max_outputs:
                    return False
                inputs += len(body["inputs"])
            return len(dossier.seals) <= inputs and all(
                len(seal["votes"]) <= lim.max_votes_per_seal for seal in dossier.seals.values())
        except (KeyError, TypeError, AttributeError):
            return False

    def _signatures(self, blinded_hex: list[str]) -> list[str]:
        pub = self.witness.stamps.public
        out = []
        for b in blinded_hex:
            try:
                sig = self.witness.sell_stamp(int(b, 16))
            except Rejected as e:  # unreachable, or the witness refused (a wrong token is the operator's to fix)
                raise Unavailable("stamp service unavailable") from e
            if not 0 < sig < pub["n"] or pow(sig, pub["e"], pub["n"]) != int(b, 16):
                raise Unavailable("stamp service returned an invalid signature")
            out.append(_hex(sig))
        return out

    def _recover(self, row: dict, now: int) -> dict:
        """A ``paying`` row after a crash or a failed attempt: paid if the wallet holds the parcel, else quoted."""
        with self._wallet_lock:
            held = any(h["sigil"] == row["sigil"] for h in self.wallet.holdings.values())
        if held:
            self.store.transition(row["purchase_id"], "paid", now=now, frm=("paying",))
        else:
            self.store.transition(row["purchase_id"], "quoted", now=now, frm=("paying",), blinded=None, blinded_hash=None)
        return self.store.get(row["purchase_id"])

    def recover(self) -> int:
        """Settle every ``paying`` row (startup). Returns how many rows were found."""
        rows = self.store.by_state("paying")
        now = int(self.clock())
        for row in rows:
            self._recover(row, now)
        return len(rows)

    def purchase(self, purchase_id, payment, blinded) -> dict:
        if not (isinstance(purchase_id, str) and PURCHASE_ID.fullmatch(purchase_id)):
            raise BadRequest("purchase_id must be 64 lowercase hex characters")
        vals = self._blinded(blinded)
        blinded_hex = [_hex(v) for v in vals]
        bound = digest("desk-blinded", blinded_hex)
        dossier, refs = self._refs(payment)
        with self._plock(purchase_id):
            row = self.store.get(purchase_id)
            if row is None:
                raise Refused("unknown purchase")
            now = int(self.clock())
            if row["state"] == "paying":
                row = self._recover(row, now)
            if row["state"] == "delivered":
                if row["blinded_hash"] != bound:
                    raise Conflicted("purchase_id bound to a different request")
                return {"purchase_id": purchase_id, "signatures": json.loads(row["signatures"])}
            if row["state"] == "paid" and row["blinded_hash"] != bound:
                raise Conflicted("purchase_id bound to a different request")
            if row["state"] == "quoted":
                row = self._take_payment(row, dossier, refs, blinded_hex, bound, now)
            sigs = self._signatures(json.loads(row["blinded"]))
            _crash("after_sign", self)   # signed, not yet recorded: a retry signs the same values again
            self.store.transition(purchase_id, "delivered", now=int(self.clock()), frm=("paid",),
                                  signatures=json.dumps(sigs))
            _crash("after_deliver_commit", self)
            return {"purchase_id": purchase_id, "signatures": sigs}

    def _take_payment(self, row: dict, dossier: Dossier, refs: list, blinded_hex: list, bound: str, now: int) -> dict:
        """Steps 3-7 of PAID_STAMPS 4.3 for a ``quoted`` purchase: verify the payment, take custody, mark paid."""
        pid = row["purchase_id"]
        # A quote is a price offer, and the buyer's payment may be sealed before it expires and shown only
        # later (one payment pays many desks, and any of them can be down): the desk honours the quoted
        # price for ``pay_grace`` after ``expires``, as long as it still holds the address key (PAID_STAMPS 5).
        if now > row["expires"] + self.pay_grace:
            raise Refused("quote expired")
        if len(blinded_hex) != row["count"]:
            raise BadRequest(f"blinded must hold exactly {row['count']} values (the quote's count)")
        # The payment may pay other desks in the same transition (one transition, one output per desk): the
        # desk acts only on the output whose sigil is this quote's own one-time address, so an output meant
        # for another desk, or for another order of this desk, can never pay this quote (and vice versa).
        # The same output listed twice is still one output.
        mine = []
        for r in refs:
            try:
                if model.sigil_of(dossier.output(r)) == row["sigil"] and r not in mine:
                    mine.append(r)
            except (InvalidDossier, KeyError, TypeError, AttributeError, ValueError):
                continue
        if len(mine) != 1:
            raise Refused("payment not addressed to this quote")
        ref = mine[0]
        if not self._within_limits(dossier):
            raise Refused("payment too large")
        # DESK-3: a charter chain is learned by the desk's registry for good, so take only the chains of
        # constellations the desk trusts. History made of coins of any other constellation is refused
        # anyway (``untrusted constellation``), whatever charters it carries.
        trusted = self.wallet.policy.trusted
        if trusted is not None:
            dossier.charters = {c: ch for c, ch in dossier.charters.items() if c in trusted}
        address = json.loads(row["address"])
        with self._wallet_lock:
            try:  # verification without taking custody
                merged = Dossier().merge(self.wallet.dossier).merge(dossier)
                parcel = self.wallet.verifier.verify_parcel(merged, ref)
            except InvalidDossier as e:
                raise Refused(f"invalid payment: {e}") from None
            except (KeyError, TypeError, ValueError, AttributeError, RecursionError) as e:
                raise Refused(f"invalid payment: malformed dossier ({type(e).__name__})") from None
            if (parcel["asset"] != row["asset"] or parcel["amount"] != row["amount"] or parcel["home"] != address["home"]
                    or parcel["lock"] != address["lock"] or model.sigil_of(parcel) != row["sigil"]):
                raise Refused("payment does not match the quote")
            # P1: bind the blinded list before anything is taken.
            self.store.transition(pid, "paying", now=now, frm=("quoted",), blinded=json.dumps(blinded_hex),
                                  blinded_hash=bound)
            _crash("after_bind", self)
            try:
                self.wallet.receive(dossier, [ref], deep=True)
            except InvalidDossier as e:
                self._unbind(pid)
                if "too few" in str(e) or "deep confirmation failed" in str(e):  # unreachable homes look the same
                    raise Unavailable("the payment's home is unreachable: retry") from None
                raise Refused(f"payment cannot be accepted: {e}") from None
            except (KeyError, TypeError, ValueError, AttributeError, RecursionError) as e:
                self._unbind(pid)
                raise Refused(f"invalid payment: malformed dossier ({type(e).__name__})") from None
            self._save()  # P2: custody is durable before the purchase is marked paid
            _crash("after_receive_save", self)
            self.store.transition(pid, "paid", now=int(self.clock()), frm=("paying",))  # P3
            _crash("after_paid", self)
        return self.store.get(pid)

    def _unbind(self, pid: str) -> None:
        self.store.transition(pid, "quoted", now=int(self.clock()), frm=("paying",), blinded=None, blinded_hash=None)

    # ----------------------------------------------------------- starter

    def starter(self, blinded, client: str) -> dict:
        if not self.starter_count:
            raise Refused("this desk offers no starter allowance")
        vals = self._blinded(blinded)
        if len(vals) > self.starter_count:
            raise BadRequest(f"at most {self.starter_count} values per request")
        now = int(self.clock())
        self._prune(now)
        ok, remaining, retry = self.store.starter_take(client, len(vals), now, self.starter_count, self.starter_window)
        if not ok:
            raise Refused(f"starter allowance used ({remaining} left in this window)", retry_after=retry)
        _crash("starter_after_commit", self)  # S1: the allowance is spent before anything is signed
        return {"signatures": self._signatures([_hex(v) for v in vals]), "remaining": remaining}


# ------------------------------------------------------------------ server

class _ByteBudget:
    """How many bytes of purchase bodies the server holds in memory at once (DESK-6).

    A purchase body is read whole and parsed, and it arrives before the desk knows whether the
    purchase exists: an anonymous client declaring 16 MiB on each of its connections would otherwise
    hold gigabytes. A request that does not fit is answered 503 ``retryable`` before its body is read.
    """

    def __init__(self, total: int):
        self.total, self.used, self._lock = total, 0, threading.Lock()

    def take(self, n: int) -> bool:
        with self._lock:
            if self.used + n > self.total:
                return False
            self.used += n
            return True

    def give(self, n: int) -> None:
        with self._lock:
            self.used -= n


class DeskServer:
    """Serves one ``Desk`` over HTTP (docs/WIRE.md "Stamp desk"), with the witness server's admission control.

    ``rate_limit`` is requests per second per client (``None``: ``DEFAULT_RATE`` off loopback, none on
    loopback; ``0``: none); ``tls_cert`` and ``tls_key`` make the listener speak HTTPS. ``trusted_proxies``
    (CIDR strings, ``--trusted-proxy``) are reverse proxies whose ``X-Forwarded-For`` names the client for the
    rate limit and the starter allowance (``sigil.ratelimit.TrustedProxies``); from any other peer the header
    is ignored.
    """

    def __init__(self, desk: Desk, host: str = "127.0.0.1", port: int = 0, *, rate_limit: float | None = None,
                 rate_burst: int = DEFAULT_BURST, tls_cert: str | None = None, tls_key: str | None = None,
                 max_body_bytes_in_flight: int = MAX_PURCHASE_BYTES_IN_FLIGHT, trusted_proxies=()):
        from http.server import BaseHTTPRequestHandler
        if (tls_cert is None) != (tls_key is None):
            raise ValueError("tls_cert and tls_key go together")
        self.desk = desk
        self.budget = _ByteBudget(max_body_bytes_in_flight)
        tls = tls_server_context(tls_cert, tls_key) if tls_cert is not None else None
        if rate_limit is None:
            rate_limit = 0 if is_loopback(host) else DEFAULT_RATE
        self.limiter = RateLimiter(rate_limit, rate_burst) if rate_limit > 0 else None
        self.proxies = TrustedProxies(trusted_proxies)  # --trusted-proxy: whose X-Forwarded-For is believed
        server = self

        class Handler(BaseHTTPRequestHandler):
            timeout = IDLE_TIMEOUT

            def log_message(self, *args):
                pass

            def handle(self):
                import ssl
                if isinstance(self.connection, ssl.SSLSocket):
                    try:
                        self.connection.do_handshake()
                    except (OSError, ssl.SSLError):
                        return
                super().handle()

            def _client(self) -> str:
                return client_key(server.proxies.client(self.client_address[0],
                                                        self.headers.get_all(FORWARDED_HEADER, [])))

            def _admitted(self, body: bool) -> bool:
                if server.limiter is None:
                    return True
                wait = server.limiter.admit(self._client())
                if not wait:
                    return True
                if body:  # read and drop (bounded) what was sent, so the client reliably gets the answer
                    try:
                        left = int(self.headers.get("Content-Length", "0"))
                    except ValueError:
                        left = 0
                    left = max(0, min(left, MAX_BODY))
                    while left > 0:
                        chunk = self.rfile.read(min(left, 1 << 16))
                        if not chunk:
                            break
                        left -= len(chunk)
                self._reply(429, {"error": "rejected", "message": "rate limited", "vote": None}, {"Retry-After": str(wait)})
                return False

            def do_GET(self):
                if not self._admitted(False):
                    return
                if self.path.split("?", 1)[0] == "/v0/desk/info":
                    return self._reply(200, {"ok": server.desk.info()})
                self._reply(404, {"error": "bad_request", "message": "unknown path", "vote": None})

            def do_POST(self):
                if not self._admitted(True):
                    return
                held = 0
                try:
                    method = self.path.removeprefix("/v0/desk/")
                    if not self.path.startswith("/v0/desk/") or method not in ("quote", "purchase", "starter"):
                        return self._reply(404, {"error": "bad_request", "message": "unknown path", "vote": None})
                    try:
                        n = int(self.headers.get("Content-Length", "0"))
                    except ValueError:
                        n = -1
                    if not 0 <= n <= (MAX_PURCHASE_BODY if method == "purchase" else MAX_BODY):
                        raise BadRequest("body too large")
                    if method == "purchase":  # held until the request is answered: the parsed dossier is bigger than its bytes
                        if not server.budget.take(n):
                            self.close_connection = True
                            raise Unavailable("the desk is busy reading other payments: retry", retry_after=1)
                        held = n
                    try:
                        body = json.loads(self.rfile.read(n) or b"{}")
                    except (ValueError, RecursionError):
                        raise BadRequest("invalid JSON") from None
                    if not isinstance(body, dict):
                        raise BadRequest("body must be an object")
                    if not portable(body, MAX_DEPTH):
                        raise BadRequest("invalid JSON: not portable (WIRE.md)")
                    d = server.desk
                    if method == "quote":
                        result = d.quote(body.get("purchase_id"), body.get("count"), self._client())
                    elif method == "purchase":
                        result = d.purchase(body.get("purchase_id"), body.get("payment"), body.get("blinded"))
                    else:
                        result = d.starter(body.get("blinded"), self._client())
                    self._reply(200, {"ok": result})
                except DeskError as e:
                    self._reply(e.status, e.body())
                except Exception:  # noqa: BLE001 - never drop a connection without an answer
                    self._reply(500, {"error": "internal", "message": "internal error", "vote": None})
                finally:
                    server.budget.give(held)

            def _reply(self, code, obj, headers=None):
                data = json.dumps(obj).encode()
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                for k, v in (headers or {}).items():
                    self.send_header(k, v)
                self.end_headers()
                try:
                    self.wfile.write(data)
                except OSError:
                    pass

        conns = ConnectionLimiter(MAX_CONNECTIONS, MAX_CLIENT_CONNECTIONS if self.limiter is not None else None)
        self.httpd = _HTTPServer((host, port), Handler, conns, tls, proxies=self.proxies)
        self._thread = None

    @property
    def url(self) -> str:
        host, port = self.httpd.server_address[:2]
        return f"{'https' if self.httpd.tls is not None else 'http'}://{host}:{port}"

    def start(self) -> "DeskServer":
        self._thread = threading.Thread(target=self.httpd.serve_forever, daemon=True)
        self._thread.start()
        return self

    def serve_forever(self) -> None:
        self.httpd.serve_forever()

    def stop(self) -> None:
        self.httpd.shutdown()
        self.httpd.server_close()
