"""A hand-over cut into pages (docs/WIRE.md "Hand-over in pages", docs/design/HANDOVER_SIZE.md).

ADOPT and STANDBY take a hand-over as a list of snapshots and begin by taking their union. A paged
hand-over is the same union, cut into pages in sorted sigil order. Each page is itself a snapshot; the
adopter stages the pages and commits them as one ADOPT (or STANDBY) of ``snapshots = pages``, so it
ends with exactly what one request holding the same evidence would give it, or with nothing.

Pages are bound to one hand-over: the adopter is told first which pages there are (their digests and
total size, for one constellation, version and charter), takes no page that is not one of them, and
commits only when it holds every one. The canonical bytes of a page are what is digested.

``rust/sigil-witness/src/paging.rs`` is the same.
"""

import hashlib
import json
import threading
import time

from .encoding import DOMAIN, canonical, digest, is_hash, is_int

FEATURE = "paged-handover"
PAGE_BYTES = 8 << 20            # what a sender aims at per page; a member answers a larger snapshot in pages
MAX_PAGE_BYTES = 32 << 20       # the largest page an adopter takes (canonical bytes)
MAX_PAGE_BODY = MAX_PAGE_BYTES + (64 << 10)  # ... and its request body
MAX_HANDOVER_BYTES = 1 << 30    # all pages of one hand-over together
MAX_PAGES = 4096
STAGE_IDLE = 600.0              # a staged hand-over (or a snapshot held for paging) unused this long is dropped
STAGE_RATE = 64 << 10           # ... and any, this long plus its size at this rate after it was begun
METHODS = ("handover_begin", "handover_page", "handover_commit", "snapshot_page")
BODY_LIMITS = {"handover_begin": 1 << 20, "handover_page": MAX_PAGE_BODY, "snapshot_page": 1 << 20}


def page_digest(data: bytes) -> str:
    """The digest of a page's canonical bytes (``encoding.digest("handover-page", page)``)."""
    h = hashlib.blake2b(digest_size=32)
    h.update(DOMAIN + b"handover-page\x00")
    h.update(data)
    return h.hexdigest()


def handover_id(cid: str, version: int, charter: str, pages: list, size: int) -> str:
    """The name of one hand-over: what it is for and every page of it."""
    return digest("handover", {"constellation": cid, "version": version, "charter": charter, "pages": pages,
                               "bytes": size})


def _entry(x):
    """``enc(x)``, or a key unique to ``x`` if it has none (in-process callers only)."""
    try:
        return canonical(x)
    except (ValueError, TypeError, RecursionError):
        return id(x)


def union_into(evidence: dict, seen: dict, snapshot) -> None:
    """The union ADOPT and STANDBY take: per sigil each distinct object entry once, in the order first
    seen; a snapshot that is not an object and a log that is not a list are skipped."""
    if not isinstance(snapshot, dict):
        return
    for sigil, log in snapshot.items():
        if not (isinstance(sigil, str) and isinstance(log, list)):
            continue
        kept, have = evidence.setdefault(sigil, []), seen.setdefault(sigil, set())
        for e in log:
            if isinstance(e, dict):
                k = _entry(e)
                if k not in have:
                    have.add(k)
                    kept.append(e)


def union_groups(snapshots):
    """``(evidence, seen)`` of the union of ``snapshots``, in one group; of ``Pages``, in one group per
    page, so that only a page at a time is held parsed. Every sigil is in exactly one group, with all
    its entries."""
    if isinstance(snapshots, Pages):
        yield from snapshots.groups()
        return
    evidence: dict = {}
    seen: dict = {}
    for snap in snapshots:
        union_into(evidence, seen, snap)
    yield evidence, seen


class Pages:
    """The staged pages of one hand-over, as canonical bytes, in order."""

    def __init__(self, data: list):
        self.data = data

    def groups(self):
        evidence: dict = {}
        seen: dict = {}
        top = None
        for data in self.data:
            page = json.loads(data)
            if not page:
                continue
            low, high = min(page), max(page)
            if top is not None and low < top:
                # A sigil may continue on the next page, never come back later.
                raise ValueError("pages out of sigil order")
            top = high
            union_into(evidence, seen, page)
            done = sorted(s for s in evidence if s < high)
            yield {s: evidence.pop(s) for s in done}, {s: seen.pop(s) for s in done}
        yield evidence, seen


class Merged:
    """The union of the predecessors' snapshots, as a sender holds it: canonical bytes only."""

    def __init__(self):
        self.logs: dict = {}      # sigil -> {canonical entry: None}, in the order first seen
        self.size = 2             # canonical bytes of the whole as one snapshot, near enough

    def add(self, snapshot) -> None:
        if not isinstance(snapshot, dict):
            return
        for sigil, log in snapshot.items():
            if not (isinstance(sigil, str) and isinstance(log, list)):
                continue
            kept = self.logs.get(sigil)
            if kept is None:
                kept = self.logs[sigil] = {}
                self.size += len(canonical(sigil)) + 4
            for e in log:
                if isinstance(e, dict):
                    data = canonical(e)
                    if data not in kept:
                        kept[data] = None
                        self.size += len(data) + 1

    def snapshot(self) -> dict:
        """The union as one snapshot object, for a single ADOPT or STANDBY."""
        return {s: [json.loads(e) for e in log] for s, log in self.logs.items()}

    def pages(self, target: int) -> list:
        """The union as pages of about ``target`` canonical bytes each: the canonical bytes of snapshot
        objects, sigils in sorted order. A page is longer than ``target`` only if one entry is."""
        return cut(((s, list(self.logs[s])) for s in sorted(self.logs)), target)


def cut(logs, target: int) -> list:
    """Pages of ``(sigil, [canonical entry])`` pairs given in sorted sigil order."""
    out: list = []
    page: list = []      # [key, [entries]]
    size = 2

    def close():
        out.append(b"{" + b",".join(k + b":[" + b",".join(es) + b"]" for k, es in page) + b"}")
        page.clear()

    for sigil, entries in logs:
        key = canonical(sigil)
        if page and size + len(key) + 4 + (len(entries[0]) + 1 if entries else 0) > target:
            close()
            size = 2
        page.append([key, []])
        size += len(key) + 4
        for e in entries:
            if page[-1][1] and size + len(e) + 1 > target:
                close()
                page.append([key, []])
                size = 2 + len(key) + 4
            page[-1][1].append(e)
            size += len(e) + 1
    if page:
        close()
    return out


def capture(charter: str, snapshot: dict, target: int):
    """``(name, pages)`` of a FREEZE or SUCCEED snapshot for successor charter ``charter`` (its hash),
    or None if it fits one page and is answered whole."""
    logs = [(s, [canonical(e) for e in snapshot[s]]) for s in sorted(snapshot)]
    size = sum(len(e) + 1 for _s, log in logs for e in log)
    if size <= target:
        return None
    pages = cut(logs, max(target, size // (MAX_PAGES // 2)))
    return digest("capture", [charter, [page_digest(p) for p in pages]]), pages


class Slot:
    """At most one of something a caller holds between requests (a staged hand-over, a snapshot held
    for paging), dropped when unused for ``idle`` seconds or older than its deadline."""

    def __init__(self, idle: float = STAGE_IDLE, clock=time.monotonic):
        self.idle, self.clock = idle, clock
        self.value = None
        self._used = self._end = 0.0
        self._timer = None
        self._lock = threading.Lock()

    def put(self, value, size: int) -> None:
        with self._lock:
            self.value = value
            self._used = self.clock()
            self._end = self._used + self.idle + size / STAGE_RATE
            self._arm()

    def get(self):
        with self._lock:
            self._expire()
            if self.value is not None:
                self._used = self.clock()
            return self.value

    def clear(self) -> None:
        with self._lock:
            self.value = None
            self._disarm()

    def _expire(self) -> None:
        now = self.clock()
        if self.value is not None and (now - self._used > self.idle or now > self._end):
            self.value = None
            self._disarm()

    def _disarm(self) -> None:
        if self._timer is not None:
            self._timer.cancel()
            self._timer = None

    def _arm(self) -> None:
        self._disarm()
        self._timer = threading.Timer(max(0.05, min(self.idle, self._end - self.clock())), self._tick)
        self._timer.daemon = True
        self._timer.start()

    def _tick(self) -> None:
        with self._lock:
            self._expire()
            if self.value is not None:
                self._arm()


class Staging:
    """The adopter's side: the one hand-over being staged. Held in memory only, so a restart forgets it
    and the sender starts again; nothing of it is a record until the commit."""

    def __init__(self, idle: float = STAGE_IDLE):
        self.slot = Slot(idle)

    def begin(self, body: dict) -> dict:
        """Open (or resume) the hand-over ``body`` describes; ``{handover, staged}``."""
        cid, version, charter = body["constellation"], body["version"], body["charter"]
        pages, size = body["pages"], body["bytes"]
        if not (is_hash(cid) and is_int(version) and is_hash(charter)):
            raise ValueError("constellation, version or charter malformed")
        if not (isinstance(pages, list) and 1 <= len(pages) <= MAX_PAGES and all(is_hash(p) for p in pages)):
            raise ValueError(f"pages must be 1 to {MAX_PAGES} digests")
        if not (is_int(size) and 0 < size <= MAX_HANDOVER_BYTES):
            raise ValueError("bytes must be a positive integer within the hand-over limit")
        name = handover_id(cid, version, charter, pages, size)
        held = self.slot.get()
        if held is None or held["id"] != name:
            # One at a time: a new description replaces an abandoned one.
            held = {"id": name, "constellation": cid, "version": version, "digests": list(pages), "bytes": size,
                    "pages": {}, "staged": 0}
            self.slot.put(held, size)
        return {"handover": name, "staged": sorted(held["pages"])}

    def _held(self, name) -> dict:
        from .witness import Rejected
        held = self.slot.get()
        if held is None or held["id"] != name:
            raise Rejected("no such hand-over is staged: begin it again")
        return held

    def page(self, body: dict) -> dict:
        from .witness import Rejected
        name, index, page = body["handover"], body["index"], body["page"]
        held = self._held(name)
        if not (is_int(index) and 0 <= index < len(held["digests"])):
            raise ValueError("index must be the number of a page of the hand-over")
        if not isinstance(page, dict):
            raise ValueError("page must be an object")
        data = canonical(page)
        if len(data) > MAX_PAGE_BYTES:
            raise ValueError("page too large")
        if page_digest(data) != held["digests"][index]:
            raise Rejected("not the page the hand-over names at this index")
        if index not in held["pages"]:
            if held["staged"] + len(data) > held["bytes"]:
                raise Rejected("the pages are larger than the hand-over says")
            held["pages"][index] = data
            held["staged"] += len(data)
        return {"staged": len(held["pages"])}

    def complete(self, name) -> tuple:
        """``(constellation, version, Pages)`` of the hand-over, if every page of it is staged."""
        from .witness import Rejected
        held = self._held(name)
        n = len(held["digests"])
        if len(held["pages"]) != n:
            raise Rejected(f"hand-over incomplete: {len(held['pages'])} of {n} pages staged")
        if held["staged"] != held["bytes"]:
            raise Rejected("the pages are not the size the hand-over says")
        return held["constellation"], held["version"], Pages([held["pages"][i] for i in range(n)])

    def clear(self) -> None:
        self.slot.clear()
