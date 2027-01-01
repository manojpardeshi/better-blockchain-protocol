"""Crash injection at every write point of the Python witness store (used by test_crash_sweep.py).

``python -m tests.crash_sweep child SCENARIO DIR [K PHASE]`` builds a small deterministic world, then
runs the scenario's operations (spend, release, freeze, settle, adopt) against a witness whose SQLite
connection is wrapped so that every *write* statement (BEGIN, DELETE, INSERT, COMMIT) is counted. With
``K PHASE`` the process ``os._exit``s, with no cleanup of any kind, just before (``before``) or just
after (``after``) the K-th write statement of the operations. Each answer the witness gives is appended
to ``DIR/answers.jsonl`` the moment the call returns: that is what a client could have received.

Without ``K PHASE`` the child runs to the end and writes ``DIR/trace.json``: the store's state after
every operation and the statement range each operation used, which is what a crashed run is compared
with. The world is deterministic (keys come from a counter, the clock is fixed), so a crashed run and
the baseline do the same writes.

Only the witness under test uses the faulty connection; every other member is in memory.
"""

import inspect
import json
import os
import sqlite3
import sys
import textwrap

from sigil import KeyPair, Network, locks, model, paging
from sigil.charter import charter_body, charter_hash
from sigil.encoding import canonical
from sigil.stamps import StampMint, blind, unblind
from sigil.store import WitnessStore
from sigil.witness import Rejected, Witness

CRASH_EXIT = 86
# A fixed 1024-bit stamp key (tests only), so a crashed run and the baseline sign the same stamps.
MINT_KEY = {
    "n": "c923c5f5274fbf1f575327d86b4c267cd51ed0d752873d35923b1aff80a4d63eb89da496f7f178f1073bc5ef9494828f576ceb8a30b9f25af7f1890bc196344f4639985116be9625e7ecbec131b09cf0f705d86af35acc4a3887889d1c0d354c214f202cfbea7739eca5b62e44f0472d4c4d108a15095b3e76ca627088e60a2d",
    "e": "10001",
    "d": "b24598a0ae550a0a573586ad547c4be87c6431a986a602e44655489a888490b74a9dbe5168348782e96c5b04fb659d4a3aac791f240ccaf741a6bc56c51fc1ffa6afdd796aa01d6227e3b09a47402ed4fa25a842599388bf3566299c9f35d5a49e7fb8c25997728f59710aa78c35bf5fb1c1b7593f0ef408b2c1e032c2662a81",
}


def test_mint() -> StampMint:
    return StampMint.from_numbers(*(int(MINT_KEY[k], 16) for k in ("n", "e", "d")))


def make_stamp(mint: StampMint, serial: str) -> dict:
    """The stamp for ``serial``: deterministic (an RSA-FDH signature is unique), whatever the blinding."""
    blinded, r = blind(mint.public, serial)
    return {"serial": serial, "sig": format(unblind(mint.public, mint.sign_blinded(blinded), r), "x")}

COMMIT_STATES: list | None = None  # baseline only: the store's state after every COMMIT since it was opened
WRITE_PREFIXES = ("BEGIN", "DELETE", "INSERT", "COMMIT", "ROLLBACK", "UPDATE")


def seeded_keys() -> None:
    """Make ``KeyPair.generate`` deterministic: the n-th key of the process is ``from_seed(n)``."""
    counter = iter(range(10**6))
    KeyPair.generate = classmethod(lambda cls: cls.from_seed(b"crash-sweep-%d" % next(counter)))


def state_of(store: WitnessStore) -> str:
    st = store.load()
    st["stamps"] = sorted(st["stamps"])
    return canonical(st).decode()


class FaultyConnection:
    """Wraps a ``sqlite3.Connection``: counts write statements and dies at the chosen one."""

    def __init__(self, real: sqlite3.Connection, crash_at: int | None = None, phase: str = "before"):
        self.real, self.crash_at, self.phase = real, crash_at, phase
        self.count = 0
        self.kinds: list[str] = []
        self.on_commit = None  # called after each COMMIT that ran (baseline recording)

    def _write(self, sql: str) -> bool:
        return sql.lstrip().upper().startswith(WRITE_PREFIXES)

    def _run(self, name: str, sql: str, *args):
        if not self._write(sql):
            return getattr(self.real, name)(sql, *args)
        self.count += 1
        self.kinds.append(sql.split()[0].upper())
        if self.count == self.crash_at and self.phase == "before":
            os._exit(CRASH_EXIT)
        out = getattr(self.real, name)(sql, *args)
        if self.count == self.crash_at and self.phase == "after":
            os._exit(CRASH_EXIT)
        if self.kinds[-1] == "COMMIT" and self.on_commit:
            self.on_commit()
        return out

    def execute(self, sql, *args):
        return self._run("execute", sql, *args)

    def executemany(self, sql, *args):
        return self._run("executemany", sql, *args)

    def close(self):
        self.real.close()

    def __getattr__(self, name):
        return getattr(self.real, name)


# ------------------------------------------------------------------ worlds

class World:
    """A durable witness, what to run against it, and what a checker needs afterwards."""

    def __init__(self, directory: str):
        self.dir = directory
        self.db_path = os.path.join(directory, "w.db")
        self.meta: dict = {}
        self.ops: list = []          # [(name, fn(world) -> json-able answer)]
        self.store: WitnessStore | None = None
        self.witness: Witness | None = None
        self.net = Network()
        self.owner = KeyPair.generate()
        self.exp = int(self.net.clock()) + 10**9

    # -- requests (the synthetic transitions of tests/test_compaction.py: a header names its inputs)
    def parcel(self, salt: str, home: str):
        p = model.parcel(home, "x", 1, locks.sig(self.owner.pk), salt)
        return p, model.sigil_of(p)

    @staticmethod
    def header(inputs, tag: str) -> dict:
        return {"inputs": [list(i) for i in inputs], "body": tag * 64}

    def request(self, h: dict, sigil: str, p: dict) -> dict:
        u = locks.empty_unlock(self.exp)
        u["sigs"][self.owner.pk] = locks.sign_unlock(self.owner, sigil, model.transition_id(h), self.exp)
        return {"sigil": sigil, "header": h, "home": p["home"], "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def open_store(self) -> WitnessStore:
        """Open the store and put the counting connection on it before anything is written."""
        self.store = WitnessStore(self.db_path)
        if os.environ.get("SIGIL_CRASH_JOURNAL") == "delete":  # the fallback mode, swept like the default
            self.store.db.execute("PRAGMA journal_mode=DELETE")
            self.store.db.execute("PRAGMA synchronous=EXTRA")
        self.faulty = FaultyConnection(self.store.db)
        if COMMIT_STATES is not None:
            self.faulty.on_commit = lambda: COMMIT_STATES.append(state_of(self.store))
        self.store.db = self.faulty
        return self.store

    def durable(self, kp: KeyPair, cid: str | None, version: int = 0, stamp_mint: StampMint | None = None) -> Witness:
        self.open_store()
        w = Witness(kp, self.net.registry, self.net.clock, store=self.store, stamp_mint=stamp_mint)
        if cid is not None:
            w.join(cid, version)
        self.witness = w
        return w

    def finish_meta(self, *cids) -> None:
        self.meta["chains"] = {c: self.net.registry.chain(c) for c in cids}
        self.meta["clock"] = int(self.net.clock())


def _spend_world(d: str) -> World:
    """Three sigils, each with two conflicting requests."""
    w = World(d)
    X = w.net.create_constellation("orion", 4)
    old = w.net.members[X][0]
    w.net.members[X][0] = w.durable(old.kp, X)
    reqs = {}
    for i in range(3):
        p, s = w.parcel(f"s{i}", X)
        reqs[i] = [w.request(w.header([(s, 0)], t), s, p) for t in "ab"]
    w.meta.update(cid=X, seed_of=old.kp.pk, reqs=reqs)
    order = [(0, 0), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0)]
    w.ops = [(f"spend s{i}{'ab'[j]}", (lambda w, i=i, j=j: _answer(lambda: w.witness.spend(reqs[i][j])))) for i, j in order]
    w.meta["order"] = order
    w.finish_meta(X)
    return w


def _release_world(d: str) -> World:
    """s is bound to T = {s, y}; y (at another home) is then bound to Tk, so T is dead: release s."""
    w = World(d)
    X = w.net.create_constellation("orion", 4)
    Y = w.net.create_constellation("lyra", 4)
    old = w.net.members[X][0]
    w.net.members[X][0] = w.durable(old.kp, X)
    ps, s = w.parcel("s", X)
    py, y = w.parcel("y", Y)
    T, Tk = w.header([(s, 0), (y, 0)], "t"), w.header([(y, 0)], "k")
    req_T = w.request(T, s, ps)
    setup_vote = w.witness.spend(req_T)  # answered before the operations: must survive everything
    seal_yK = model.seal_from_votes([m.spend(w.request(Tk, y, py)) for m in w.net.members[Y]])
    proof = {"kind": "seal", "sigil": y, "gen": 0, "parcel": {"home": py["home"], "lock": py["lock"], "salt": py["salt"]},
             "seal": seal_yK}
    r2 = [w.request(w.header([(s, 1)], t), s, ps) for t in "23"]
    w.meta.update(cid=X, sigil=s, req_T=req_T, setup_vote=setup_vote, reqs=r2)
    w.ops = [
        ("release", lambda w: _answer(lambda: {"gen": w.witness.release(s, proof)})),
        ("spend T2 at gen 1", lambda w: _answer(lambda: w.witness.spend(r2[0]))),
        ("spend T3 at gen 1", lambda w: _answer(lambda: w.witness.spend(r2[1]))),
    ]
    w.finish_meta(X, Y)
    return w


def _settle_world(d: str) -> World:
    """T = {s1, s2}, both homed here and sealed: SETTLE rewrites both records in one batch."""
    w = World(d)
    X = w.net.create_constellation("orion", 4)
    old = w.net.members[X][0]
    w.net.members[X][0] = w.durable(old.kp, X)
    (p1, s1), (p2, s2) = w.parcel("s1", X), w.parcel("s2", X)
    T = w.header([(s1, 0), (s2, 0)], "t")
    reqs = [w.request(T, s1, p1), w.request(T, s2, p2)]
    seals = [model.seal_from_votes([m.spend(r) for m in w.net.members[X]]) for r in reqs]
    tgt = lambda p: {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}  # noqa: E731
    cert = {"header": T, "inputs": [{"parcel": tgt(p1), "seal": seals[0]}, {"parcel": tgt(p2), "seal": seals[1]}]}
    other = [w.request(w.header([(s1, 0)], "z"), s1, p1)]
    w.meta.update(cid=X, sigils=[s1, s2], reqs=reqs, other=other[0], seed_of=old.kp.pk)
    w.ops = [
        ("settle", lambda w: _answer(lambda: w.witness.settle(cert))),
        ("settle again", lambda w: _answer(lambda: w.witness.settle(cert))),
        ("spend T again", lambda w: _answer(lambda: w.witness.spend(reqs[0]))),
    ]
    w.finish_meta(X)
    return w


def _freeze_world(d: str) -> World:
    """A vote exists, then the witness freezes for charter v1."""
    w = World(d)
    X = w.net.create_constellation("orion", 4)
    old = w.net.members[X][0]
    w.net.members[X][0] = w.durable(old.kp, X)
    p, s = w.parcel("s", X)
    req = w.request(w.header([(s, 0)], "a"), s, p)
    setup_vote = w.witness.spend(req)
    cur = w.net.registry.charter(X, 0)
    nxt = charter_body(cur["name"], 1, cur["witnesses"], charter_hash(cur))
    nxt2 = charter_body(cur["name"], 1, list(reversed(cur["witnesses"])), charter_hash(cur))
    w.meta.update(cid=X, req=req, setup_vote=setup_vote, sigil=s, nxt_hash=charter_hash(nxt))
    w.ops = [
        ("freeze", lambda w: _answer(lambda: {"sig": w.witness.freeze(nxt)[0]})),
        ("freeze again", lambda w: _answer(lambda: {"sig": w.witness.freeze(nxt)[0]})),
        ("freeze for another successor", lambda w: _answer(lambda: {"sig": w.witness.freeze(nxt2)[0]})),
        ("spend after freeze", lambda w: _answer(lambda: w.witness.spend(req))),
    ]
    w.finish_meta(X)
    return w


def _adopt_world(d: str) -> World:
    """Four old members voted on three sigils and froze; a new member (fresh store) adopts it all."""
    w = World(d)
    X = w.net.create_constellation("orion", 4)
    olds = w.net.members[X]
    ps = [w.parcel(f"s{i}", X) for i in range(3)]
    Ta, Tb = w.header([(ps[0][1], 0), (ps[1][1], 0)], "a"), w.header([(ps[2][1], 0)], "b")
    reqs = [w.request(Ta, ps[0][1], ps[0][0]), w.request(Ta, ps[1][1], ps[1][0]), w.request(Tb, ps[2][1], ps[2][0])]
    for m in olds:
        for r in reqs:
            m.spend(r)
    new = [KeyPair.generate() for _ in range(4)]
    cur = w.net.registry.charter(X, 0)
    nxt = charter_body(cur["name"], 1, [k.pk for k in new], charter_hash(cur))
    sigs, snaps = {}, []
    for m in olds:
        sig, snap = m.freeze(nxt)
        sigs[m.pk] = sig
        snaps.append(snap)
    w.net.registry.add_chain(X, w.net.registry.chain(X) + [{"body": nxt, "sigs": sigs}])
    rival = [w.request(w.header([(ps[i][1], 0)], "c"), ps[i][1], ps[i][0]) for i in range(3)]
    w.durable(new[0], None)  # fresh store, not yet a member
    w.meta.update(cid=X, seed_of=new[0].pk, reqs=reqs, rival=rival, sigils=[p[1] for p in ps])
    w.snapshots = snaps
    w.ops = [
        ("adopt", lambda w: _answer(lambda: (w.witness.adopt(X, 1, snaps), {"member": [X, 1]})[1])),
        ("rival spend", lambda w: _answer(lambda: w.witness.spend(rival[2]))),
    ]
    w.finish_meta(X)
    return w


def _paged_adopt_world(d: str) -> World:
    """``_adopt_world``, the hand-over arriving in pages: staged in memory, committed as one ADOPT."""
    w = _adopt_world(d)
    X, snaps = w.meta["cid"], w.snapshots
    merged = paging.Merged()
    for snap in snaps:
        merged.add(snap)
    staged = paging.Pages(merged.pages(500))
    assert len(staged.data) > 3
    rival = w.meta["rival"]
    w.ops = [
        ("adopt in pages", lambda w: _answer(lambda: (w.witness.adopt(X, 1, staged), {"member": [X, 1]})[1])),
        ("rival spend", lambda w: _answer(lambda: w.witness.spend(rival[2]))),
    ]
    return w


def _stamp_world(d: str) -> World:
    """A witness that requires stamps. Five requests, each with its own stamp:

    * ``ok1``: a valid spend (the vote and the stamp's burn are one commit);
    * ``reuse``: the stamp of ``ok1`` again, on another sigil (refused, nothing written);
    * ``conflict``: a rival transition for ``ok1``'s sigil (refused, the stamp is burned alone);
    * ``bad``: an unsatisfied lock (refused, the stamp is burned alone);
    * ``ok2``: a valid spend for a second sigil.
    """
    w = World(d)
    mint = test_mint()
    X = w.net.create_constellation("orion", 4)
    old = w.net.members[X][0]
    w.net.members[X][0] = w.durable(old.kp, X, stamp_mint=mint)
    (p1, s1), (p2, s2), (p3, s3) = w.parcel("s1", X), w.parcel("s2", X), w.parcel("s3", X)
    stamps = {n: make_stamp(mint, f"{i:032x}") for i, n in enumerate(("ok1", "reuse", "conflict", "bad", "ok2"), 1)}
    ok1 = {**w.request(w.header([(s1, 0)], "a"), s1, p1), "stamp": stamps["ok1"]}
    reuse = {**w.request(w.header([(s2, 0)], "a"), s2, p2), "stamp": stamps["ok1"]}
    conflict = {**w.request(w.header([(s1, 0)], "b"), s1, p1), "stamp": stamps["conflict"]}
    bad = {**w.request(w.header([(s3, 0)], "a"), s3, p3), "stamp": stamps["bad"]}
    bad["unlock"] = {**bad["unlock"], "sigs": {}}  # the lock is not satisfied
    ok2 = {**w.request(w.header([(s2, 0)], "a"), s2, p2), "stamp": stamps["ok2"]}
    reqs = {"ok1": ok1, "reuse": reuse, "conflict": conflict, "bad": bad, "ok2": ok2}
    w.meta.update(cid=X, seed_of=old.kp.pk, reqs=reqs, stamps=stamps, sigils={"ok1": s1, "ok2": s2},
                  order=["ok1", "reuse", "conflict", "bad", "ok2"], mint=True)
    w.ops = [(f"spend {n}", (lambda w, n=n: _answer(lambda: w.witness.spend(reqs[n])))) for n in w.meta["order"]]
    w.finish_meta(X)
    return w


def _answer(fn):
    """What a client would see: the result, or the refusal (with the vote it carries)."""
    try:
        return {"ok": fn()}
    except Rejected as e:
        return {"error": type(e).__name__, "msg": str(e), "vote": getattr(e, "vote", None)}


SCENARIOS = {"spend": _spend_world, "release": _release_world, "settle": _settle_world,
             "freeze": _freeze_world, "adopt": _adopt_world, "paged_adopt": _paged_adopt_world,
             "stamp": _stamp_world}


def seed_key(scenario: str, directory: str) -> KeyPair:
    """The key of the witness under test (the parent reopens its store with it)."""
    with open(os.path.join(directory, "meta.json")) as f:
        return KeyPair.from_seed(bytes.fromhex(json.load(f)["seed"]))


# ------------------------------------------------------------------ mutants
#
# Deliberately broken durability, applied in memory in the child (``SIGIL_CRASH_MUTANT=name``; the
# product source is never edited, as in tests/integration/chaos/mutant.py). Each must match exactly
# once, so a refactor cannot silently disarm it; test_crash_sweep.py asserts the sweep catches each.

def mutate_source(cls, method: str, old: str, new: str) -> None:
    src = textwrap.dedent(inspect.getsource(getattr(cls, method)))
    if src.count(old) != 1:
        raise SystemExit(f"mutant: {old!r} occurs {src.count(old)} times in {cls.__name__}.{method}")
    mod = sys.modules[cls.__module__]
    ns: dict = {}
    exec(compile(src.replace(old, new), mod.__file__, "exec"), vars(mod), ns)
    setattr(cls, method, ns[method])


def _nopersist_records():  # votes and bindings live in memory only
    real = Witness._persist
    Witness._persist = lambda self, *entries: real(self, *(e for e in entries if e[0] != "record"))


def _answer_before_commit():  # each change is written with the NEXT one, after its answer has gone out
    def _persist(self, *entries):
        if self.store is not None:
            late, self._late = getattr(self, "_late", []), list(entries)
            if late:
                self.store.append(late)
    Witness._persist = _persist


MUTANTS = {
    # name: (scenario that must catch it, mutation)
    "nopersist_records": ("spend", _nopersist_records),
    "answer_before_commit": ("spend", _answer_before_commit),
    "skip_release_write": ("release", lambda: mutate_source(
        Witness, "release", "    self._persist(self._rec(sigil, rec))\n    self.records[sigil] = rec\n    return rec.gen",
        "    self.records[sigil] = rec\n    return rec.gen")),
    "skip_freeze_write": ("freeze", lambda: mutate_source(Witness, "freeze", 'self._persist(("frozen", "", h))', "pass")),
    "skip_settle_write": ("settle", lambda: mutate_source(
        Witness, "settle", "self._persist(*self._format_entry(), *(self._rec(s, r) for s, r in changed.items()))", "pass")),
    "adopt_member_before_records": ("adopt", lambda: mutate_source(
        Witness, "adopt",
        'self._persist(*charters, ("member", "", [cid, version]), *(self._format_entry() if ck else []),\n'
        "                  *(self._rec(s, r) for s, r in records.items()))",
        'self._persist(("member", "", [cid, version]))\n'
        "    self._persist(*charters, *(self._format_entry() if ck else []), *(self._rec(s, r) for s, r in records.items()))")),
    # A paged hand-over committed a group of sigils at a time: a crash would leave part of it.
    "paged_adopt_writes_per_group": ("paged_adopt", lambda: mutate_source(
        Witness, "adopt", "records[sigil] = record\n",
        "records[sigil] = record\n                    self._persist(self._rec(sigil, record))\n")),
    # The old order: the stamp's burn written at once, in a transaction of its own, before the vote's.
    "stamp_burn_before_vote": ("stamp", lambda: mutate_source(
        Witness, "spend", 'burn.append(("stamp", req["stamp"]["serial"], True))',
        'self._persist(("stamp", req["stamp"]["serial"], True))')),
    # A burn that is never written: a restart forgets which stamps were spent.
    "stamp_burn_not_written": ("stamp", lambda: mutate_source(
        Witness, "spend", 'burn.append(("stamp", req["stamp"]["serial"], True))', "pass")),
    "nonatomic_batch": ("settle", lambda: mutate_source(
        WitnessStore, "append", 'self.db.executemany("DELETE FROM log WHERE kind = ? AND key = ?", [r[:2] for r in rows])',
        'self.db.executemany("DELETE FROM log WHERE kind = ? AND key = ?", [r[:2] for r in rows])\n'
        '        self.db.execute("COMMIT")\n        self.db.execute("BEGIN IMMEDIATE")')),
}


# ------------------------------------------------------------------ child

def child(scenario: str, directory: str, crash_at: int | None, phase: str) -> None:
    global COMMIT_STATES
    seeded_keys()
    if os.environ.get("SIGIL_CRASH_MUTANT"):
        MUTANTS[os.environ["SIGIL_CRASH_MUTANT"]][1]()
    if crash_at is None:
        COMMIT_STATES = []
    # The witness key must be recoverable by the parent: seeds are counted, so recreate it by index.
    world = SCENARIOS[scenario](directory)
    pk = world.witness.pk
    seed = next(s for s in (b"crash-sweep-%d" % n for n in range(200)) if KeyPair.from_seed(s).pk == pk)
    with open(os.path.join(directory, "meta.json"), "w") as f:
        json.dump({**world.meta, "seed": seed.hex(), "scenario": scenario}, f, sort_keys=True)
    fc = world.faulty
    baseline = crash_at is None
    fc.count, fc.kinds = 0, []
    fc.crash_at, fc.phase = crash_at, phase
    states, bounds = [state_of(world.store)], []
    answers = os.open(os.path.join(directory, "answers.jsonl"), os.O_WRONLY | os.O_CREAT | os.O_APPEND)
    for j, (_name, fn) in enumerate(world.ops):
        start = fc.count
        ans = fn(world)
        os.write(answers, (json.dumps({"op": j, "answer": ans}, sort_keys=True) + "\n").encode())
        bounds.append([start, fc.count])
        if baseline:
            states.append(state_of(world.store))
    if baseline:
        with open(os.path.join(directory, "trace.json"), "w") as f:
            json.dump({"states": states, "bounds": bounds, "kinds": fc.kinds, "commit_states": COMMIT_STATES,
                       "ops": [n for n, _ in world.ops]}, f)
    os._exit(0)  # no close(): the WAL stays as a crashed process would leave it


if __name__ == "__main__":
    cmd, scenario, directory, *rest = sys.argv[1:]
    assert cmd == "child"
    child(scenario, directory, int(rest[0]) if rest else None, rest[1] if rest else "before")
