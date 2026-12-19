"""An in-process network of constellations, for simulation and tests.

Witnesses are independent objects; the "network" is just the address book
plus fault injection (crashed witnesses). Nothing here is trusted by the
protocol: wallets verify every vote and seal they receive.

A constellation may have a successor committee (SPEC §5.5): ``committees[cid]``
holds its standby members, and ``succeed`` drives a dead-man takeover.
"""

from .charter import (Registry, charter_body, charter_hash, checkpoint_hash, constellation_id, quorum,
                      successor_clause, valid_checkpoint_set)
from .crypto import KeyPair
from .stamps import StampMint
from .succession import Standby
from .witness import Rejected, Witness


def plan_checkpoint(cur: dict, answers: list, compact: bool = True) -> list:
    """The checkpoint set to offer for the version after ``cur`` (SPEC §5.7).

    ``answers`` are members' SETTLED answers. The current version's own set (checked
    against ``cur``'s hash) is always kept: members refuse a charter that drops one
    of its sigils. Callers enable ``compact`` only after every current charter member
    answers SETTLED. Then the set is extended by entries all answering members hold
    settled, so each honest member can freeze for it. A missing reply may hide an honest
    member that never settled an entry; adding it could strand a frozen minority. A
    member answering with little, including a Byzantine one, limits compaction, never
    rotation. A malformed answer counts as holding nothing settled.
    """
    prev: list = []
    ck = cur.get("checkpoint")
    if ck is not None:
        for a in answers:
            c = a.get("checkpointed") if isinstance(a, dict) else None
            if valid_checkpoint_set(c) and checkpoint_hash(c) == ck:
                prev = c
                break
        else:
            raise RuntimeError("no member answered with the current checkpoint set")
    if not compact or not answers:
        return [list(e) for e in prev]
    sets = []
    for a in answers:
        try:
            got = {(e[0], e[1], e[2]) for e in a["settled"]
                   if isinstance(e, list) and len(e) == 3 and isinstance(e[0], str) and isinstance(e[2], str)
                   and isinstance(e[1], int) and not isinstance(e[1], bool) and e[1] >= 0}
        except (KeyError, TypeError, IndexError):
            got = set()
        sets.append(got)
    common = set.intersection(*sets)
    merged = {e[0]: tuple(e) for e in prev}
    for e in sorted(common or ()):
        merged.setdefault(e[0], e)
    return [list(merged[k]) for k in sorted(merged)]


def settled_answers(members) -> list:
    """SETTLED from each of ``members`` that answers."""
    out = []
    for m in members:
        try:
            out.append(m.settled_records())
        except (Rejected, AttributeError):
            continue
    return out


class SimClock:
    def __init__(self, t: int = 1_700_000_000):
        self.t = t

    def __call__(self) -> int:
        return self.t

    def advance(self, dt: int) -> None:
        self.t += dt


class Network:
    def __init__(self, clock=None):
        self.clock = clock or SimClock()
        self.registry = Registry()          # public charter directory (gossiped in reality)
        self.members: dict[str, list[Witness]] = {}
        self.committees: dict[str, list[Standby]] = {}
        self.retired: dict[str, list[Witness]] = {}  # members of earlier versions (they may still be alive)
        self.retired_committees: dict[str, list[Standby]] = {}  # standby members of earlier versions
        self.down: set[str] = set()

    def create_constellation(self, name: str, n: int = 4, *, witness_cls=Witness,
                             byzantine: dict | None = None, stamps: bool = False,
                             stamp_bits: int = 1024, successor: dict | None = None,
                             evidence: bool | None = None) -> str:
        """Create a constellation of ``n`` witnesses.

        ``byzantine`` maps witness index -> Witness subclass to use instead.
        ``successor`` = ``{"n": k, "dead_man": seconds}`` (or ``"keys": [KeyPair]``
        instead of ``n``) gives version 0 a successor committee of standby members.
        ``evidence=True`` declares that every member serves STATUS evidence (SPEC §3.7).
        """
        keys = [KeyPair.generate() for _ in range(n)]
        ckeys, succ = self._committee_keys(successor)
        body = charter_body(name, 0, [k.pk for k in keys], None, succ, None, evidence)
        cid = constellation_id(body)
        self.registry.add_chain(cid, [{"body": body, "sigs": {}}])
        ws = []
        for i, kp in enumerate(keys):
            cls = (byzantine or {}).get(i, witness_cls)
            w = cls(kp, self.registry, self.clock, stamp_mint=StampMint(stamp_bits) if stamps else None)
            w.join(cid, 0)
            ws.append(w)
        self.members[cid] = ws
        self.committees[cid] = self._stand_by(cid, 0, ckeys, [])
        return cid

    @staticmethod
    def _committee_keys(successor: dict | None) -> tuple[list, dict | None]:
        if successor is None:
            return [], None
        ckeys = successor.get("keys") or [KeyPair.generate() for _ in range(successor["n"])]
        return ckeys, successor_clause([k.pk for k in ckeys], successor["dead_man"])

    def _stand_by(self, cid: str, version: int, ckeys: list, snapshots: list,
                  standby_cls=Standby, checkpoint: list | None = None) -> list:
        out = []
        for kp in ckeys:
            m = standby_cls(kp, self.registry, self.clock)
            if checkpoint:
                m.enter(cid, version, snapshots, checkpoint)
            else:
                m.enter(cid, version, snapshots)
            out.append(m)
        return out

    def witnesses(self, cid: str) -> list[Witness]:
        return [w for w in self.members.get(cid, []) if w.pk not in self.down]

    def all_witnesses(self, cid: str) -> list[Witness]:
        return list(self.members.get(cid, []))

    def committee(self, cid: str) -> list[Standby]:
        """The reachable standby members of ``cid``'s current version (SPEC §5.5)."""
        return [m for m in self.committees.get(cid, []) if m.pk not in self.down]

    def probe(self, cid: str) -> None:
        """Every reachable standby member challenges every reachable member (heartbeats)."""
        for m in self.committee(cid):
            m.probe(self.witnesses(cid))

    def rotate(self, cid: str, new_keys: list[KeyPair], witness_cls=Witness, *,
               successor: dict | None = None, compact: bool = True, evidence: bool | None = None) -> int:
        """Replace a constellation's membership; returns the new version.

        Old members freeze and sign the new charter; new members adopt the
        union of the evidence handed over by the quorum that signed. If the
        current version has a successor committee, the committee must sign too
        (SPEC §5.5): its members get the members' signatures as the request,
        fence, and hand over their mirror logs as well. ``successor`` gives the
        new version a committee (``{"n" | "keys", "dead_man"}``). With ``compact``
        and SETTLED replies from every current charter member, the new charter
        checkpoints sigils all members hold settled (SPEC §5.7). Otherwise it
        carries only the current checkpoint.
        """
        chain = self.registry.chain(cid)
        cur = chain[-1]["body"]
        ckeys, succ = self._committee_keys(successor)
        members = self.witnesses(cid)
        answers = settled_answers(members)
        # Missing SETTLED replies cannot justify adding a new checkpoint entry:
        # a recovered honest member may never have settled that binding and
        # would then refuse FREEZE, even though it could sign without compaction.
        all_answered = len(members) == len(cur["witnesses"]) and len(answers) == len(members)
        ck = plan_checkpoint(cur, answers, compact and all_answered)
        nxt = charter_body(cur["name"], cur["version"] + 1, [k.pk for k in new_keys], charter_hash(cur), succ,
                           checkpoint_hash(ck) if ck else None,
                           (True if (cur.get("evidence") is True if evidence is None else evidence) else None))
        sigs, snapshots = {}, []
        for w in self.witnesses(cid):
            try:
                sig, snap = w.freeze(nxt, ck) if ck else w.freeze(nxt)
            except Rejected:
                continue
            sigs[w.pk] = sig
            snapshots.append(snap)
        if len(sigs) < quorum(len(cur["witnesses"])):
            raise RuntimeError("not enough live witnesses to rotate")
        frozen = set(sigs)
        if cur.get("successor") is not None:
            csigs = self._committee_signatures(cid, nxt, dict(sigs), snapshots, ck)
            if len(csigs) < quorum(len(cur["successor"]["committee"])):
                raise RuntimeError("not enough live standby members to sign the rotation")
            sigs.update(csigs)
        return self._install(cid, chain, nxt, sigs, snapshots, new_keys, ckeys, witness_cls, frozen, ck)

    def succeed(self, cid: str, new_keys: list[KeyPair], witness_cls=Witness, *,
                successor: dict | None = None, evidence: bool | None = None) -> int:
        """Dead-man takeover (SPEC §5.5): the committee signs the next version alone.

        Each reachable standby member signs only if the dead-man condition holds for
        it; with a quorum of signatures the new members adopt from the standby
        members' mirror logs. Raises ``RuntimeError`` without a quorum.
        """
        chain = self.registry.chain(cid)
        cur = chain[-1]["body"]
        if cur.get("successor") is None:
            raise ValueError("this version names no successor committee")
        ckeys, succ = self._committee_keys(successor)
        # Alone, the committee carries exactly the version's checkpoint (SPEC §5.7).
        ck = plan_checkpoint(cur, settled_answers(self.committee(cid)), compact=False)
        nxt = charter_body(cur["name"], cur["version"] + 1, [k.pk for k in new_keys], charter_hash(cur), succ,
                           checkpoint_hash(ck) if ck else None,
                           (True if (cur.get("evidence") is True if evidence is None else evidence) else None))
        # Two phases (as RemoteNetwork.succeed): ask first, so a minority never fences alone.
        if sum(1 for m in self.committee(cid) if m.dead()) < quorum(len(cur["successor"]["committee"])):
            raise RuntimeError("not enough standby members agree the version is dead")
        snapshots: list = []
        sigs = self._committee_signatures(cid, nxt, {}, snapshots, ck)
        if len(sigs) < quorum(len(cur["successor"]["committee"])):
            if sigs:  # as RemoteNetwork.succeed: those members signed and fenced
                raise RuntimeError(f"only {len(sigs)} standby members signed this successor and are now fenced; "
                                   "complete this same successor, never abandon it (SPEC §5.5)")
            raise RuntimeError("not enough standby members agree the version is dead")
        return self._install(cid, chain, nxt, sigs, snapshots, new_keys, ckeys, witness_cls, (), ck)

    def _committee_signatures(self, cid: str, nxt: dict, member_sigs: dict, snapshots: list,
                              checkpoint: list | None = None) -> dict:
        out = {}
        for m in self.committee(cid):
            try:
                sig, snap = m.succeed(nxt, member_sigs, checkpoint) if checkpoint else m.succeed(nxt, member_sigs)
            except Rejected:
                continue
            out[m.pk] = sig
            snapshots.append(snap)
        return out

    def _install(self, cid, chain, nxt, sigs, snapshots, new_keys, ckeys, witness_cls, frozen=(), ck=None) -> int:
        self.registry.add_chain(cid, chain + [{"body": nxt, "sigs": sigs}])
        # The latest process of each key (current members win over retired ones).
        old = {w.pk: w for w in self.retired.get(cid, []) + self.all_witnesses(cid)}
        ws = []
        for kp in new_keys:
            w = witness_cls(kp, self.registry, self.clock)
            own = []  # a re-used key brings its own votes, even if it did not freeze (SPEC §5.4)
            if kp.pk in old and kp.pk not in frozen:
                own = [{s: [{"kind": "vote", "vote": v} for v in r.votes] for s, r in old[kp.pk].records.items()}]
            if ck:
                w.adopt(cid, nxt["version"], snapshots + own, ck)
            else:
                w.adopt(cid, nxt["version"], snapshots + own)
            ws.append(w)
        self.retired.setdefault(cid, []).extend(self.members.get(cid, []))
        self.retired_committees.setdefault(cid, []).extend(self.committees.get(cid, []))
        self.members[cid] = ws
        self.committees[cid] = self._stand_by(cid, nxt["version"], ckeys, snapshots, checkpoint=ck)
        return nxt["version"]

    def find_votes(self, sigil: str) -> list:
        """Every vote any reachable witness has cast on ``sigil``."""
        out = []
        for cid in self.members:
            for w in self.witnesses(cid):
                out.extend(w.status(sigil)["votes"])
        return out
