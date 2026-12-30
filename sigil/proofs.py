"""Verification of votes, seals, equivocation proofs and death proofs.

These are the only cryptographic facts the protocol relies on:

* a *seal* proves a quorum of a constellation bound a sigil (at a
  generation) to exactly one transition;
* an *equivocation proof* proves a witness signed two different
  transitions for the same sigil and generation;
* a *death proof* proves a transition can never be sealed, because one of
  its inputs is provably bound elsewhere at the generation it requires.
"""

from .charter import Registry, quorum
from .crypto import verify
from .encoding import is_hash, is_int
from .model import ack_payload, heartbeat_payload, release_payload, sigil_of, transition_id, vote_payload, votes_of_seal


# A release certificate (SPEC §5.8): the log entry that keeps a released pledge from coming back.
RELEASE_WITNESS, RELEASE_STANDBY = "unheld", "unmirrored"   # signing domains of a member's and a standby's statement
STORED_WITNESS, STORED_STANDBY = "stored", "stored_mirror"  # ... and of their storage receipts (a final certificate)


def release_cert_key(sigil: str, entry, cid: str, registry: Registry) -> tuple | None:
    """``(gen, tid, expires)`` if ``entry`` is a valid release certificate of ``sigil`` in ``cid``, else None.

    Two forms (SPEC §5.8): a **bare** certificate carries the UNHELD statements; a **final** one says
    ``"stored": true`` and carries, over the same payload, every signer's receipt of having stored the bare one.

    Valid: every member of the charter version it names signed it, and so did **every** member of that version's
    successor committee if it has one; every signature verifies and no other key is listed. All, not a quorum:
    a standby member left out may be the only one that holds the binding (it was mirrored while live).
    """
    try:
        version, gen, tid, expires = entry["version"], entry["gen"], entry["tid"], entry["expires"]
        if entry.get("kind") != "expired" or not is_hash(tid) or not is_hash(sigil) or not all(
                type(x) is int and 0 <= x < 1 << 62 for x in (version, gen, expires)):
            return None
        sigs, standby = entry["sigs"], entry["standby"]
        if "stored" in entry and entry["stored"] is not True:
            return None
        by_member, by_standby = ((STORED_WITNESS, STORED_STANDBY) if "stored" in entry
                                 else (RELEASE_WITNESS, RELEASE_STANDBY))
        charter = registry.charter(cid, version)
        if charter is None or not isinstance(sigs, dict) or not isinstance(standby, dict):
            return None
        members = set(charter["witnesses"])
        succ = charter.get("successor")
        committee = set(succ["committee"]) if succ is not None else set()
        if set(sigs) != members or set(standby) != committee:
            return None
        body = release_payload(cid, version, sigil, gen, tid, expires)
        if not all(verify(pk, by_member, body, sig) for pk, sig in sigs.items()):
            return None
        if not all(verify(pk, by_standby, body, sig) for pk, sig in standby.items()):
            return None
        return gen, tid, expires
    except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
        return None


def _vote_typed(v: dict) -> bool:
    """Are a vote's numbers JSON integers and its names strings (WIRE.md "Canonical forms")? A
    signature over ``1.0`` or ``true`` verifies, but it is not the generation 1."""
    return (all(is_int(v[k]) for k in ("version", "gen", "time"))
            and all(isinstance(v[k], str) for k in ("constellation", "witness", "sigil", "tid")))


def _seal_votes(seal: dict) -> list:
    """``votes_of_seal`` of a well-formed seal: a list of entries of exactly ``{witness, time, sig}``."""
    entries = seal["votes"]
    if not isinstance(entries, list) or not all(
            isinstance(e, dict) and set(e) == {"witness", "time", "sig"} for e in entries):
        raise TypeError("malformed seal")
    return votes_of_seal(seal)


def verify_vote(v: dict) -> bool:
    try:
        if not _vote_typed(v):
            return False
        return verify(v["witness"], "vote", vote_payload(v), v["sig"])
    except (KeyError, TypeError, RecursionError):
        return False


def _counted_witnesses(votes: list, registry: Registry, convicted=frozenset()) -> tuple[set, dict | None]:
    """Distinct, non-convicted charter members with valid signatures."""
    if not votes:
        return set(), None
    cid, version = votes[0]["constellation"], votes[0]["version"]
    charter = registry.charter(cid, version)
    if charter is None:
        return set(), None
    members = set(charter["witnesses"])
    counted = set()
    for v in votes:
        pk = v["witness"]
        if v["constellation"] != cid or not is_int(v["version"]) or v["version"] != version or not isinstance(pk, str):
            return set(), None
        if pk in members and pk not in convicted and pk not in counted and verify_vote(v):
            counted.add(pk)
    return counted, charter


def verify_seal(seal: dict, registry: Registry, convicted=frozenset()) -> bool:
    try:
        counted, charter = _counted_witnesses(_seal_votes(seal), registry, convicted)
    except (KeyError, TypeError, RecursionError):
        return False
    return charter is not None and len(counted) >= quorum(len(charter["witnesses"]))


def quorum_signed(seal: dict, need: int) -> bool:
    """Do ``need`` of this seal's votes verify? Stops as soon as they no longer can, so a seal of forged
    signatures costs ``len(votes) - need + 1`` verifications and no more. A pre-check for a witness that must
    ration work (SPEC §5.1 step 4b): the caller has already required distinct charter members, and still
    judges the seal with ``verify_seal``."""
    try:
        votes = _seal_votes(seal)
        spare = len(votes) - need
        for v in votes:
            if spare < 0:
                break
            spare -= not verify_vote(v)
        return spare >= 0
    except (KeyError, TypeError, RecursionError):
        return False


def verify_equivocation(proof: dict, registry: Registry | None = None) -> bool:
    """Two valid votes by one witness, same sigil and generation, different transitions.

    Without ``registry`` only the signatures and the conflict are checked: that is all a lock
    can check (docs/WIRE.md), and a key holder can sign two votes for an invented
    constellation. With ``registry`` the proof must also be about a real constellation: each
    vote's ``(constellation, version)`` names a charter the registry knows that lists the
    accused witness. Whoever acts on a proof (convicts, pays, signs a claim) passes one.
    """
    try:
        a, b = proof["a"], proof["b"]
        same = all(a[k] == b[k] for k in ("witness", "constellation", "sigil", "gen"))
        if not (same and a["tid"] != b["tid"] and verify_vote(a) and verify_vote(b)):
            return False
        if registry is None:
            return True
        for v in (a, b):
            charter = registry.charter(v["constellation"], v["version"])
            if charter is None or v["witness"] not in charter["witnesses"]:
                return False
        return True
    except (KeyError, TypeError, RecursionError):
        return False


def verify_ack(a: dict) -> bool:
    """A mirror ack's signature by its own ``member`` key (SPEC §5.5)."""
    try:
        return verify(a["member"], "mirror", ack_payload(a), a["sig"])
    except (KeyError, TypeError, RecursionError):
        return False


def acked_by(acks, committee, cid: str, version: int, sigil: str, gen: int, tid: str) -> set:
    """Distinct ``committee`` members with a valid mirror ack for exactly ``(cid, version, sigil, gen, tid)``.

    Anything else in ``acks`` (malformed entries, other bindings, other versions,
    keys outside the committee) is ignored. Only a member's first ack for this
    binding is verified: one signature check per member at most, so a request
    stuffed with forged acks costs no more than an honest one.
    """
    if not isinstance(acks, list):
        return set()
    members, tried, out = set(committee), set(), set()
    want = {"constellation": cid, "version": version, "sigil": sigil, "gen": gen, "tid": tid}
    for a in acks[: 4 * len(members) + 4]:  # more acks than members can only be junk
        try:
            if (isinstance(a, dict) and a["member"] in members and a["member"] not in tried
                    and all(a[k] == v and type(a[k]) is type(v) for k, v in want.items())):
                tried.add(a["member"])
                if verify_ack(a):
                    out.add(a["member"])
        except (KeyError, TypeError):
            continue
    return out


def verify_heartbeat(h: dict) -> bool:
    try:
        return verify(h["witness"], "heartbeat", heartbeat_payload(h), h["sig"])
    except (KeyError, TypeError, RecursionError):
        return False


def unverifiable_death(header: dict, tid: str, proof, registry: Registry) -> bool:
    """Does ``proof`` pass every check of ``proves_dead`` that needs no charter, while the charter
    version its evidence names is one ``registry`` does not know (no chain for the home, or not
    that version yet)? Such a proof cannot be verified here, but may be by someone who knows it."""
    try:
        target, gen = proof["sigil"], proof["gen"]
        p = proof["parcel"]
        home = p["home"]
        if not _consumes(header, target, gen) or not isinstance(home, str) or sigil_of(p) != target:
            return False
        if proof["kind"] == "seal":
            seal = proof["seal"]
            votes = _seal_votes(seal)
            if not (seal["sigil"] == target and is_int(seal["gen"]) and seal["gen"] == gen and seal["tid"] != tid
                    and seal["constellation"] == home and votes):
                return False
            version = seal["version"]
        elif proof["kind"] == "votes":
            votes = proof["votes"]
            if not isinstance(votes, list) or not votes or any(
                    v["sigil"] != target or not is_int(v["gen"]) or v["gen"] != gen or v["tid"] == tid
                    or v["constellation"] != home or not is_int(v["version"])
                    or v["version"] != votes[0]["version"] for v in votes):
                return False
            version = votes[0]["version"]
        else:
            return False
        if not is_int(version):
            return False
        return registry.charter(home, version) is None
    except (KeyError, TypeError, AttributeError, RecursionError):
        return False


def _consumes(header: dict, sigil: str, gen) -> bool:
    """Does the header name the input ``[sigil, gen]``, with ``gen`` an integer on both sides?"""
    inputs = header["inputs"]
    return is_int(gen) and isinstance(inputs, list) and any(
        isinstance(i, list) and len(i) == 2 and i[0] == sigil and is_int(i[1]) and i[1] == gen for i in inputs)


def proves_dead(header: dict, tid: str, proof: dict, registry: Registry) -> bool:
    """Does ``proof`` show that transition ``tid`` (with ``header``) can never be sealed?

    A transition names, for every input, the generation at which it must
    be sealed. If some input is sealed to a different transition at that
    generation (``kind == "seal"``), or a quorum of witnesses voted for
    other transitions at that generation (``kind == "votes"``), then quorum
    intersection guarantees ``tid`` never collects a seal for that input.

    The evidence only counts if it comes from the target sigil's *home*
    constellation: the proof reveals the target's ``{home, lock, salt}``,
    which must hash to the named sigil, so the home cannot be faked. A
    seal from any other constellation (anyone can create one) proves
    nothing about the target.
    """
    try:
        target, gen = proof["sigil"], proof["gen"]
        if not _consumes(header, target, gen):
            return False
        p = proof["parcel"]
        home = p["home"]
        if sigil_of(p) != target:
            return False
        if proof["kind"] == "seal":
            seal = proof["seal"]
            return (
                seal["sigil"] == target
                and is_int(seal["gen"]) and seal["gen"] == gen
                and seal["tid"] != tid
                and seal["constellation"] == home
                and verify_seal(seal, registry)
            )
        if proof["kind"] == "votes":
            votes = proof["votes"]
            if any(v["sigil"] != target or not is_int(v["gen"]) or v["gen"] != gen or v["tid"] == tid
                   or v["constellation"] != home for v in votes):
                return False
            counted, charter = _counted_witnesses(votes, registry)
            return charter is not None and len(counted) >= quorum(len(charter["witnesses"]))
    except (KeyError, TypeError, RecursionError):
        return False
    return False


def parse_settlement(cert) -> tuple[str, list] | None:
    """The shape of a settlement certificate (SPEC §3.12), without its signatures.

    Returns ``(tid, [(sigil, gen, home, seal)])`` in header order, or None if the
    certificate is malformed: inputs and header disagree, a parcel does not hash to
    its sigil, or a seal names another sigil, generation, transition or home.
    """
    try:
        h, ins = cert["header"], cert["inputs"]
        hin = h["inputs"]
        if not (isinstance(ins, list) and isinstance(hin, list) and ins and len(ins) == len(hin)
                and all(isinstance(i, list) for i in hin)):
            return None
        tid = transition_id(h)
        out, seen = [], set()
        for pair, e in zip(hin, ins):
            s, g = pair
            p, seal = e["parcel"], e["seal"]
            if (not isinstance(s, str) or s in seen or not is_int(g) or not 0 <= g < 1 << 62
                    or not isinstance(p, dict) or not isinstance(seal, dict) or sigil_of(p) != s):
                return None
            if (seal["sigil"] != s or type(seal["gen"]) is not int or seal["gen"] != g or seal["tid"] != tid
                    or seal["constellation"] != p["home"] or not isinstance(p["home"], str)):
                return None
            seen.add(s)
            out.append((s, g, p["home"], seal))
        return tid, out
    except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
        return None


def verify_settlement(cert, registry: Registry) -> tuple[str, list] | None:
    """A valid settlement certificate shows its transition complete (every input sealed,
    each by its own home). Returns ``(tid, [(sigil, gen, home)])`` or None."""
    parsed = parse_settlement(cert)
    if parsed is None:
        return None
    tid, inputs = parsed
    if not all(verify_seal(seal, registry) for _s, _g, _home, seal in inputs):
        return None
    return tid, [(s, g, home) for s, g, home, _seal in inputs]
