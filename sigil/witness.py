"""The witness: the only network role in Sigil.

A witness answers one question: "may this sigil be consumed by this
transition?" It checks *who* (the lock) and *once* (its own record for the
sigil), and signs a vote. It never sees assets, amounts, outputs or the
transaction graph; it keeps no ledger, orders nothing, and talks to no
other witness.

Per sigil an honest witness keeps a generation counter and at most one
binding per generation. It votes at most once per ``(sigil, generation)``.
A binding is only abandoned (generation bumped) when shown a death proof
that the bound transition can never be sealed. See docs/SPEC.md §5.

With a ``store`` (``sigil.store.WitnessStore``) every state change is made
durable *before* the witness answers, and a restarted witness reloads it,
so a crash can never make it forget a vote and equivocate.
"""

from dataclasses import asdict, dataclass, field

from .charter import (MAX_CHARTER_BYTES, Registry, charter_body, charter_hash, checkpoint_hash, quorum, sign_charter,
                      valid_checkpoint_set)
from .crypto import KeyPair, verify
from .encoding import canonical, digest, hash_preimage, is_hash
from .locks import evaluate, keys_in, unlock_message
from .model import VOTE_FIELDS, heartbeat_payload, release_payload, sigil_of, transition_id, vote_payload
from .paging import union_groups
from .proofs import (RELEASE_WITNESS, STORED_WITNESS, acked_by, parse_settlement, proves_dead, release_cert_key, unverifiable_death,
                     quorum_signed, verify_equivocation, verify_seal, verify_settlement, verify_vote)
from .ratelimit import RateLimiter
from .stamps import StampMint
from .store import WitnessStore, charter_entries, restore_charters


class Rejected(Exception):
    """The witness declined to vote."""


class Unsupported(Rejected):
    """The daemon does not know the call: it is older than this client (never raised by a witness itself)."""


class Conflict(Rejected):
    """The sigil is already bound to a different transition at this generation."""

    def __init__(self, vote: dict | None):
        super().__init__("sigil bound to a different transition")
        self.vote = vote


CONTESTED = "!contested"

# What one request can make a witness store (SPEC §5.1, §5.2). Each refusal is a
# clean Rejected that changes nothing: declining to vote or to release is
# abstention, which is always safe, so these bound storage without touching safety.
MAX_AUTH_BYTES = 32 << 10    # enc({home, lock, salt, unlock, header}) of a SPEND
MAX_PROOF_BYTES = 128 << 10  # enc(proof) of a RELEASE (a death proof for 128 witnesses fits)
MAX_SEAL_BYTES = 64 << 10    # enc(req.seal), the evidence of a late bind (SPEC §5.1 step 4a)
MAX_CERT_BYTES = 64 << 10    # enc(certificate) of an EXPIRE (128 members and 128 standby members fit)
MAX_RELEASE_CERTS = 64       # release certificates one record takes through EXPIRE (SPEC §5.8)
MAX_GEN = 16                 # a sigil is newly bound only below this generation (so at most 16 times)
MAX_SETTLE_BYTES = 512 << 10  # enc(settlement) of a SETTLE (SPEC §5.7)

# Record.settled (SPEC §5, §5.7).
UNSETTLED, SETTLED, CHECKPOINTED = 0, 1, 2
MAX_UNVERIFIED_RELEASES = 4  # per tid, releases a standby member keeps that it cannot verify (§5.5)
MAX_GEN_VALUE = 1 << 62      # no authorisation names a generation at or above this (SPEC §5.1 step 3)
MAX_STATUS_AUTHS = 4         # authorisations one STATUS reply carries as evidence (SPEC §5.3)
MAX_STATUS_SCAN = 64         # distinct transitions of a record's log one STATUS reads to find them
# Requests without a stamp (SPEC §5.1 step 4b), all clients together, in two budgets. First every candidate's
# seal and authorisation are checked: a forged seal costs one or a few signature verifications there. Only a
# request that passes (a quorum really signed, and the owner authorised) draws on the second, for binding it.
STAMPLESS_CHECK_RATE, STAMPLESS_CHECK_BURST = 32.0, 256
STAMPLESS_RATE, STAMPLESS_BURST = 4.0, 32
# What one client may have refused after the witness did the work (the daemon names the client): a few at
# once, then one a minute. Using the budget for checks up so takes 1920 addresses.
STAMPLESS_FAIL_RATE, STAMPLESS_FAIL_BURST = 1.0 / 60, 4
# A client that has had a request refused after the witness did the work (within an hour: one token, refilled
# slowly) takes from the budget for checks only while more than the reserve is in it: what the reserve's worth
# of refill brings goes to clients with no refusal to their name first (PAID_STAMPS section 17).
STAMPLESS_STANDING_RATE, STAMPLESS_STANDING_BURST = 1.0 / 3600, 1
STAMPLESS_CHECK_RESERVE = 64
STAMPLESS_REFUSED_KEPT = 4096   # seals (with their authorisation) that failed verification, not verified again


# What a build does, as a witness or standby member of it announces in /v0/info (WIRE.md "Features").
# "checkpoint": it understands charter checkpoints (SPEC §5.7); a driver puts a checkpoint in a charter only if
# every member that must adopt or stand by for it announces this, since an older version would ignore the set.
# "evidence": STATUS carries the owner authorisations (§5.3). The rest are protections an operator can look for
# (``sigil.protections``): "release-certificates" (UNHELD, EXPIRE and their effect on a handover, §5.8),
# "committee-certificates" (a certificate counts only with every standby member's signature), "mirror-expiry"
# (MIRROR stores no expired authorisation without a seal, §5.5), "certificate-history" (no release statement
# or storage receipt for a binding its log ever held, §5.8), "certificate-versions" (a final certificate drops a
# binding only at a version later than its own, §5.8), "bounded-evidence" (handed-over evidence is
# stored and returned in bounded form, so padding cannot silence the member, §5.3, §5.4) and "canonical-forms"
# (one accepted spelling of every value, WIRE.md). "frozen-statements": a frozen member and a fenced standby
# member still sign UNHELD, so an incomplete rotation does not hold releases (§5.8). The Rust witness announces
# the same list.
FEATURES = ["checkpoint", "evidence", "release-certificates", "release-receipts", "committee-certificates", "mirror-expiry",
            "bounded-evidence", "canonical-forms", "certificate-history", "certificate-versions",
            "frozen-statements", "paged-handover"]


def _encoding(x):
    """``enc(x)``, or a key unique to ``x`` if it has none (in-process callers only)."""
    try:
        return canonical(x)
    except (ValueError, TypeError, RecursionError):
        return id(x)


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _too_big(x, limit: int) -> bool | None:
    """Is ``enc(x)`` longer than ``limit`` bytes? None if ``x`` has no canonical encoding."""
    try:
        return len(canonical(x)) > limit
    except (ValueError, TypeError, RecursionError):
        return None


@dataclass
class Record:
    gen: int = 0
    tid: str | None = None          # bound transition at ``gen`` (or CONTESTED)
    header: dict | None = None
    vote: dict | None = None        # our vote for (sigil, gen, tid) under the current charter
    log: list = field(default_factory=list)    # evidence handed to successors on rotation
    votes: list = field(default_factory=list)  # every vote we ever cast on this sigil
    abstain: bool = False           # our key already voted another tid at ``gen``: never vote here
    candidates: list = field(default_factory=list)  # CONTESTED: live [gen, tid, header] still to be proven dead
    # SETTLED: a certificate showed (gen, tid) complete; CHECKPOINTED: in our charter's
    # checkpoint set (no log). Either way the record never votes or releases again.
    settled: int = UNSETTLED

    def copy(self) -> "Record":
        """A working copy; log entries are never mutated, so the lists are copied shallowly."""
        return Record(self.gen, self.tid, self.header, self.vote, list(self.log), list(self.votes),
                      self.abstain, list(self.candidates), self.settled)


def header_inputs(header) -> list | None:
    """The ``(sigil, generation)`` pairs of a header, or None unless every input is a list of a string
    and an integer in ``[0, 2**62)``: the same in both witnesses (WIRE.md "Canonical forms")."""
    inputs = header["inputs"]
    if not isinstance(inputs, list) or not all(
            isinstance(i, list) and len(i) == 2 and isinstance(i[0], str) and _is_int(i[1])
            and 0 <= i[1] < MAX_GEN_VALUE for i in inputs):
        return None
    return [(s, g) for s, g in inputs]


def authorises(sigil: str, auth: dict) -> tuple[int, str] | None:
    """Validate an owner authorisation; return the (gen, tid) it binds, or None."""
    try:
        h = auth["header"]
        if sigil_of(auth) != sigil:
            return None
        inputs = header_inputs(h)
        if inputs is None:
            return None
        gens = [g for s, g in inputs if s == sigil]
        if len(gens) != 1 or len({s for s, _ in inputs}) != len(inputs):
            return None
        gen = gens[0]
        exp = auth["unlock"].get("expires")
        if not isinstance(exp, int) or isinstance(exp, bool):
            return None
        tid = transition_id(h)
        if not evaluate(auth["lock"], auth["unlock"], sigil, tid, None):
            return None
        return gen, tid
    except (KeyError, TypeError, ValueError, AttributeError):  # e.g. a non-object unlock
        return None


def holder_signed(sigil: str, auth: dict) -> tuple[int, str, int] | None:
    """``(gen, tid, expires)`` of a release request (SPEC §5.8): shaped as an authorisation of ``sigil``, and
    signed by at least one key its lock names (or satisfying the lock). Unlike ``authorises`` it does not ask
    that the lock be satisfied: one party of a multi-party lock may release what only it pledged."""
    try:
        h, unlock = auth["header"], auth["unlock"]
        if sigil_of(auth) != sigil:
            return None
        inputs = header_inputs(h)
        if inputs is None:
            return None
        gens = [g for s, g in inputs if s == sigil]
        if len(gens) != 1 or len({s for s, _ in inputs}) != len(inputs):
            return None
        gen, exp = gens[0], unlock.get("expires")
        if not (_is_int(exp) and 0 <= exp < MAX_GEN_VALUE):
            return None
        tid = transition_id(h)
        if not evaluate(auth["lock"], unlock, sigil, tid, None):
            msg = unlock_message(sigil, tid, exp)
            keys = keys_in(auth["lock"])
            if not any(pk in keys and verify(pk, "unlock", msg, sig) for pk, sig in unlock["sigs"].items()):
                return None
        return gen, tid, exp
    except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
        return None


def release_request(req: dict, cid: str, version: int, clock) -> tuple[str, int, str, int]:
    """The checks a witness and a standby member make alike before they sign a release statement."""
    if not isinstance(req, dict):
        raise Rejected("malformed request")
    if req.get("home") != cid or not _is_int(req.get("version")) or req["version"] != version:
        raise Rejected("not serving this constellation version")
    sigil = req.get("sigil")
    auth = {k: req.get(k) for k in ("home", "lock", "salt", "unlock", "header")}
    big = _too_big(auth, MAX_AUTH_BYTES)
    if big:
        raise Rejected("authorisation too large")
    got = holder_signed(sigil, auth) if big is not None else None
    if got is None:
        raise Rejected("malformed request or not signed by a holder")
    gen, tid, expires = got
    if int(clock()) <= expires:
        raise Rejected("the authorisation has not expired")
    return sigil, gen, tid, expires


def certs_of(log: list) -> int:
    return sum(1 for e in log if isinstance(e, dict) and e.get("kind") == "expired")


def _cert_of(e, gen: int, tid: str) -> bool:
    return isinstance(e, dict) and e.get("kind") == "expired" and e.get("gen") == gen and e.get("tid") == tid


def covered(log: list, gen: int, tid: str, expires: int, final: bool, version: int) -> bool:
    """Does ``log`` already hold a release certificate of ``(gen, tid)`` reaching ``expires``? A final one is
    only covered by a final one, and none by one of a version later than ``version`` (the new certificate's):
    that one drops at fewer adopters."""
    return any(_cert_of(e, gen, tid) and e.get("expires", -1) >= expires and e.get("version", version + 1) <= version
               and (not final or e.get("stored") is True) for e in log)


def with_certificate(log: list, cert: dict, gen: int, tid: str, expires: int) -> list:
    """``log`` with ``cert`` added; a final certificate replaces the bare ones it covers."""
    if cert.get("stored") is True:
        log = [e for e in log if not (_cert_of(e, gen, tid) and e.get("stored") is not True
                                      and e.get("expires", -1) <= expires)]
    if certs_of(log) >= MAX_RELEASE_CERTS:
        raise Rejected("too many release certificates for this sigil")
    return log + [cert]


def vetoed(sigil: str, log: list, gen: int, tid: str, expires: int) -> tuple[bool, bool]:
    """The veto of release certificates (SPEC §5.8), for a new vote (or mirror ack) on an authorisation of
    ``(gen, tid)`` expiring ``expires``, by a key whose log is ``log``: ``(refuse, record)``.

    ``refuse``: a certificate we hold covers that authorisation and every one of this transition in our log.
    ``record``: it covers those in our log but not this later one, which must be in the log before the vote
    leaves, or a later handover could drop the binding we voted."""
    held = max((e["expires"] for e in log if _cert_of(e, gen, tid) and _is_int(e.get("expires"))), default=None)
    if held is None:
        return False, False
    bound = max((e["auth"]["unlock"]["expires"] for e in log
                 if isinstance(e, dict) and e.get("kind") == "bind" and _bind_key(sigil, e) == (gen, tid)),
                default=-1)
    return max(expires, bound) <= held, bound <= held < expires


def ever_bound(sigil: str, log: list, gen: int, tid: str) -> bool:
    """Has ``log`` ever held a binding of ``(gen, tid)``, held still or since released by a death proof?

    A member signs no release statement for one (SPEC §5.8). A transition that was sealed and then died is
    held by nobody, yet a certificate of it would let a member that cannot verify the death proof drop the
    sealed binding. The ``bind`` entry is what every later version inherits from a seal, so it is the test.
    """
    return any(isinstance(e, dict) and e.get("kind") == "bind" and _bind_key(sigil, e) == (gen, tid) for e in log)


def _retired_ok(req) -> bool:
    """Does a UNHELD request ask a frozen or fenced member to sign all the same (SPEC §5.8)?"""
    return isinstance(req, dict) and req.get("retired_ok") is True


def seals_binding(seal, registry, cid: str, version: int, sigil: str, gen: int, tid: str) -> bool:
    """Is ``seal`` the evidence that lets an expired authorisation still be bound (SPEC §5.1 step 4a; a
    standby member's MIRROR asks the same, §5.5)? A plain valid seal (§3.6, no vote is discounted: Lemma 1
    counts every vote), of this constellation and this version, for exactly this binding. A malformed,
    oversized or foreign seal is no evidence."""
    if not isinstance(seal, dict) or _too_big(seal, MAX_SEAL_BYTES) is not False:
        return False
    try:
        return (seal.get("constellation") == cid and _is_int(seal.get("version")) and seal["version"] == version
                and seal.get("sigil") == sigil and _is_int(seal.get("gen")) and seal["gen"] == gen
                and seal.get("tid") == tid and verify_seal(seal, registry))
    except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
        return False


def _bind_key(sigil: str, entry) -> tuple | None:
    """The ``(gen, tid)`` a ``bind`` log entry binds, read from its own authorisation (never from
    the entry's ``gen`` key, which an earlier build's ADOPT kept as it received it), or None. Entries in a log were
    verified when they were kept, so this only derives, it does not check signatures."""
    try:
        if entry.get("kind") != "bind":
            return None
        h = entry["auth"]["header"]
        gens = [g for s, g in h["inputs"] if s == sigil]
        return (gens[0], transition_id(h)) if len(gens) == 1 else None
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def _atoms(lock: dict, out: dict) -> dict:
    """The preimage hashes and the accused witnesses a (well-formed) lock names."""
    op = lock["op"]
    if op == "hash":
        out["hashes"].add(lock["h"])
    elif op == "equivocation":
        out["witnesses"].add(lock["witness"])
    for x in lock["of"] if op in ("all", "any") else ():
        _atoms(x, out)
    return out


def minimal_vote(v: dict) -> dict:
    """``v`` with only the keys a vote has (SPEC §3.3); the rest is unsigned and anyone's to add."""
    if not isinstance(v, dict) or all(k == "sig" or k in VOTE_FIELDS for k in v):
        return v
    return {k: v[k] for k in (*VOTE_FIELDS, "sig") if k in v}


def bounded_auth(sigil: str, auth: dict) -> dict:
    """A verified owner authorisation, as it is stored and returned: itself if a SPEND would take
    it (``enc`` at most MAX_AUTH_BYTES, so byte for byte what was submitted), else its **minimal
    form** (SPEC §5.3): ``{home, lock, salt, header, unlock}`` with, in ``unlock``, only the
    signatures, preimages and equivocation proofs the lock names and that verify. Everything
    dropped is unsigned, so whoever hands an authorisation over can add any amount of it. What is
    left is signed or committed to by the sigil, and satisfies the lock exactly as before."""
    if _too_big(auth, MAX_AUTH_BYTES) is not True:
        return auth
    try:
        lock, unlock, header = auth["lock"], auth["unlock"], auth["header"]
        msg = unlock_message(sigil, transition_id(header), unlock.get("expires"))

        def field(name, kind):
            x = unlock.get(name)
            return x if isinstance(x, kind) else kind()

        sigs, preimages = field("sigs", dict), field("preimages", dict)
        atoms = _atoms(lock, {"hashes": set(), "witnesses": set()})
        out_sigs = {pk: sigs[pk] for pk in sorted(keys_in(lock))
                    if isinstance(sigs.get(pk), str) and verify(pk, "unlock", msg, sigs[pk])}
        out_pre = {}
        for h in sorted(atoms["hashes"]):
            try:
                if isinstance(preimages.get(h), str) and hash_preimage(preimages[h]) == h:
                    out_pre[h] = preimages[h]
            except ValueError:
                pass
        proofs = []
        for w in sorted(atoms["witnesses"]):
            for p in field("equivocations", list):
                if (isinstance(p, dict) and isinstance(p.get("a"), dict) and p["a"].get("witness") == w
                        and verify_equivocation(p)):
                    proofs.append({x: {**vote_payload(p[x]), "sig": p[x]["sig"]} for x in ("a", "b")})
                    break
        return {"home": auth["home"], "lock": lock, "salt": auth["salt"], "header": header,
                "unlock": {"sigs": out_sigs, "preimages": out_pre, "equivocations": proofs,
                           "expires": unlock.get("expires")}}
    except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
        return auth   # not a verified authorisation: nothing to derive it from


def _citation(proof: dict) -> bytes | int:
    """Which charter versions a death proof rests on: a later adopter may know one and not another."""
    cited = [proof["seal"]] if proof.get("kind") == "seal" else proof.get("votes", [])
    return _encoding([proof.get("kind"),
                      sorted({(v["constellation"], v["version"]) for v in cited})])


def compact_evidence(sigil: str, entries: list, dead: set) -> list:
    """Verified handover entries, each **meaning** once and in bounded form (SPEC §5.4).

    ADOPT and STANDBY drop repeats by whole-entry encoding before they verify; a predecessor can
    still make any number of distinct copies of one thing (a key nobody reads), which every later
    version would carry. So after verification: one ``bind`` per ``(gen, tid)``, the one expiring
    last (a release certificate voids by expiry, §5.8, so the latest expiry stands for all), then
    the shortest, as ``bounded_auth``; one verified ``release`` per tid and cited charter
    versions, one ``seal`` per ``(gen, tid, version)``, each the shortest, and one ``vote`` per
    ``(witness, gen, tid)``, the latest version's. Each keeps only the keys of its kind,
    and the place of the first of its meaning. Release certificates (already one per
    transition) and releases nobody here can verify (``dead`` has no such tid; capped by
    MAX_UNVERIFIED_RELEASES) are left as they are."""
    out: dict = {}   # meaning -> (rank, entry), in order of first appearance
    for e in entries:
        kind, rank = e.get("kind"), ()
        if kind == "bind":
            auth = bounded_auth(sigil, e["auth"])
            h = auth["header"]
            gen = next(g for s, g in h["inputs"] if s == sigil)
            meaning = (kind, gen, transition_id(h))
            new = {"kind": kind, "gen": gen, "auth": auth}
            rank = (-auth["unlock"]["expires"],)
        elif kind == "release" and e.get("tid") in dead:
            meaning = (kind, e["tid"], _citation(e["proof"]))
            new = {k: e[k] for k in ("kind", "gen", "tid", "header", "proof") if k in e}
        elif kind == "seal":
            sl = e["seal"]
            meaning = (kind, sl["gen"], sl["tid"], sl["version"])
            new = {k: e[k] for k in ("kind", "gen", "tid", "seal") if k in e}
        elif kind == "vote":
            v = minimal_vote(e["vote"])
            # Not the version: a re-used key voting an inherited binding in version after version would
            # add one vote each. Which key, at which generation, for what is all a later adopter's
            # abstention reads (``adopt``); the latest version's vote stands for the earlier ones.
            meaning = (kind, v["witness"], v["gen"], v["tid"])
            new = {"kind": kind, "vote": v}
            rank = (-v["version"],)
        else:
            meaning, new = (None, _encoding(e)), e
        enc = _encoding(new)
        rank = (*rank, len(enc) if isinstance(enc, bytes) else 0)
        if meaning not in out or rank < out[meaning][0]:
            out[meaning] = (rank, new)
    return [e for _rank, e in out.values()]


def reply_auths(sigil: str, found: dict) -> dict:
    """The authorisations of ``found`` that a STATUS reply may carry, each in bounded form: only those of
    at most MAX_AUTH_BYTES, which is all a SPEND or MIRROR takes, so a reply of MAX_STATUS_AUTHS of them
    stays under what a client reads (SPEC §5.3 "Reply size"). A larger one has signed parts that are too
    large: it came from a handover, which has no size limit, or from a store an earlier build wrote. It is
    left out (the binding is still reported, as one without evidence), since sending it would make the
    whole reply too large to read and the member count as silent."""
    bounded = {k: bounded_auth(sigil, a) for k, a in found.items()}
    return {k: a for k, a in bounded.items() if _too_big(a, MAX_AUTH_BYTES) is False}


def status_auths(sigil: str, rec: "Record", gen: int) -> list:
    """The evidence a STATUS for generation ``gen`` returns (SPEC §5.3): for the transitions the
    record reports at ``gen`` (its binding if it is at ``gen``, every candidate if it is contested,
    and every vote it cast at ``gen``, in that order, each tid once), the entry
    ``{gen, tid, auth}`` with the owner authorisation from its own log; a transition whose
    authorisation is not there (a checkpointed record, §5.7) simply has no entry: "unavailable".

    A holder reads a missing entry as "this member has no evidence" (§4 rule 3b), so neither cap
    may be spent on what it did not ask for. The scan counts distinct transitions that consume
    ``sigil`` at one of the reported generations, at most MAX_STATUS_SCAN: a handover log may
    repeat one old authorisation any number of times in a record an earlier build adopted.
    And when more than MAX_STATUS_AUTHS transitions have evidence, those this witness voted for
    at ``gen`` are kept first."""
    reported: list = []

    def want(g, tid):
        if (g, tid) not in reported:
            reported.append((g, tid))
    if rec.tid == CONTESTED:
        for c in rec.candidates:
            want(c[0], c[1])
    elif rec.tid is not None and rec.gen == gen:
        want(gen, rec.tid)
    voted = []
    for v in rec.votes:
        if v.get("gen") == gen:
            want(gen, v.get("tid"))
            voted.append((gen, v.get("tid")))
    gens = {g for g, _ in reported}
    found: dict = {}
    seen: list = []      # headers already read, at most MAX_STATUS_SCAN
    for e in rec.log:
        if len(seen) >= MAX_STATUS_SCAN or len(found) >= len(reported):
            break
        if not isinstance(e, dict) or e.get("kind") != "bind":
            continue
        try:
            header = e["auth"]["header"]
            if not any(s == sigil and g in gens for s, g in header["inputs"]) or header in seen:
                continue
        except (KeyError, TypeError, ValueError):
            continue
        seen.append(header)
        k = _bind_key(sigil, e)
        if k in reported and k not in found:
            found[k] = e["auth"]
    fits = reply_auths(sigil, found)
    have = [k for k in reported if k in fits]
    chosen = sorted(have, key=lambda k: k not in voted)[:MAX_STATUS_AUTHS]     # stable: our votes first
    return [{"gen": g, "tid": t, "auth": fits[(g, t)]} for g, t in have if (g, t) in chosen]


class Evidence:
    """What a handover log of one sigil proves (SPEC §5.4), as ADOPT and STANDBY read it."""

    def __init__(self):
        self.binds: dict[tuple, dict] = {}   # (gen, tid) -> header, of verified bind entries
        self.dead: set[str] = set()          # tids whose death proof verified
        self.sealed: set[tuple] = set()      # (gen, tid) with a verified seal
        self.votes: list = []                # verified votes of this constellation on the sigil
        self.log: list = []                  # verified evidence bearing on a binding, in order
        self.kept: list = []                 # ``log`` plus the verified vote entries, in order
        self.released: dict = {}             # (gen, tid) -> (expires, entry) of final certificates that drop here
        self.later: dict = {}                # (gen, tid, version) -> ... of final ones too new to drop here
        self.bare: dict = {}                 # (gen, tid) -> (expires, entry) of verified bare certificates


def classify_evidence(sigil: str, log: list, cid: str, registry, voter: str | None = None,
                      members=None, below: int | None = None) -> Evidence:
    """Verify each entry of a (deduplicated) handover log of ``sigil`` for constellation ``cid``.

    Bind entries count if their authorisation passes §5.1 step 3 (with no clock); release
    entries if their death proof verifies against their header; seal entries if the seal
    verifies for this sigil and constellation; vote entries if the vote is a valid vote of
    this constellation on this sigil. Releases and seals only ever bear on bound transactions
    (an honest witness logs one only for a transaction it bound), so ``log`` keeps them only
    for a transaction bound in this evidence; everything else is junk anyone could add.
    With ``voter``, only that key's votes are checked and kept (ADOPT needs only its own).

    ``below`` is the charter version the log is read for (ADOPT, STANDBY, a contested record):
    a final release certificate drops bindings only there if its own version is lower (SPEC
    §5.8). One of that version or a later one is still carried, and its holders veto. Every
    protocol reader passes it; None lets any final certificate drop.

    Without ``voter`` (STANDBY) ``kept`` also holds, for a binding it keeps and no verified release
    of, up to ``MAX_UNVERIFIED_RELEASES`` releases whose death proof passes every check that needs
    no charter but names a charter version this member does not know (``unverifiable_death``: a
    later adopter that knows it can verify it), within ``MAX_PROOF_BYTES``; and a vote
    only if its sigil has a kept binding or its signer is in ``members`` (the version handed
    over, so a re-used key's own votes travel): votes on made-up sigils are padding.
    """
    ev = Evidence()
    releases, seals, votes, unknown, bound = [], [], [], [], []
    for e in log:
        kind = e.get("kind")
        if kind == "expired":
            k = release_cert_key(sigil, e, cid, registry) if _too_big(e, MAX_CERT_BYTES) is False else None
            if k is not None:
                # Nobody in the certificate's version or after it held the transition: that says nothing
                # of what members of an EARLIER version, adopting late, may still vote (SPEC §5.8).
                if e.get("stored") is not True:
                    best, key = ev.bare, k[:2]
                elif below is None or e["version"] < below:
                    best, key = ev.released, k[:2]
                else:
                    best, key = ev.later, (*k[:2], e["version"])
                if k[2] > best.get(key, (-1,))[0]:
                    best[key] = (k[2], e)
        elif kind == "vote":
            v = e.get("vote")
            try:
                # A vote counts only if signed by a member of the version it names (or, for
                # ADOPT, by our own key): anyone can mint keys and sign votes with them.
                if ((v["witness"] == voter if voter is not None else
                     (_is_int(v["version"]) and v["witness"] in ((registry.charter(cid, v["version"]) or {})
                                                                  .get("witnesses", ()))))
                        and v["sigil"] == sigil and v["constellation"] == cid and _is_int(v["gen"])
                        and isinstance(v["tid"], str) and verify_vote(v)):
                    ev.votes.append(v)
                    votes.append(e)
            except (KeyError, TypeError):
                pass
        elif kind == "bind":
            b = authorises(sigil, e.get("auth", {}))
            if b is not None:
                bound.append((b, e))
        elif kind == "seal":
            sl = e.get("seal")
            try:
                if sl["sigil"] == sigil and sl["constellation"] == cid and verify_seal(sl, registry):
                    ev.sealed.add((sl["gen"], sl["tid"]))
                    seals.append(((sl["gen"], sl["tid"]), e))
            except (KeyError, TypeError):
                pass
        elif kind == "release":
            h, t = e.get("header"), e.get("tid")
            try:
                if transition_id(h) == t and proves_dead(h, t, e.get("proof"), registry):
                    ev.dead.add(t)
                    releases.append((t, e))
                elif (voter is None and transition_id(h) == t
                      and unverifiable_death(h, t, e.get("proof"), registry)
                      and _too_big(e.get("proof"), MAX_PROOF_BYTES) is False):
                    unknown.append((t, e))
            except (KeyError, TypeError, ValueError):
                pass
    # A FINAL release certificate voids every authorisation of its transition up to its expiry, however it got
    # into this evidence (SPEC §5.8): unless a seal shows the transition was bound by a quorum after all, or a
    # death proof already settles it. A bare certificate drops nothing here: it is carried, and its holders veto.
    for b, e in bound:
        if (b in ev.released and b not in ev.sealed and b[1] not in ev.dead
                and e["auth"]["unlock"]["expires"] <= ev.released[b][0]):
            continue
        ev.binds[b] = e["auth"]["header"]
        ev.log.append(e)
    bound_tids = {t for (_g, t) in ev.binds}
    useful = {id(e) for e in ev.log}
    useful |= {id(e) for _x, e in ev.released.values()}
    useful |= {id(e) for b, (x, e) in ev.bare.items() if x > ev.released.get(b, (-1,))[0]}
    useful |= {id(e) for (g, t, _v), (x, e) in ev.later.items() if x > ev.released.get((g, t), (-1,))[0]}
    useful |= {id(e) for t, e in releases if t in bound_tids}
    useful |= {id(e) for b, e in seals if b in ev.binds}
    ev.log = [e for e in log if id(e) in useful]
    bound_sigil = bool(ev.binds)
    useful |= {id(e) for e in votes if voter is not None or bound_sigil or e["vote"]["witness"] in (members or ())}
    count: dict = {}
    for t, e in unknown:
        if t in bound_tids and t not in ev.dead and count.get(t, 0) < MAX_UNVERIFIED_RELEASES:
            count[t] = count.get(t, 0) + 1
            useful.add(id(e))
    ev.kept = [e for e in log if id(e) in useful]
    return ev


MAX_CITED_HOMES = 256   # constellations HANDOVER_SIZE names (the charters release entries cite)


def cited_homes(entry) -> set:
    """The constellations whose charters a release entry's death proof cites; empty for any other entry."""
    proof = entry.get("proof") if isinstance(entry, dict) and entry.get("kind") == "release" else None
    if not isinstance(proof, dict):
        return set()
    out = set()
    for x in (proof.get("parcel"), proof.get("seal")):
        c = x.get("home", x.get("constellation")) if isinstance(x, dict) else None
        if isinstance(c, str):
            out.add(c)
    for v in (proof.get("votes") if isinstance(proof.get("votes"), list) else []):
        if isinstance(v, dict) and isinstance(v.get("constellation"), str):
            out.add(v["constellation"])
    return out


def handover_size(logs, checkpoint, own: str | None = None) -> dict:
    """``{sigils, bytes, vote_bytes, homes}`` of the snapshot holding ``logs`` (``(sigil, entries)`` pairs) but
    for the sigils ``checkpoint`` (a list of ``[sigil, gen, tid]``) names; ``homes``: the constellations other
    than ``own`` that its release entries cite, which a new member needs the charters of."""
    if checkpoint is not None and not isinstance(checkpoint, list):
        raise ValueError("checkpoint must be a list")
    skip = {e[0] for e in checkpoint or () if isinstance(e, list) and e and isinstance(e[0], str)}
    sigils = size = votes = 0
    homes: set = set()
    for sigil, log in logs:
        if sigil in skip:
            continue
        sigils += 1
        size += len(canonical(sigil)) + 3
        for e in log:
            homes |= cited_homes(e)
            n = len(canonical(e)) + 1
            size += n
            if isinstance(e, dict) and e.get("kind") == "vote":
                votes += n
    homes = sorted(h for h in homes if h != own and is_hash(h))[:MAX_CITED_HOMES]
    return {"sigils": sigils, "bytes": size, "vote_bytes": votes, "homes": homes}


class Witness:
    features = FEATURES
    def __init__(self, kp: KeyPair, registry: Registry, clock, *, stamp_mint: StampMint | None = None,
                 store: WitnessStore | None = None):
        self.kp = kp
        self.pk = kp.pk
        self.registry = registry
        self.clock = clock
        self.stamps = stamp_mint
        self.stampless_checks = RateLimiter(STAMPLESS_CHECK_RATE, STAMPLESS_CHECK_BURST)
        self.stampless = RateLimiter(STAMPLESS_RATE, STAMPLESS_BURST)
        self.stampless_failures = RateLimiter(STAMPLESS_FAIL_RATE, STAMPLESS_FAIL_BURST)
        self.stampless_standing = RateLimiter(STAMPLESS_STANDING_RATE, STAMPLESS_STANDING_BURST)
        self._stampless_stood = False          # did the request being served take its client's good standing
        self.stampless_client = None            # who asks, set by a rate-limiting daemon around ``spend``
        self._stampless_refused: dict = {}      # insertion-ordered: the digests of refused evidence
        self._stampless_key = None              # that of the request being served
        self.cid: str | None = None
        self.version: int | None = None
        self.frozen = False
        self.rev = 0   # state changes persisted in this process (``_persist``)
        self.frozen_for: str | None = None  # hash of the one successor charter we froze for
        self.records: dict[str, Record] = {}
        self._charters_saved: dict[str, int] = {}  # cid -> chain length the store holds
        self._charters_keep = set(registry.ids())  # constellations the registry file names
        self.store = store
        self._store_format = 0
        if store is not None:
            self._restore()

    # ------------------------------------------------------------ durability

    def _restore(self) -> None:
        state = self.store.load()
        self._store_format = max(state["format"], 3 if state["stamp_key"] is not None else 0)
        if state["stamp_key"] is not None and state["format"] < 3:
            self.store.append([("format", "", 3)])
        if state["pk"] is None:
            self.store.append([("pk", "", self.pk)])
        elif state["pk"] != self.pk:
            raise ValueError("store belongs to a different witness key")
        # Charter chains learned before the restart: the registry file may predate them.
        self._charters_saved = restore_charters(self.registry, state.get("charters", {}))
        if state["member"] is not None:
            self.cid, self.version = state["member"]
        # Stores written before successor binding hold ``true``: the successor
        # is unknown, so any further freeze is refused.
        self.frozen = bool(state["frozen"])
        self.frozen_for = state["frozen"] if isinstance(state["frozen"], str) else None
        self.records = {s: Record(**r) for s, r in state["records"].items()}
        # A witness from before RELEASE bound a lone candidate left it contested, having used
        # the only proof that names it. Nothing is written: the stored record gives the same
        # answer on every load, and the next change of the record stores it.
        for rec in self.records.values():
            if rec.tid == CONTESTED:
                self._bind_lone(rec)
        if self.stamps is not None:
            self.stamps.mark_redeemed(state["stamps"])

    def _persist(self, *entries: tuple[str, str, object]) -> None:
        """Make ``entries`` durable (no-op without a store). Callers mutate state only afterwards."""
        if any(kind != "charter" for kind, _key, _value in entries):
            self.rev += 1   # what a snapshot held for paging is checked against (``sigil.paging``)
        if self.store is not None:
            self.store.append(list(entries))

    def remember_charters(self) -> None:
        """Persist every charter chain our registry learned (by gossip or ADOPT) that the
        store does not hold yet, so a restart from an older registry file still knows them."""
        if self.store is not None:
            saved = dict(self._charters_saved)
            entries = charter_entries(self.registry, saved, self._charters_keep)
            if entries:
                self._persist(*entries)
            self._charters_saved = saved

    def _format_entry(self) -> list:
        """Written with every settled or checkpointed record: a store holding one must not be
        opened by a version that cannot read it (a Rust binary from before compaction refuses
        an unknown entry kind; a Python one fails on the ``settled`` field), since a checkpointed
        record has no log and an old version would hand it over as nothing. Keep format 3
        after stamp-key pinning so an older daemon cannot drop that guard."""
        return [("format", "", max(2, self._store_format))]

    @staticmethod
    def _rec(sigil: str, rec: Record) -> tuple[str, str, dict]:
        return ("record", sigil, asdict(rec))

    # ------------------------------------------------------------ membership

    def _check_member(self, cid: str, version: int) -> None:
        charter = self.registry.charter(cid, version)
        if charter is None or self.pk not in charter["witnesses"]:
            raise ValueError("not a member of this charter")

    def join(self, cid: str, version: int) -> None:
        self._check_member(cid, version)
        self._persist(("member", "", [cid, version]))
        self.cid, self.version = cid, version

    def _vote(self, sigil: str, gen: int, tid: str) -> dict:
        v = {
            "constellation": self.cid, "version": self.version, "witness": self.pk,
            "sigil": sigil, "gen": gen, "tid": tid, "time": int(self.clock()),
        }
        v["sig"] = self.kp.sign("vote", vote_payload(v))
        return v

    # ----------------------------------------------------------------- spend

    def spend(self, req: dict) -> dict:
        """Vote to bind ``req["sigil"]`` to the transition whose header is given.

        ``req`` carries: sigil, header, home, lock, salt, unlock, [stamp].
        """
        if self.cid is None or self.frozen:
            raise Rejected("witness not active")
        if not isinstance(req, dict):
            raise Rejected("malformed request")
        # A stamp is redeemed (in memory, once) before anything else is checked, so a refused request
        # still burns it. The burn becomes durable together with the vote it paid for when there is
        # one (a crash leaves both or neither: a stamp is never burned without its vote), and alone
        # otherwise; either way before this call returns or raises.
        # The one request taken without a stamp (SPEC §5.1 step 4b): it carries none and would newly bind on
        # the evidence of a full-quorum seal, which ``_spend`` then verifies.
        burn: list = []
        stampless = False
        self._stampless_key, self._stampless_stood = None, False
        if self.stamps is not None:
            if self.stamps.redeem(req.get("stamp")):
                burn.append(("stamp", req["stamp"]["serial"], True))
            elif req.get("stamp") is None and self._stampless_candidate(req):
                stampless = True
            else:
                raise Rejected("missing or spent stamp")
        try:
            out = self._spend(req, burn, stampless)
        except Rejected:
            self._burn(burn)  # a refused request still pays for the attention it took
            raise                # (a stampless one keeps the client's charge for the work it caused)
        except BaseException:
            self._unredeem(burn)  # a failure (a full disk, ...): nothing was answered, so the stamp is as it was
            if stampless:
                self._stampless_refund()
            raise
        if stampless:
            self._stampless_refund()
        self._burn(burn)  # no new vote was written with it (the sigil already held one)
        return out

    def _burn(self, burn: list) -> None:
        """Make the burn of a stamp durable on its own (it was not written with a vote)."""
        if burn:
            try:
                self._persist(*burn)
            except BaseException:
                self._unredeem(burn)
                raise
            burn.clear()

    def _unredeem(self, burn: list) -> None:
        """Forget the in-memory redemption of a stamp whose burn did not become durable."""
        for _kind, serial, _ in burn:
            self.stamps.unredeem(serial)
        burn.clear()

    def _sealed_for(self, req: dict, sigil: str, gen: int, tid: str) -> bool:
        """Does ``req.seal`` show ``(sigil, gen, tid)`` sealed by a quorum of *our* charter version?
        The evidence of a late bind (SPEC §5.1 step 4a), see ``seals_binding``."""
        return seals_binding(req.get("seal"), self.registry, self.cid, self.version, sigil, gen, tid)

    def _stampless_candidate(self, req: dict) -> bool:
        """May this unstamped request be bound (SPEC §5.1 step 4b)? Cheapest checks first. Without any
        signature: the seal must be shaped like a quorum of distinct members of our version sealing exactly the
        request's transition, the sigil must be unbound here, and the same evidence must not have failed before.
        Then, against the client's budget for failures (given back unless the request is refused) and the budget
        for checks (a client with a refusal in the last hour only while more than the reserve is in it): a quorum
        of the seal's signatures, then the owner's authorisation. Only a request that passes both takes a token
        from the budget for binding."""
        seal, sigil = req.get("seal"), req.get("sigil")
        if not (isinstance(seal, dict) and isinstance(sigil, str) and req.get("home") == self.cid):
            return False
        charter = self.registry.charter(self.cid, self.version)
        votes, gen = seal.get("votes"), seal.get("gen")
        if charter is None or not isinstance(votes, list) or not _is_int(gen):
            return False
        members = set(charter["witnesses"])
        if not quorum(len(members)) <= len(votes) <= len(members):
            return False
        names = [v.get("witness") if isinstance(v, dict) else None for v in votes]
        if not all(isinstance(n, str) and n in members for n in names) or len(set(names)) != len(names):
            return False
        if not (seal.get("constellation") == self.cid and _is_int(seal.get("version"))
                and seal["version"] == self.version and seal.get("sigil") == sigil):
            return False
        old = self.records.get(sigil)
        if old is not None and (old.settled or old.tid is not None or gen < old.gen):
            return False   # no new binding to make: what we hold is free to read (STATUS)
        auth = {k: req.get(k) for k in ("home", "lock", "salt", "unlock", "header")}
        if _too_big(auth, MAX_AUTH_BYTES) is not False or _too_big(seal, MAX_SEAL_BYTES) is not False:
            return False
        try:
            if transition_id(auth["header"]) != seal.get("tid"):
                return False
            key = digest("stampless-evidence", [auth, seal])
        except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
            return False
        if key in self._stampless_refused:
            return False   # it failed before and always will: a hash, not a verification
        client = self.stampless_client
        if client is not None and self.stampless_failures.admit(client):
            return False
        # Good standing is taken now and given back with the failure token: unless this request is refused.
        keep = 0
        if client is not None:
            self._stampless_stood = not self.stampless_standing.admit(client)
            keep = 0 if self._stampless_stood else STAMPLESS_CHECK_RESERVE
        if self.stampless_checks.admit("", keep=keep):
            self._stampless_refund()      # the shared budget is empty: no work is done for this client
            return False
        self._stampless_key = key
        # The seal before the authorisation: forging one costs nothing, and the first bad signatures end it,
        # while an authorisation can name many keys of the sender's own.
        if not quorum_signed(seal, quorum(len(members))):
            self._stampless_refuse_evidence()     # the client stays charged
            return False
        if not authorises(sigil, auth):
            self._stampless_refuse_evidence()
            raise Rejected("malformed request or lock not satisfied")
        if self.stampless.admit(""):
            self._stampless_refund()
            return False
        return True

    def _stampless_refund(self) -> None:
        if self.stampless_client is not None:
            self.stampless_failures.refund(self.stampless_client)
            if self._stampless_stood:
                self.stampless_standing.refund(self.stampless_client)
                self._stampless_stood = False

    def _stampless_refuse_evidence(self) -> None:
        """The evidence of the request being served does not verify: never verify it again. Only for checks
        that depend on the request and our version's charter alone, so the verdict cannot change."""
        if self._stampless_key is not None:
            self._stampless_refused[self._stampless_key] = None
            while len(self._stampless_refused) > STAMPLESS_REFUSED_KEPT:
                del self._stampless_refused[next(iter(self._stampless_refused))]

    def _spend(self, req: dict, burn: list, stampless: bool = False) -> dict:
        sigil = req.get("sigil")
        if req.get("home") != self.cid:
            raise Rejected("sigil does not live here")
        auth = {k: req.get(k) for k in ("home", "lock", "salt", "unlock", "header")}
        big = _too_big(auth, MAX_AUTH_BYTES)
        if big:
            raise Rejected("authorisation too large")
        bound = authorises(sigil, auth) if big is not None else None
        if bound is None:
            if stampless:
                self._stampless_refuse_evidence()
            raise Rejected("malformed request or lock not satisfied")
        gen, tid = bound
        # Time conditions are checked against our own clock: the quorum
        # that seals a time-locked spend therefore attests to the time.
        if not evaluate(auth["lock"], auth["unlock"], sigil, tid, int(self.clock())):
            raise Rejected("lock not satisfied now")

        old = self.records.get(sigil)
        if old is not None and old.settled:
            # Its transition is complete (SPEC §5.7): never a new vote, only the one we hold.
            if (old.gen, old.tid) == (gen, tid) and old.vote is not None:
                return old.vote
            if old.tid != tid:
                raise Conflict(old.vote)
            raise Rejected("sigil consumed: its transition is complete")
        rec = old.copy() if old is not None else Record()
        if gen < rec.gen:
            raise Rejected("stale generation")
        if gen > rec.gen:
            if rec.tid is not None:
                raise Rejected("bound at an earlier generation; release it first")
            rec.gen = gen  # we never voted at the skipped generations: abstaining is safe
        if rec.tid is None:
            # Never *newly* bind on an expired authorisation: once it has
            # expired, an owner can safely conclude a failed spend is dead. The one exception
            # (SPEC §5.1 step 4a): the request carries a valid seal of this very transition, so
            # the transition is complete at this input, no other can ever be sealed, and the
            # owner can never have concluded it dead.
            # Without a stamp (step 4b) the seal is required whether or not the authorisation expired.
            expired = int(self.clock()) > auth["unlock"]["expires"]
            if (expired or stampless) and not self._sealed_for(req, sigil, gen, tid):
                if stampless:
                    self._stampless_refuse_evidence()
                raise Rejected("missing or spent stamp" if stampless else "authorisation expired")
            # Each new binding is at a higher generation than the last (a release
            # moves past it), so this bounds the bindings one sigil can collect. It
            # reads our own counter, not the log: ADOPT evidence from a Byzantine
            # predecessor can hold junk entries, but cannot raise a generation
            # without the owner's signature or a valid death proof.
            if gen >= MAX_GEN:
                raise Rejected("generation limit reached for this sigil")
            rec.tid, rec.header = tid, auth["header"]
            rec.log.append({"kind": "bind", "gen": gen, "auth": auth})
        if rec.tid != tid:
            raise Conflict(rec.vote)
        if rec.vote is None and rec.abstain:
            raise Rejected("this key already voted for another transition at this generation")
        if rec.vote is None:
            # The veto (SPEC §5.8): never a new vote for what a certificate we carry released.
            refuse, record = vetoed(sigil, rec.log, gen, tid, auth["unlock"]["expires"])
            if refuse and not self._sealed_for(req, sigil, gen, tid):
                raise Rejected("released by a certificate we hold")
            if record:
                rec.log.append({"kind": "bind", "gen": gen, "auth": auth})
            # Mirror before vote (SPEC §5.5): a version with a successor committee
            # never creates a vote that a committee quorum has not stored first, so
            # any succession inherits it. Nothing is persisted on refusal. Without
            # our own charter (a registry older than our store) we cannot tell
            # whether acks are needed, so we create no vote at all.
            if self.registry.charter(self.cid, self.version) is None:
                raise Rejected("own charter version unknown")
            committee = self.registry.committee(self.cid, self.version)
            if committee is not None and len(acked_by(req.get("mirror"), committee, self.cid, self.version,
                                                      sigil, gen, tid)) < quorum(len(committee)):
                raise Rejected("needs mirror acks from a quorum of the successor committee")
            rec.vote = self._vote(sigil, gen, tid)
            rec.votes.append(rec.vote)
        if rec != old:
            self._persist(self._rec(sigil, rec), *burn)  # durable before the vote leaves
            burn.clear()
            self.records[sigil] = rec
        return rec.vote

    # --------------------------------------------------------------- release

    def release(self, sigil: str, proof: dict) -> int:
        """Abandon the current binding if ``proof`` shows it can never be sealed.

        Returns the new generation. Releasing is what keeps an honest
        participant's parcel from being stuck when a counter-party in a
        multi-input transition equivocates on *their* input.

        A CONTESTED record drops each candidate that ``proof`` kills. It is
        released once none is left, and bound to the last one left if that is
        the top of its evidence (what ADOPT does when it has the release).
        """
        if self.cid is None or self.frozen:
            raise Rejected("witness not active")
        rec = self.records.get(sigil)
        if rec is None or rec.tid is None:
            raise Rejected("nothing to release")
        if rec.settled:
            raise Rejected("sigil consumed: its transition is complete")
        big = _too_big(proof, MAX_PROOF_BYTES)
        if big is not False:
            raise Rejected("death proof too large" if big else "invalid death proof")
        if rec.tid == CONTESTED:
            return self._release_contested(sigil, rec, proof)
        if not proves_dead(rec.header, rec.tid, proof, self.registry):
            raise Rejected("invalid death proof")
        rec = rec.copy()
        rec.log.append({"kind": "release", "gen": rec.gen, "tid": rec.tid, "header": rec.header, "proof": proof})
        rec.gen += 1
        rec.tid = rec.header = rec.vote = None
        rec.abstain = False
        self._persist(self._rec(sigil, rec))
        self.records[sigil] = rec
        return rec.gen

    def _release_contested(self, sigil: str, rec: Record, proof: dict) -> int:
        killed = [c for c in rec.candidates if proves_dead(c[2], c[1], proof, self.registry)]
        sealed = self._sealed_candidate(sigil, rec, proof, killed)
        if not killed and sealed is None:
            raise Rejected("invalid death proof")
        rec = rec.copy()
        for g, t, h in killed:
            rec.log.append({"kind": "release", "gen": g, "tid": t, "header": h, "proof": proof})
        rec.candidates = [c for c in rec.candidates if c not in killed]
        # We never vote while contested, so the generation can rise as each
        # candidate dies; once none is left we sit past all of them, unbound.
        rec.gen = max([rec.gen] + [g + 1 for g, _, _ in killed])
        if sealed is not None:
            # The one candidate left is sealed at its generation (by any version
            # of our home), so no other tid can ever be sealed there (SPEC §8
            # Lemma 1): bind to it. Voting it again creates no second seal.
            g, t, h = sealed
            rec.log.append({"kind": "seal", "gen": g, "tid": t, "seal": proof["seal"]})
            rec.gen, rec.tid, rec.header, rec.candidates = g, t, h, []
            rec.abstain = any(v["gen"] == g and v["tid"] != t for v in rec.votes)
        elif not (self._bind_lone(rec) or self._bind_survivor(sigil, rec)) and not rec.candidates:
            rec.tid = None
            if rec.votes:  # a re-used key skips every generation it voted at (abstention)
                rec.gen = max(rec.gen, max(v["gen"] for v in rec.votes) + 1)
        self._persist(self._rec(sigil, rec))
        self.records[sigil] = rec
        return rec.gen

    @classmethod
    def _bind_lone(cls, rec: Record) -> bool:
        """Bind contested ``rec`` to its lone candidate, if it has one (SPEC §5.2).

        Exactly the record ADOPT makes when the evidence already holds the releases
        (SPEC §5.4), so a release that missed the handover leaves nothing stuck: the
        owner's later binding could be neither voted nor proven dead while contested.
        """
        lone = cls._lone_candidate(rec)
        if lone is None:
            return False
        g, t, h = lone
        rec.gen, rec.tid, rec.header, rec.candidates = g, t, h, []
        rec.abstain = any(v["gen"] == g and v["tid"] != t for v in rec.votes)
        return True

    @staticmethod
    def _lone_candidate(rec: Record):
        """The one candidate left, if it is the top of the evidence (SPEC §5.4), else None.

        ``rec.gen`` is at least every kept binding's generation, and one past every dead
        one's, so ``rec.gen <= g`` says that every other binding was below ``g``. A dead
        sibling at ``g`` or above leaves the record contested: it may have been sealed there.
        ADOPT leaves one candidate contested only for such a binding or for an own vote above
        ``g``, and stores both, so no record it left contested on purpose passes here.
        """
        if len(rec.candidates) != 1:
            return None
        g = rec.candidates[0][0]
        return rec.candidates[0] if rec.gen <= g and all(v["gen"] <= g for v in rec.votes) else None

    def _bind_survivor(self, sigil: str, rec: Record) -> bool:
        """``_bind_lone`` for what only the record's log shows: bind contested ``rec`` to ``_lone_survivor``."""
        lone = self._lone_survivor(sigil, rec)
        if lone is None:
            return False
        g, t, h = lone
        rec.gen, rec.tid, rec.header, rec.candidates = g, t, h, []
        rec.abstain = any(v["gen"] == g and v["tid"] != t for v in rec.votes)
        return True

    def _lone_survivor(self, sigil: str, rec: Record):
        """The one live binding of a contested record, if ADOPT would have inherited it.

        As ADOPT's ``lone`` rule (SPEC §5.4) on the record's own evidence: exactly one binding
        is alive, every other one (dead or alive) is at a lower generation (at most as high if
        a verified seal settles its generation), and our own votes are not above it.
        """
        if len(rec.candidates) != 1:
            return None
        ev = classify_evidence(sigil, rec.log, self.cid, self.registry, below=self.version)
        alive = {(g, t): h for (g, t), h in ev.binds.items() if t not in ev.dead}
        if list(alive) != [(rec.candidates[0][0], rec.candidates[0][1])]:
            return None
        (g, t), h = next(iter(alive.items()))
        others = [g2 for (g2, t2) in ev.binds if (g2, t2) != (g, t)]
        top = all(g2 <= g for g2 in others) if (g, t) in ev.sealed else all(g2 < g for g2 in others)
        if not top or any(v["gen"] > g for v in rec.votes):
            return None
        return g, t, h

    def _sealed_candidate(self, sigil: str, rec: Record, proof: dict, killed: list):
        """The candidate ``proof`` shows sealed, if it would be the only one left.

        Only when nothing at a higher generation has been passed over
        (``gen <= g + 1`` once the killed candidates are counted): binding
        back to ``g`` must not re-open a generation another candidate held.
        """
        try:
            if proof.get("kind") != "seal":
                return None
            seal = proof["seal"]
            left = [c for c in rec.candidates if c not in killed]
            if len(left) != 1:
                return None
            g, t, h = left[0]
            top = max([rec.gen] + [kg + 1 for kg, _, _ in killed])
            ok = (seal["sigil"] == sigil and seal["gen"] == g and seal["tid"] == t
                  and seal["constellation"] == self.cid and top <= g + 1
                  and all(v["gen"] <= g for v in rec.votes)  # never step back below our own votes
                  and verify_seal(seal, self.registry))
            return left[0] if ok else None
        except (KeyError, TypeError, AttributeError):
            return None

    # ------------------------------------------------------- release by expiry

    def unheld(self, req: dict) -> dict:
        """Our statement for a release certificate (SPEC §5.8): the request's authorisation has expired by our
        clock, we hold no candidate or vote of its transition, and our log never held a binding of it (held
        or since released, ``ever_bound``). A frozen witness signs it only for a request that says
        ``retired_ok`` (it never votes in this version again); it stores no certificate, since its snapshot
        may already be handed over, so a certificate it does not hold never becomes final (``expire``,
        ``receipt``)."""
        if self.cid is None or (self.frozen and not _retired_ok(req)):
            raise Rejected("witness not active")
        sigil, gen, tid, expires = release_request(req, self.cid, self.version, self.clock)
        rec = self.records.get(sigil)
        if rec is not None and ((rec.gen, rec.tid) == (gen, tid)
                                or any((c[0], c[1]) == (gen, tid) for c in rec.candidates)
                                or any((v["gen"], v["tid"]) == (gen, tid) for v in rec.votes)
                                or ever_bound(sigil, rec.log, gen, tid)):
            raise Rejected("this witness holds the binding")
        body = release_payload(self.cid, self.version, sigil, gen, tid, expires)
        return {"witness": self.pk, "sig": self.kp.sign(RELEASE_WITNESS, body)}

    def expire(self, sigil: str, cert: dict) -> bool:
        """Keep a release certificate (bare or final) of our version in ``sigil``'s log, so every handover
        carries it."""
        if self.cid is None or self.frozen:
            raise Rejected("witness not active")
        big = _too_big(cert, MAX_CERT_BYTES)
        if big is not False:
            raise Rejected("release certificate too large" if big else "invalid release certificate")
        key = release_cert_key(sigil, cert, self.cid, self.registry) if isinstance(sigil, str) else None
        if key is None or cert["version"] != self.version:
            raise Rejected("invalid release certificate")
        old = self.records.get(sigil)
        if old is not None and covered(old.log, *key, cert.get("stored") is True, self.version):
            return True
        rec = old.copy() if old is not None else Record()
        rec.log = with_certificate(rec.log, cert, *key)
        self._persist(self._rec(sigil, rec))   # durable before the holder forgets its pledge
        self.records[sigil] = rec
        return True

    def receipt(self, sigil: str, cert: dict) -> dict:
        """Store a bare release certificate and sign that we did (SPEC §5.8): one signature of a final one.

        No receipt for a binding our log ever held (``ever_bound``), as no UNHELD: the certificate is stored
        and vetoes, but it does not become final through us. Its statements may be an older build's."""
        if not isinstance(cert, dict) or "stored" in cert:
            raise Rejected("invalid release certificate")
        self.expire(sigil, cert)
        if ever_bound(sigil, self.records[sigil].log, cert["gen"], cert["tid"]):
            raise Rejected("this witness holds the binding")
        body = release_payload(self.cid, self.version, sigil, cert["gen"], cert["tid"], cert["expires"])
        return {"witness": self.pk, "sig": self.kp.sign(STORED_WITNESS, body)}

    # ------------------------------------------------------------ settlement

    def settle(self, cert) -> dict:
        """SETTLE (SPEC §5.7): ``cert`` shows a transition complete; settle our bindings to it.

        SETTLE never changes a binding. An input that lives here is settled only if we
        already hold it bound to exactly the certificate's transition at the
        certificate's generation (not contested, not released, not settled): from then
        on we never vote on that sigil again (except to hand back the vote we hold) and
        never release it. Every seal must come from the CURRENT charter version of its
        home as our registry knows it: retired keys (of our home or another) cannot make
        a transition look complete, so an honest owner's kill-switch recovery stays
        possible. The log is kept for the next handover until a checkpoint covers it.
        """
        if self.cid is None or self.frozen:
            raise Rejected("witness not active")
        big = _too_big(cert, MAX_SETTLE_BYTES)
        if big is not False:
            raise Rejected("settlement too large" if big else "invalid settlement certificate")
        parsed = parse_settlement(cert)
        if parsed is None:
            raise Rejected("invalid settlement certificate")
        tid, inputs = parsed
        mine = [(s, g) for s, g, home, _seal in inputs if home == self.cid]
        if not mine:
            raise Rejected("no input of this transition lives here")
        held = [(s, g) for s, g in mine if (r := self.records.get(s)) is not None and (r.gen, r.tid) == (g, tid)]
        if not held:
            raise Rejected("this witness holds no binding of this transition")
        for _s, _g, home, seal in inputs:
            cur = self.registry.latest(home)
            if cur is None or type(seal.get("version")) is not int or seal["version"] != cur["version"]:
                raise Rejected("a seal is not from its home's current charter version")
        if verify_settlement(cert, self.registry) is None:
            raise Rejected("invalid settlement certificate")
        changed = {}
        for s, g in held:
            rec = self.records[s]
            if rec.settled:
                continue
            rec = rec.copy()
            rec.settled = SETTLED
            changed[s] = rec
        if changed:
            self._persist(*self._format_entry(), *(self._rec(s, r) for s, r in changed.items()))
            self.records.update(changed)
        return {"settled": sorted(s for s, g in held)}

    def settled_records(self) -> dict:
        """SETTLED (SPEC §5.7): our settled and checkpointed records as ``[sigil, gen, tid]``."""
        out = {"settled": [], "checkpointed": []}
        for s in sorted(self.records):
            r = self.records[s]
            if r.settled == SETTLED:
                out["settled"].append([s, r.gen, r.tid])
            elif r.settled == CHECKPOINTED:
                out["checkpointed"].append([s, r.gen, r.tid])
        return out

    def _checkpoint_for(self, body: dict, entries) -> dict:
        """The checkpoint set ``entries`` of charter ``body`` as ``{sigil: (gen, tid)}``.

        Raises Rejected unless it matches the body's ``checkpoint`` hash (a body
        without one has the empty set).
        """
        ck = body.get("checkpoint")
        if ck is None:
            if entries not in (None, []):
                raise Rejected("this charter carries no checkpoint")
            return {}
        if not valid_checkpoint_set(entries) or checkpoint_hash(entries) != ck:
            raise Rejected("checkpoint set does not match the charter")
        return {e[0]: (e[1], e[2]) for e in entries}

    # ----------------------------------------------------------------- query

    def status(self, sigil: str, gen: int | None = None) -> dict:
        """``{gen, tid, votes}`` (SPEC §5.3); with ``gen``, also ``auths``: the owner authorisations
        behind what is reported at that generation (``status_auths``)."""
        rec = self.records.get(sigil)  # an unhashable sigil is a bad request, first
        if gen is not None and not (_is_int(gen) and 0 <= gen < MAX_GEN_VALUE):
            raise TypeError("gen must be an integer below 2**62")
        # A witness that has not joined (awaiting ADOPT) knows nothing yet: "unbound" from it
        # would read as an answer from a current member (SPEC §4 rule 3), so it answers nothing.
        if self.cid is None:
            raise Rejected("witness not active")
        # Our version and whether we froze for a successor travel with every answer: a
        # wallet whose view of the home is behind must not read "unbound" from a version
        # that handed over as the absence of a binding at its successor (SPEC §4 rule 3).
        out = ({"gen": 0, "tid": None, "votes": []} if rec is None
               else {"gen": rec.gen, "tid": rec.tid, "votes": [minimal_vote(v) for v in rec.votes]})
        out.update(version=self.version, frozen=self.frozen)
        if gen is not None:
            out["auths"] = [] if rec is None else status_auths(sigil, rec, gen)
        return out

    def membership(self) -> tuple[str | None, int | None]:
        """The charter version we are a member of, ``(cid, version)``; ``(None, None)`` before JOIN or ADOPT.
        A holder asks before it frees a pledge (SPEC §4 rule 3)."""
        return self.cid, self.version

    def retired(self) -> bool:
        """Has this witness frozen for a successor? A frozen witness never votes again, and its
        version is being replaced: a holder that is about to free a pledge asks (SPEC §4 rule 3)."""
        return self.frozen

    def sell_stamp(self, blinded: int) -> int:
        if self.stamps is None:
            raise Rejected("this witness does not sell stamps")
        return self.stamps.sign_blinded(blinded)

    def heartbeat(self, challenge) -> dict:
        """Show a standby member that this witness is alive and voting (SPEC §5.5).

        Only an active, unfrozen witness answers: a frozen one will never vote again.
        The challenge is the standby member's own fresh string, so an answer cannot
        be replayed later to fake liveness.
        """
        if self.cid is None or self.frozen:
            raise Rejected("witness not active")
        if not isinstance(challenge, str) or not 0 < len(challenge) <= 128:
            raise Rejected("challenge must be a string of 1 to 128 characters")
        h = {"constellation": self.cid, "version": self.version, "witness": self.pk, "challenge": challenge}
        h["sig"] = self.kp.sign("heartbeat", heartbeat_payload(h))
        return h

    # -------------------------------------------------------------- rotation

    def freeze(self, next_charter: dict, checkpoint: list | None = None) -> tuple[str, dict]:
        """Stop voting forever and hand over evidence for the next charter.

        Returns our signature on the next charter and our evidence log. If the
        charter carries a checkpoint, ``checkpoint`` is its set: we freeze only if
        every entry matches a record we hold settled and every record we hold
        checkpointed is in it (SPEC §5.7), and the snapshot omits those sigils.
        """
        if self.cid is None:
            raise Rejected("witness not active")
        cur = self.registry.charter(self.cid, self.version)
        if next_charter["prev"] != charter_hash(cur):  # not an object, or no prev: bad_request
            raise Rejected("charter does not extend ours")
        # Freezing is irreversible, so only for a body that can become a valid version v+1:
        # the same name, the next version, a well-formed witness list and successor clause
        # (charter_body applies the size and uniqueness rules) and a charter within the cap.
        try:
            well_formed = (next_charter == charter_body(next_charter["name"], next_charter["version"],
                                                        next_charter["witnesses"], next_charter["prev"],
                                                        next_charter.get("successor"), next_charter.get("checkpoint"),
                                                        next_charter.get("evidence"))
                           and all(isinstance(k, str) for k in next_charter["witnesses"])
                           and len(canonical({"body": next_charter, "sigs": {}})) <= MAX_CHARTER_BYTES)
        except (KeyError, TypeError, ValueError, AttributeError):
            well_formed = False
        if (not well_formed or next_charter["name"] != cur["name"] or not isinstance(next_charter["version"], int)
                or isinstance(next_charter["version"], bool) or next_charter["version"] != self.version + 1):
            raise Rejected("not a valid next version of our charter")
        ck = self._checkpoint_for(next_charter, checkpoint)
        for s, (g, t) in ck.items():
            r = self.records.get(s)
            if r is None or not r.settled or (r.gen, r.tid) != (g, t):
                raise Rejected("checkpoint names a binding this witness does not hold settled")
        if any(r.settled == CHECKPOINTED and s not in ck for s, r in self.records.items()):
            # The extension rule: a checkpointed record has no log to hand over.
            raise Rejected("checkpoint drops a sigil of our own checkpoint")
        # We sign exactly one successor: signing two lets a quorum of honest
        # witnesses certify two conflicting version v+1 charters (a fork).
        h = charter_hash(next_charter)
        if self.frozen and self.frozen_for != h:
            raise Rejected("already frozen for a different successor charter")
        if not self.frozen:
            self._persist(("frozen", "", h))
            self.frozen, self.frozen_for = True, h
        # Our signed votes travel with the evidence so that, if our key is
        # re-used in the next charter, we never vote a different transition
        # at a (sigil, generation) where we already voted.
        snapshot = {s: list(r.log) + [{"kind": "vote", "vote": v} for v in r.votes]
                    for s, r in self.records.items() if s not in ck}
        if self.pk in next_charter["witnesses"]:
            # A re-used key keeps its own vote for a checkpointed binding (STATUS still shows it).
            for s in ck:
                r = self.records[s]
                mine = [{"kind": "vote", "vote": v} for v in r.votes if (v["gen"], v["tid"]) == (r.gen, r.tid)]
                if mine:
                    snapshot[s] = mine
        return sign_charter(self.kp, next_charter), snapshot

    def handover_size(self, checkpoint: list | None = None) -> dict:
        """HANDOVER_SIZE: what FREEZE would hand over, leaving out ``checkpoint``'s sigils, without freezing
        (WIRE.md): ``{sigils, bytes, vote_bytes, retired}``. Sizes are of canonical encodings."""
        if self.cid is None:
            raise Rejected("witness not active")
        logs = ((s, list(r.log) + [{"kind": "vote", "vote": v} for v in r.votes]) for s, r in self.records.items())
        return dict(handover_size(logs, checkpoint, self.cid), retired=self.frozen)

    def _inherit(self, sigil: str, log: list, seen: set, cid: str, version: int) -> "Record | None":
        """The record ADOPT makes of the (deduplicated) evidence ``log`` of ``sigil``, or None for none.
        ``seen`` holds the encodings of ``log``."""
        prior = self.records.get(sigil)
        if prior is not None:   # a re-used key keeps the release certificates it stored itself
            have = seen
            log = log + [e for e in prior.log if e.get("kind") == "expired" and _encoding(e) not in have]
        ev = classify_evidence(sigil, log, cid, self.registry, voter=self.pk, below=version)
        own = {(v["gen"], v["tid"]): v for v in (prior.votes if prior else [])}  # votes our key cast
        for v in ev.votes:
            own[(v["gen"], v["tid"])] = v
        binds, dead, sealed = ev.binds, ev.dead, ev.sealed
        if not ev.log and not own and prior is None:
            return None  # nothing verifiable bears on this sigil: no record (no padding carried)
        floor = 0                       # lowest generation still usable
        for (g, t) in binds:
            floor = max(floor, g + 1 if t in dead else g)
        # A death proof is a timeless fact about a transition, so it
        # retires that binding wherever it was reported.
        alive = {(g, t): h for (g, t), h in binds.items() if t not in dead}
        rec = Record(gen=floor, log=compact_evidence(sigil, ev.log, dead),
                     votes=[minimal_vote(v) for v in own.values()])
        lone = False
        if len(alive) == 1:
            (g, t), = alive
            others = [g2 for (g2, t2) in binds if (g2, t2) != (g, t)]
            top = all(g2 <= g for g2 in others) if (g, t) in sealed else all(g2 < g for g2 in others)
            lone = top and all(og <= g for og, _ in own)
        if lone:
            ((g, t), h), = alive.items()
            rec.gen, rec.tid, rec.header = g, t, h
            # Inheriting a binding never makes our key sign a second tid at g.
            rec.abstain = any(og == g and ot != t for og, ot in own)
        elif not alive and own:
            rec.gen = max(floor, max(og for og, _ in own) + 1)  # skipping our own gens is abstention
        elif alive:
            # Contested: never vote; released once every candidate is proven dead.
            rec.tid = CONTESTED
            rec.candidates = [[g, t, h] for (g, t), h in sorted(alive.items(), key=lambda kv: kv[0])]
        return rec

    def adopt(self, cid: str, version: int, snapshots: list, checkpoint: list | None = None) -> None:
        """Join a new charter version, inheriting predecessors' bindings.

        If the new charter carries a checkpoint, ``checkpoint`` must be its set
        (SPEC §5.7): each entry becomes a checkpointed record, with no log, and
        whatever the snapshots say about those sigils is ignored.

        Only verifiable evidence is accepted: bindings must carry a valid
        owner authorisation and releases a valid death proof, so a lying
        predecessor can omit evidence (covered by the union) but never
        invent it. Snapshots arrive from untrusted predecessors (over the
        wire, ``/v0/adopt``), so malformed parts are skipped like any other
        unverifiable evidence: a snapshot that is not an object, a log that
        is not a list, and log entries that are not objects.

        The new record's log keeps only the evidence that verified and bears
        on a binding: bind entries with a valid authorisation, and release and
        seal entries that verify for a transaction bound in this evidence,
        each meaning once and in bounded form (``compact_evidence``).
        Everything else (junk, other keys' votes, releases of transactions
        nobody bound) is dropped, so a Byzantine predecessor cannot pad a
        sigil's log for every later version.
        """
        self._check_member(cid, version)
        ck = self._checkpoint_for(self.registry.charter(cid, version), checkpoint)
        records: dict[str, Record] = {}
        checkpointed: dict[str, list] = {}  # the evidence of the checkpoint's own sigils
        # The evidence is a set (``union_into``): honest predecessors hand over the same entries, and
        # without dropping repeats each rotation would multiply a sigil's log by the number of signers.
        # A paged hand-over comes a page at a time; every sigil is whole in one group.
        for evidence, seen in union_groups(snapshots):
            for sigil, log in evidence.items():
                if sigil in ck:
                    checkpointed[sigil] = log
                    continue
                record = self._inherit(sigil, log, seen[sigil], cid, version)
                if record is not None:
                    records[sigil] = record
        inherited, records = records, {}
        for sigil, (g, t) in ck.items():
            # Our own vote for exactly this binding, if our key cast one (a re-used key).
            prior = self.records.get(sigil)
            mine = [v for v in (prior.votes if prior else []) if v["gen"] == g and v["tid"] == t]
            for e in checkpointed.get(sigil, []):
                v = e.get("vote") if e.get("kind") == "vote" else None
                try:
                    if (not mine and v["witness"] == self.pk and v["sigil"] == sigil and v["constellation"] == cid
                            and v["gen"] == g and v["tid"] == t and verify_vote(v)):
                        mine = [v]
                except (KeyError, TypeError):
                    pass
            mine = [minimal_vote(v) for v in mine[:1]]
            records[sigil] = Record(gen=g, tid=t, vote=mine[0] if mine else None, votes=mine,
                                    settled=CHECKPOINTED)
        records.update(inherited)
        # Membership and inherited records land in one atomic batch: a crash
        # must never leave us active but missing a binding. The charter chains we
        # know (our new version's among them) land with it: a restart from an older
        # registry file must still know the version we are a member of.
        saved = dict(self._charters_saved)
        charters = []
        if self.store is not None and cid in self._charters_keep:
            charters = [("charter", cid, self.registry.chain(cid))]  # always our own chain
            saved[cid] = len(charters[0][2])
        self._persist(*charters, ("member", "", [cid, version]), *(self._format_entry() if ck else []),
                      *(self._rec(s, r) for s, r in records.items()))
        self._charters_saved = saved
        self.cid, self.version = cid, version
        self.records.update(records)
