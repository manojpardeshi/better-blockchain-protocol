"""Successor committees: standby members who mirror a charter version and succeed it.

A charter may name a successor committee (SPEC §3.7, §5.5). Its members are
*standby members*: while the version lives they store every binding a client
asks them to (MIRROR) and answer with a signed *mirror ack*; a witness of the
version creates a vote only with acks from a quorum of the committee (SPEC
§5.1). When the version is to be replaced -- cooperatively, because its members
froze and signed the next charter, or after a dead-man period of silence -- a
standby member signs the next charter and *fences*: it never stores anything
for that version again. The new version's members ADOPT from the signing
standby members' mirror logs, so they inherit every binding behind every vote
the old version ever cast, even if that version was only partitioned and comes
back.

Safety against a second seal needs no clock: the dead-man period only decides when
an honest standby member is willing to sign without the version's cooperation. One
clock check is there for the owner: a standby member stores a new binding only while
its authorisation is live, or on a seal of it (``mirror_bind``), so a payment the
owner released as failed does not come back.

With a ``store`` every state change is durable before the member answers, and a
restarted member reloads it. A restart also starts a new observation window, so a
member never declares a version dead because of heartbeats it missed while down.

What one client can make a member store is bounded like a witness's records
(SPEC §5.1, §5.2, §5.5): MIRROR takes an authorisation of at most 32 KiB, only
below generation 16, and at most ``MAX_MIRROR_TIDS`` transitions per sigil and
generation; a release entry needs a death proof of at most 128 KiB for a binding
the member holds. Each refusal only withholds an ack (no ack, no vote), which
costs liveness and never safety. The handover of STANDBY, like ADOPT, keeps every
verifiable entry it is given, each meaning once and in bounded form (``compact_evidence``),
and drops the rest.
"""

import json
import secrets

from .charter import (MAX_CHARTER_BYTES, Registry, charter_body, charter_hash, checkpoint_hash, quorum, sign_charter,
                      signers, valid_checkpoint_set)
from .crypto import KeyPair
from .encoding import canonical
from .model import ack_payload, release_payload, transition_id
from .proofs import RELEASE_STANDBY, STORED_STANDBY, proves_dead, release_cert_key, verify_heartbeat
from .store import WitnessStore, charter_entries, restore_charters
from .witness import (MAX_AUTH_BYTES, MAX_CERT_BYTES, MAX_GEN, MAX_GEN_VALUE, MAX_PROOF_BYTES, MAX_STATUS_AUTHS,
                      MAX_STATUS_SCAN, Rejected, _bind_key, _encoding, _too_big, authorises, classify_evidence,
                      compact_evidence, covered, handover_size, release_request, seals_binding, reply_auths, vetoed,
                      with_certificate, FEATURES, _retired_ok)

# Distinct transitions a member mirrors per (sigil, generation). An honest owner binds
# one transition per generation, and re-pledges another only after the first expired
# unbound (SPEC §4 rule 3); only the owner can authorise its sigil, so the cap only
# ever limits an owner flooding its own sigil.
MAX_MIRROR_TIDS = 4


class StandbyStore(WitnessStore):
    """A standby member's durable state, in the witness store's append-only log.

    Kinds: ``pk``; ``init`` (the ``init-store`` marker, see ``store``); ``standby`` (``{constellation, version, since}``); ``fenced``
    (``{constellation, version, charter}``: the successor it signed); ``mirror``
    (key ``"<version>|<sigil>"``, value the mirror log of that sigil); ``checkpoint``
    (key ``"<version>"``, value that version's checkpoint set, SPEC §5.7); ``charter``
    (as ``WitnessStore``: a charter chain learned by gossip or STANDBY).
    """

    def load(self) -> dict:
        state = {"pk": None, "standby": None, "fenced": None, "mirror": {}, "checkpoint": {}, "charters": {},
                 "init": None}
        for kind, key, value in self.db.execute("SELECT kind, key, value FROM log ORDER BY seq"):
            v = json.loads(value)
            if kind == "mirror":
                state["mirror"][key] = v
            elif kind == "checkpoint":
                state["checkpoint"][key] = v
            elif kind == "charter":
                state["charters"][key] = v
            elif kind in ("pk", "standby", "fenced", "init"):
                state[kind] = v
        return state


def _members_snapshot_union(snapshots) -> dict:
    """The union of snapshot logs, as ADOPT reads it: malformed parts are skipped, and
    each distinct entry (by ``enc``) is kept once, in the order first seen. Honest
    predecessors hand over the same entries, so keeping repeats would multiply a
    sigil's log by the number of signers at every handover."""
    out: dict[str, list] = {}
    seen: dict[str, set] = {}
    for snap in snapshots:
        if not isinstance(snap, dict):
            continue
        for sigil, log in snap.items():
            if not (isinstance(sigil, str) and isinstance(log, list)):
                continue
            kept, have = out.setdefault(sigil, []), seen.setdefault(sigil, set())
            for e in log:
                if isinstance(e, dict):
                    k = _encoding(e)
                    if k not in have:
                        have.add(k)
                        kept.append(e)
    return out


def merge_snapshots(snapshots: list) -> dict:
    """One snapshot that ADOPT and STANDBY read exactly as they read ``snapshots``: per sigil each distinct
    entry once, in the order first seen. Honest predecessors hand over the same ``bind`` entries, so the
    hand-over body of a rotation is this much smaller. It is the union both already take first, so sending
    it changes nothing an adopter ends up with (``tests/test_handover_size.py``)."""
    return _members_snapshot_union(snapshots)


def _bindings(mirror: dict) -> set:
    """The ``(sigil, gen, tid)`` of every bind entry of a mirror log that verifies."""
    out = set()
    for sigil, log in mirror.items():
        for e in log:
            if isinstance(e, dict) and e.get("kind") == "bind":
                b = authorises(sigil, e.get("auth", {}))
                if b is not None:
                    out.add((sigil, *b))
    return out


def _consumes(header: dict, sigil: str, gen: int) -> bool:
    """Does the header name the input ``[sigil, gen]``, with an integer generation on both sides?"""
    return any(isinstance(i, list) and len(i) == 2 and i[0] == sigil and _is_int(i[1]) and i[1] == gen
               for i in header["inputs"])


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


class Standby:
    """One member of a successor committee, standing by for one charter version at a time."""

    features = FEATURES
    def __init__(self, kp: KeyPair, registry: Registry, clock, *, store: StandbyStore | None = None):
        self.kp = kp
        self.pk = kp.pk
        self.registry = registry
        self.clock = clock
        self.cid: str | None = None
        self.version: int | None = None
        self.mirror: dict[str, list] = {}      # sigil -> log entries (handover evidence + mirrored)
        self.mirrored: set[tuple] = set()      # (sigil, gen, tid) of every verified binding stored
        self._by_sigil: dict[str, set] = {}     # sigil -> {(gen, tid)} of self.mirrored
        self._tids: dict[tuple, int] = {}      # (sigil, gen) -> how many of them
        self.fenced_for: str | None = None     # hash of the one successor we signed
        self.heard: dict[str, int] = {}        # member pk -> when it last answered our challenge
        self.since: int | None = None          # start of our observation window
        self.checkpoint: list = []             # our version's checkpoint set (SPEC §5.7)
        self._charters_saved: dict[str, int] = {}  # cid -> chain length the store holds
        self._charters_keep = set(registry.ids())  # constellations the registry file names
        self.store = store
        if store is not None:
            self._restore()

    # ------------------------------------------------------------ durability

    def _restore(self) -> None:
        state = self.store.load()
        if state["pk"] is None:
            self.store.append([("pk", "", self.pk)])
        elif state["pk"] != self.pk:
            raise ValueError("store belongs to a different key")
        # Charter chains learned before the restart: the registry file may predate them.
        self._charters_saved = restore_charters(self.registry, state.get("charters", {}))
        sb = state["standby"]
        if sb is None:
            return
        self.cid, self.version = sb["constellation"], sb["version"]
        # A restart starts a new observation window (see the module docstring).
        self.since = max(sb["since"], int(self.clock()))
        prefix = f"{self.version}|"
        self.mirror = {k[len(prefix):]: v for k, v in state["mirror"].items() if k.startswith(prefix)}
        self.checkpoint = state.get("checkpoint", {}).get(str(self.version), [])
        self._set_mirrored(_bindings(self.mirror))
        f = state["fenced"]
        if isinstance(f, dict) and (f.get("constellation"), f.get("version")) == (self.cid, self.version):
            self.fenced_for = f["charter"]

    def _persist(self, *entries) -> None:
        if self.store is not None:
            self.store.append(list(entries))

    def remember_charters(self) -> None:
        """Persist every charter chain our registry learned that the store does not hold yet
        (as ``Witness.remember_charters``)."""
        if self.store is not None:
            saved = dict(self._charters_saved)
            entries = charter_entries(self.registry, saved, self._charters_keep)
            if entries:
                self._persist(*entries)
            self._charters_saved = saved

    def _set_mirrored(self, binds: set) -> None:
        self.mirrored, self._tids, self._by_sigil = set(), {}, {}
        for b in binds:
            self._add_mirrored(*b)

    def _add_mirrored(self, sigil: str, gen: int, tid: str) -> None:
        if (sigil, gen, tid) not in self.mirrored:
            self.mirrored.add((sigil, gen, tid))
            self._tids[(sigil, gen)] = self._tids.get((sigil, gen), 0) + 1
            self._by_sigil.setdefault(sigil, set()).add((gen, tid))

    # ------------------------------------------------------------ standing by

    def _version_body(self, cid: str, version: int) -> dict:
        body = self.registry.charter(cid, version)
        succ = None if body is None else body.get("successor")
        if succ is None or self.pk not in succ["committee"]:
            raise ValueError("not a member of this version's successor committee")
        return body

    @staticmethod
    def _checkpoint_for(body: dict, entries) -> list:
        """``entries`` if it is the checkpoint set ``body`` commits to (empty without one)."""
        ck = body.get("checkpoint")
        if ck is None:
            if entries not in (None, []):
                raise Rejected("this charter carries no checkpoint")
            return []
        if not valid_checkpoint_set(entries) or checkpoint_hash(entries) != ck:
            raise Rejected("checkpoint set does not match the charter")
        return entries

    def enter(self, cid: str, version: int, snapshots: list, checkpoint: list | None = None) -> None:
        """STANDBY: stand by for ``(cid, version)`` with the evidence its members adopt.

        ``snapshots`` are the ones the version's members ADOPT (SPEC §5.4/§5.5): the
        freezing members' and previous committee's for a rotation, the signing
        standby members' for a succession, none for version 0. A member only moves
        forward, and acts for one version at a time.
        """
        if not isinstance(snapshots, list):
            raise ValueError("snapshots must be a list")
        if not _is_int(version):
            raise ValueError("version must be an integer")
        body = self._version_body(cid, version)
        ck = self._checkpoint_for(body, checkpoint)
        if self.cid is not None:
            if (self.cid, self.version) == (cid, version):
                return  # a retried STANDBY
            if self.cid != cid or not _is_int(version) or version <= self.version:
                raise Rejected("already standing by for another version")
        # Like ADOPT, the handover keeps every verifiable entry whatever its size (dropping
        # evidence could lose a sealed binding), and nothing else: junk a Byzantine
        # predecessor added would otherwise be handed on to every later committee.
        mirror = {}
        members = set(self.registry.charter(cid, version)["witnesses"])
        for sigil, log in _members_snapshot_union(snapshots).items():
            ev = classify_evidence(sigil, log, cid, self.registry, members=members, below=version)
            if ev.kept:
                mirror[sigil] = compact_evidence(sigil, ev.kept, ev.dead)
        since = int(self.clock())
        saved = dict(self._charters_saved)
        charters = []
        if self.store is not None and cid in self._charters_keep:
            charters = [("charter", cid, self.registry.chain(cid))]  # always our own chain
            saved[cid] = len(charters[0][2])
        self._persist(*charters, ("standby", "", {"constellation": cid, "version": version, "since": since}),
                      *([("checkpoint", str(version), ck)] if ck else []),
                      *(("mirror", f"{version}|{s}", log) for s, log in mirror.items()))
        self._charters_saved = saved
        self.cid, self.version, self.since, self.checkpoint = cid, version, since, ck
        self.mirror, self.fenced_for, self.heard = mirror, None, {}
        self._set_mirrored(_bindings(mirror))

    def _active(self) -> None:
        if self.cid is None:
            raise Rejected("not standing by")
        if self.fenced_for is not None:
            raise Rejected("fenced: this member signed a successor of the version")

    def mirror_bind(self, req: dict) -> dict:
        """MIRROR: store an owner-authorised binding and answer a signed mirror ack.

        ``req`` is a SPEND request (``sigil, header, home, lock, salt, unlock``)
        plus the ``version`` it is for, and optionally ``seal``. The ack attests that
        the binding is in our mirror log, durably, before it leaves.

        A binding we do not hold yet is stored only while its authorisation is live by
        our clock, or on a seal of exactly this binding by the version we stand by for
        (the evidence of SPEC §5.1 step 4a). Without this, anyone holding an expired
        authorisation that no one had seen could push it to us after its owner released
        the pledge (SPEC §4 rule 3), and a successor would adopt it and seal it. A
        binding we hold is acknowledged again whatever the time.
        """
        self._active()
        if not isinstance(req, dict):
            raise Rejected("malformed request")
        if req.get("home") != self.cid or not _is_int(req.get("version")) or req["version"] != self.version:
            raise Rejected("not standing by for this constellation version")
        sigil = req.get("sigil")
        auth = {k: req.get(k) for k in ("home", "lock", "salt", "unlock", "header")}
        big = _too_big(auth, MAX_AUTH_BYTES)
        if big:
            raise Rejected("authorisation too large")
        bound = authorises(sigil, auth) if big is not None else None
        if bound is None:
            raise Rejected("malformed request or lock not satisfied")
        gen, tid = bound
        if (sigil, gen, tid) not in self.mirrored:
            # A binding already stored is acknowledged again whatever these say: it costs nothing.
            if gen >= MAX_GEN:
                raise Rejected("generation limit reached for this sigil")
            if self._tids.get((sigil, gen), 0) >= MAX_MIRROR_TIDS:
                raise Rejected("too many transitions mirrored at this generation")
            # Never *newly* store one on an expired authorisation (as SPEND never newly binds, SPEC 5.1),
            # unless a seal shows it is sealed already: a successor inherits what we store, so a late MIRROR
            # would otherwise revive a pledge its owner released after expiry (SPEC 4 rule 3, issue #81).
            # The clock is read in the same critical section that stores (as every call is,
            # server.py), so a STATUS answered before never misses a binding stored after.
            if (int(self.clock()) > auth["unlock"]["expires"]
                    and not seals_binding(req.get("seal"), self.registry, self.cid, self.version, sigil, gen, tid)):
                raise Rejected("authorisation expired")
            self._veto(req, sigil, gen, tid, auth)
            log = self.mirror.get(sigil, []) + [{"kind": "bind", "gen": gen, "auth": auth}]
            self._persist(("mirror", f"{self.version}|{sigil}", log))  # durable before the ack leaves
            self.mirror[sigil] = log
            self._add_mirrored(sigil, gen, tid)
        elif self._veto(req, sigil, gen, tid, auth):
            log = self.mirror.get(sigil, []) + [{"kind": "bind", "gen": gen, "auth": auth}]
            self._persist(("mirror", f"{self.version}|{sigil}", log))
            self.mirror[sigil] = log
        a = {"constellation": self.cid, "version": self.version, "member": self.pk,
             "sigil": sigil, "gen": gen, "tid": tid}
        a["sig"] = self.kp.sign("mirror", ack_payload(a))
        return a

    def _veto(self, req: dict, sigil: str, gen: int, tid: str, auth: dict) -> bool:
        """The veto (SPEC §5.8): no ack for what a certificate in our mirror log released. True: this later
        authorisation of it must be stored before the ack, or a later hand-over could drop the binding the ack
        lets a member vote."""
        refuse, record = vetoed(sigil, self.mirror.get(sigil, []), gen, tid, auth["unlock"]["expires"])
        if refuse and not seals_binding(req.get("seal"), self.registry, self.cid, self.version, sigil, gen, tid):
            raise Rejected("released by a certificate we hold")
        return record

    def note_release(self, sigil: str, entry: dict) -> bool:
        """Store a release entry whose death proof verifies, for a binding we hold.

        Releases need no ack (they are not needed for safety); they let a successor
        see that a binding died instead of finding the record contested. Only a
        binding in our mirror log can die there: anyone can build headers that name
        a consumed input, so releases of other tids would be unbounded junk.
        """
        self._active()
        try:
            h, t, proof = entry["header"], entry["tid"], entry["proof"]
            ok = (isinstance(sigil, str) and entry.get("kind") == "release" and _is_int(entry.get("gen"))
                  and transition_id(h) == t and _consumes(h, sigil, entry["gen"])
                  and (sigil, entry["gen"], t) in self.mirrored)
            big = _too_big(proof, MAX_PROOF_BYTES) if ok else None
            if big:
                raise Rejected("death proof too large")
            ok = ok and big is False and proves_dead(h, t, proof, self.registry)
        except (KeyError, TypeError, AttributeError, ValueError):
            ok = False
        if not ok:
            raise Rejected("invalid release evidence")
        log = self.mirror.get(sigil, [])
        held = [e for e in log if e.get("kind") == "release" and e.get("tid") == t]
        if any(proves_dead(e["header"], t, e["proof"], self.registry) for e in held):
            return False
        # Releases kept from a handover that we could not verify give way to one that verifies.
        log = [e for e in log if not (e.get("kind") == "release" and e.get("tid") == t)]
        log = log + [{"kind": "release", "gen": entry["gen"], "tid": t, "header": h, "proof": proof}]
        self._persist(("mirror", f"{self.version}|{sigil}", log))
        self.mirror[sigil] = log
        return True

    # ------------------------------------------------------- release by expiry

    def unheld(self, req: dict) -> dict:
        """Our statement for a release certificate (SPEC §5.8): the authorisation has expired by our clock and
        our mirror log holds no binding of its transition. See ``Witness.unheld``: a fenced member signs it
        only for a request that says ``retired_ok``, and stores no certificate (``expire``)."""
        if self.cid is None or not _retired_ok(req):
            self._active()
        sigil, gen, tid, expires = release_request(req, self.cid, self.version, self.clock)
        if (sigil, gen, tid) in self.mirrored:
            raise Rejected("this member holds the binding")
        body = release_payload(self.cid, self.version, sigil, gen, tid, expires)
        return {"witness": self.pk, "sig": self.kp.sign(RELEASE_STANDBY, body)}

    def expire(self, sigil: str, cert: dict) -> bool:
        """Keep a release certificate of our version in ``sigil``'s mirror log (see ``Witness.expire``)."""
        self._active()
        big = _too_big(cert, MAX_CERT_BYTES)
        if big is not False:
            raise Rejected("release certificate too large" if big else "invalid release certificate")
        key = release_cert_key(sigil, cert, self.cid, self.registry) if isinstance(sigil, str) else None
        if key is None or cert["version"] != self.version:
            raise Rejected("invalid release certificate")
        log = self.mirror.get(sigil, [])
        if covered(log, *key, cert.get("stored") is True, self.version):
            return True
        log = with_certificate(log, cert, *key)
        self._persist(("mirror", f"{self.version}|{sigil}", log))
        self.mirror[sigil] = log
        return True

    def receipt(self, sigil: str, cert: dict) -> dict:
        """Store a bare release certificate and sign that we did (see ``Witness.receipt``)."""
        if not isinstance(cert, dict) or "stored" in cert:
            raise Rejected("invalid release certificate")
        self.expire(sigil, cert)
        if (sigil, cert["gen"], cert["tid"]) in self.mirrored:  # as ``Witness.receipt``
            raise Rejected("this member holds the binding")
        body = release_payload(self.cid, self.version, sigil, cert["gen"], cert["tid"], cert["expires"])
        return {"witness": self.pk, "sig": self.kp.sign(STORED_STANDBY, body)}

    # ------------------------------------------------------------ the dead man

    def observe(self, heartbeat, challenge: str) -> bool:
        """Record a member's answer to our ``challenge``; True if it counted."""
        try:
            body = self.registry.charter(self.cid, self.version)
            ok = (isinstance(heartbeat, dict) and heartbeat["constellation"] == self.cid
                  and _is_int(heartbeat["version"]) and heartbeat["version"] == self.version
                  and heartbeat["challenge"] == challenge
                  and heartbeat["witness"] in body["witnesses"] and verify_heartbeat(heartbeat))
        except (KeyError, TypeError):
            ok = False
        if ok:
            self.heard[heartbeat["witness"]] = int(self.clock())
        return ok

    def probe(self, witnesses) -> int:
        """Challenge each of ``witnesses`` (objects with ``heartbeat``); count valid answers."""
        if self.cid is None:
            return 0
        n = 0
        for w in witnesses:
            challenge = secrets.token_hex(16)
            try:
                hb = w.heartbeat(challenge)
            except Rejected:
                continue
            n += self.observe(hb, challenge)
        return n

    def dead(self) -> bool:
        """The dead-man condition (SPEC §5.5): for the last ``dead_man`` seconds we have
        stood by, fewer than a quorum of the version's members have answered."""
        if self.cid is None:
            return False
        body = self.registry.charter(self.cid, self.version)
        if body is None:  # a registry older than our store: never declare it dead
            return False
        d = body["successor"]["dead_man"]
        now = int(self.clock())
        alive = {pk for pk, t in self.heard.items() if now - t <= d}
        return now - self.since >= d and len(alive) < quorum(len(body["witnesses"]))

    def succeed(self, next_charter: dict, sigs: dict | None = None,
                checkpoint: list | None = None) -> tuple[str, dict]:
        """SUCCEED: sign the next charter version and fence; returns (signature, snapshot).

        Signs only a well-formed successor of the version we stand by for, at most
        one, and only cooperatively (``sigs`` holds a quorum of the version's members'
        signatures on it) or once the dead-man condition holds. Asked again for the
        same successor, answers the same.
        """
        if self.cid is None:
            raise Rejected("not standing by")
        cur = self.registry.charter(self.cid, self.version)
        if cur is None:
            raise Rejected("own charter version unknown")
        try:
            well_formed = (next_charter == charter_body(next_charter["name"], next_charter["version"],
                                                        next_charter["witnesses"], next_charter["prev"],
                                                        next_charter.get("successor"), next_charter.get("checkpoint"),
                                                        next_charter.get("evidence"))
                           and all(isinstance(k, str) for k in next_charter["witnesses"]))
        except (KeyError, TypeError, ValueError, AttributeError):
            well_formed = False
        if not well_formed:
            raise ValueError("malformed charter body")
        if len(canonical({"body": next_charter, "sigs": {}})) > MAX_CHARTER_BYTES:
            # Never valid (SPEC §3.7): fencing for it would leave us unable to sign any successor.
            raise Rejected("charter too large")
        if (next_charter["prev"] != charter_hash(cur) or not _is_int(next_charter["version"])
                or next_charter["version"] != self.version + 1):
            raise Rejected("charter does not extend the version we stand by for")
        ck = self._checkpoint_for(next_charter, checkpoint)
        mine, nxt = {e[0]: tuple(e) for e in self.checkpoint}, {e[0]: tuple(e) for e in ck}
        if any(nxt.get(s) != e for s, e in mine.items()):
            # The extension rule (SPEC §5.7): a sigil of our checkpoint has no log here.
            raise Rejected("checkpoint drops a sigil of our version's checkpoint")
        h = charter_hash(next_charter)
        if self.fenced_for is not None:
            if self.fenced_for != h:
                raise Rejected("already signed a different successor")
        else:
            sigs = sigs if isinstance(sigs, dict) else {}
            ws = cur["witnesses"]
            cooperative = len(signers(next_charter, sigs, ws)) >= quorum(len(ws))
            if not cooperative and not self.dead():
                raise Rejected("the version is alive: no quorum of its members asked, "
                               "and the dead-man period has not passed")
            if not cooperative and len(nxt) != len(mine):
                # Alone, the committee cannot check settlements: only the version's checkpoint.
                raise Rejected("a dead-man successor carries exactly the version's checkpoint")
            self._persist(("fenced", "", {"constellation": self.cid, "version": self.version, "charter": h}))
            self.fenced_for = h
        snap = {s: log for s, log in self.snapshot().items() if s not in nxt}
        return sign_charter(self.kp, next_charter), snap

    # ----------------------------------------------------------------- query

    def status(self, sigil, gen=None) -> dict:
        """STATUS: the ``[gen, tid]`` of every binding of ``sigil`` in our mirror log.

        A holder asks before it concludes an expired pledge bound nothing (SPEC §4 rule 3):
        a binding we mirrored is inherited by a successor if the home is taken over. With ``gen``
        the reply also carries ``auths`` (SPEC §5.3): for each binding at ``gen`` (at most
        MAX_STATUS_AUTHS, among the first MAX_STATUS_SCAN ``bind`` entries of the sigil's log)
        the entry ``{gen, tid, auth}`` with the owner authorisation from the mirror log.
        """
        if isinstance(sigil, (list, dict)):
            raise TypeError("unhashable sigil")
        if gen is not None and not (_is_int(gen) and 0 <= gen < MAX_GEN_VALUE):
            raise TypeError("gen must be an integer below 2**62")
        # As ``Witness.status``: before STANDBY we know nothing yet, and "no binding" from us would read as
        # an answer about the version (SPEC §4 rule 3); the handover may still bring one.
        if self.cid is None:
            raise Rejected("not standing by")
        # With the version we stand by for and whether we signed (fenced for) its successor:
        # after a takeover, our mirror log no longer covers what the successor binds.
        out = {"bindings": sorted([g, t] for g, t in self._by_sigil.get(sigil, ())),
               "version": self.version, "fenced": self.fenced_for is not None}
        if gen is not None:
            wanted = [(g, t) for g, t in sorted(self._by_sigil.get(sigil, ())) if g == gen]
            found: dict = {}
            scanned = 0
            for e in self.mirror.get(sigil, ()):
                if scanned >= MAX_STATUS_SCAN or len(found) >= len(wanted):
                    break
                if not isinstance(e, dict) or e.get("kind") != "bind":
                    continue
                scanned += 1
                k = _bind_key(sigil, e)
                if k in wanted and k not in found:
                    found[k] = e["auth"]
            fits = reply_auths(sigil, found)
            out["auths"] = [{"gen": g, "tid": t, "auth": fits[(g, t)]}
                            for g, t in wanted if (g, t) in fits][:MAX_STATUS_AUTHS]
        return out

    def snapshot(self) -> dict:
        """Our mirror log, in FREEZE snapshot format (SPEC §5.4)."""
        return {s: list(log) for s, log in self.mirror.items()}

    def handover_size(self, checkpoint: list | None = None) -> dict:
        """HANDOVER_SIZE: what SUCCEED would hand over (``Witness.handover_size``)."""
        if self.cid is None:
            raise Rejected("not standing by")
        return dict(handover_size(self.mirror.items(), checkpoint), retired=self.fenced_for is not None)

    def settled_records(self) -> dict:
        """SETTLED (SPEC §5.7): a standby member only knows its version's checkpoint."""
        return {"settled": [], "checkpointed": [list(e) for e in self.checkpoint]}

    def membership(self) -> tuple[str | None, int | None]:
        """The charter version we stand by for, ``(cid, version)``; ``(None, None)`` before STANDBY.
        See ``Witness.membership``."""
        return self.cid, self.version

    def retired(self) -> bool:
        """Has this standby member signed a successor (and so fenced)? See ``Witness.retired``."""
        return self.fenced_for is not None

    def info(self) -> dict:
        return {"pk": self.pk, "role": "standby", "constellation": self.cid, "version": self.version,
                "fenced": self.fenced_for is not None, "dead": self.dead()}
