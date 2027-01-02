"""A wallet: holds keys, parcels and dossiers; seals and verifies.

All protocol intelligence that a blockchain puts in the network lives
here: building transitions, gathering seals, validating what you receive,
and recovering parcels from failed multi-party transitions.
"""

import logging
import secrets
import threading
import time
from collections import OrderedDict, defaultdict
from concurrent.futures import ThreadPoolExecutor

from . import locks, model
from .charter import charter_hash, faults, quorum, serves_evidence, taken_over
from .crypto import KeyPair, verify
from .exposure import cap_for, held_at
from .locks import keys_in, sign_unlock
from .network import Network
from .proofs import (RELEASE_STANDBY, RELEASE_WITNESS, STORED_STANDBY, STORED_WITNESS, proves_dead, release_cert_key, verify_ack, verify_equivocation,
                     verify_seal, verify_vote)
from .stamps import buy_stamp
from .validate import Dossier, InvalidDossier, TrustPolicy, Verifier, check_transfer_values
from .witness import CONTESTED, MAX_AUTH_BYTES, MAX_GEN, Conflict, Rejected, Unsupported, _too_big, authorises

log = logging.getLogger(__name__)


class SealFailed(Exception):
    def __init__(self, sigil: str, votes: list, conflicts: list):
        super().__init__(f"could not seal {sigil[:12]}: {len(votes)} votes, {len(conflicts)} conflicting")
        self.sigil, self.votes, self.conflicts = sigil, votes, conflicts


def _each(members: list, call):
    """``call(m)`` for every member, results in the order of ``members``.

    Members reached over the network (``concurrent``) are asked at once, so one that does not answer costs
    one timeout in all and never delays what the others are sent: an authorisation's lifetime is already
    running. Anything else (the in-process ``Network``) is asked one after the other, each result handled
    before the next is asked.
    """
    if len(members) < 2 or not all(getattr(m, "concurrent", False) for m in members):
        return map(call, members)
    with ThreadPoolExecutor(len(members)) as pool:
        return list(pool.map(call, members))


def mirror_acks(network: Network, req: dict) -> list:
    """Mirror acks for a SPEND request from its home's successor committee (SPEC §5.5).

    A witness of a version with a committee votes only with acks from a quorum of
    it, so the client first has the committee store the binding. The acks for one
    request serve every witness of the version. Empty if the home has no committee.
    """
    body = network.registry.latest(req["home"])
    if body is None or body.get("successor") is None or not hasattr(network, "committee"):
        return []
    mreq = {k: req[k] for k in ("sigil", "header", "home", "lock", "salt", "unlock")}
    mreq["version"] = body["version"]
    if "seal" in req:
        # The evidence of a late bind (SPEC §5.1 step 4a): a standby member that does not hold the
        # binding yet needs it too, once the authorisation has expired (SPEC §5.5).
        mreq["seal"] = req["seal"]
    def ask(m):
        try:
            return m, m.mirror_bind(mreq)
        except Rejected:  # includes Unreachable
            return m, None

    acks = []
    for m, a in _each(network.committee(req["home"]), ask):
        if a is not None and verify_ack(a) and a.get("member") == m.pk:
            acks.append(a)
    return acks


def _stored_vote(status, witness: str, req: dict, tid: str, gen: int, version) -> dict | None:
    """The vote for exactly ``(sigil, gen, tid)`` of charter ``version`` that a STATUS reply holds, signed by
    ``witness`` itself, or None."""
    try:
        for v in status["votes"]:
            if (v["witness"] == witness and v["sigil"] == req["sigil"] and v["tid"] == tid and v["gen"] == gen
                    and v["constellation"] == req["home"] and v["version"] == version and verify_vote(v)):
                return v
    except (KeyError, TypeError, AttributeError):
        pass
    return None


def request_seal(network: Network, req: dict, stamp_for=None, convicted=frozenset(), ledger=None, *,
                 again: bool = False, held: dict | None = None) -> dict:
    """Ask every witness of the sigil's home to vote; assemble a seal.

    ``convicted`` are witnesses the caller no longer counts (SPEC §3.6): a seal that only
    reaches a quorum through their votes is no seal for that caller.

    For a home with a successor committee, the committee's mirror acks are
    collected first and carried in the request (SPEC §5.5).

    ``ledger`` (a wallet's ``_StampLedger``) is told what became of each stamp: it may skip a member known to
    be unreachable (no stamp is spent on it), take a stamp back that provably never left, and records a low or
    empty pool (PAID_STAMPS section 16).

    A stamp buys a member's attention once, so it is not spent for a vote that already exists (PAID_STAMPS
    section 17). ``held`` is a seal of this request we hold: its voters are not asked. With ``again`` (this
    transition has been sent before) a member that requires stamps is first asked STATUS, which is free: a vote
    it already holds is taken from there, and one that does not answer STATUS is left out, stamp and all.
    """
    tid = model.transition_id(req["header"])
    gen = next(g for s, g in req["header"]["inputs"] if s == req["sigil"])
    acks = mirror_acks(network, req)
    if acks:
        req = dict(req, mirror=acks)
    by_version: dict[int, list] = defaultdict(list)
    conflicts = []
    latest = (network.registry.latest(req["home"]) or {}).get("version")
    have = set()
    if held is not None and held.get("version") == latest:
        for v in model.votes_of_seal(held):
            if (v["witness"] not in have and v["sigil"] == req["sigil"] and v["tid"] == tid and v["gen"] == gen
                    and v["constellation"] == req["home"] and verify_vote(v)):
                have.add(v["witness"])
                by_version[latest].append(v)
    newer = False    # an answer from another version than the held seal's: a rotation we had not heard of
    members = [w for w in network.witnesses(req["home"])
               if not (w.pk in have or (ledger is not None and ledger.skip(w)))]
    pool = threading.Lock()     # the stamp pool: members may be asked at once (``_each``)

    def ask(w):
        """``(member, stamp sent, its STATUS vote, its SPEND vote, the refusal)``."""
        if again and getattr(w, "stamps", None) is not None:
            try:
                st = w.status(req["sigil"])
            except Rejected as e:
                return w, None, None, None, e
            v = _stored_vote(st, w.pk, req, tid, gen, latest)
            if v is not None:
                return w, None, v, None, None
        r = dict(req)
        with pool:
            stamp = stamp_for(w) if stamp_for else None
        if stamp is not None:
            r["stamp"] = stamp
        try:
            return w, stamp, None, w.spend(r), None
        except Rejected as e:  # includes Conflict and Unreachable
            return w, stamp, None, None, e

    for w, stamp, stored, v, error in _each(members, ask):
        if stored is not None:
            by_version[latest].append(stored)
            continue
        if ledger is not None:
            with pool:
                ledger.outcome(w, stamp, error)
        if error is not None:
            if isinstance(error, Conflict) and error.vote is not None:
                conflicts.append(error.vote)
            continue
        if (verify_vote(v) and v["sigil"] == req["sigil"] and v["tid"] == tid
                and v["gen"] == gen and v["constellation"] == req["home"]):
            newer = newer or v["version"] != latest
            by_version[v["version"]].append(v)
    for version in sorted(by_version, reverse=True):
        votes = by_version[version]
        seal = model.seal_from_votes(votes)
        if verify_seal(seal, network.registry, convicted):
            return seal
    if have and newer:
        return request_seal(network, req, stamp_for, convicted, ledger, again=True)
    raise SealFailed(req["sigil"], [v for vs in by_version.values() for v in vs], conflicts)


UNCERTIFIED = "uncertified"   # ``Wallet._certify``: release the pledge without a release certificate
BARE = "bare"                 # ``Wallet._certify``: release it on a bare certificate, which never becomes final
PARTIAL = "partial"           # ``Wallet._certify``: as BARE, because at most f members froze (f_k fenced)
RETRY_BASE = 5         # seconds before a release that only silent members held up is tried again (doubles)
STAMP_LOW = 3          # a pool this small (or smaller) after a spend is reported as low
BACKOFF_MAX = 8        # requests skipped at most, per member, after repeated failures in one recovery pass


class _StampLedger:
    """What a wallet knows about its stamp pool while sealing (memory only; PAID_STAMPS section 16).

    A stamp-requiring witness burns the stamp a request carries on arrival, whatever it answers, so a request
    that fails is a stamp gone. Three things follow, none of which changes what a witness accepts:

    * in a recovery pass (``Wallet.release_expired_pledges``) a member that did not answer is not asked, and so
      no stamp is spent on it, for the next 1, 2, 4, ... (at most ``BACKOFF_MAX``) requests of the pass; the
      backoff ends with the pass, so the next pass asks again;
    * a stamp whose request failed with a refused connection (``ConnectionRefusedError``: the TCP connect was
      refused, so not one byte of the request, stamp included, reached anything) goes back to the pool. Any
      other failure (timeout, reset, malformed reply) might have arrived and the stamp is treated as spent. A
      client cannot gain by lying about this: an honest witness redeems a serial once and refuses it ever after;
    * a pool that runs low or empty is recorded in ``alerts`` for the caller (the CLI prints it).
    """

    def __init__(self, wallet):
        self.w = wallet
        self.depth = 0
        self.fails: dict[str, int] = {}
        self.skips: dict[str, int] = {}
        self.alerts: dict[str, dict] = {}

    def begin(self) -> None:
        self.depth += 1

    def end(self) -> None:
        self.depth -= 1
        if self.depth == 0:
            self.fails.clear()
            self.skips.clear()

    def skip(self, witness) -> bool:
        """Is ``witness`` to be left out of this request (backing off after a failure in this pass)?"""
        if self.depth == 0 or self.skips.get(witness.pk, 0) <= 0:
            return False
        self.skips[witness.pk] -= 1
        return True

    def took(self, witness) -> None:
        """A stamp was taken from the pool for ``witness``: note a pool now low."""
        left = len(self.w.stamps.get(witness.pk, ()))
        if left <= STAMP_LOW:
            self._alert(witness, "exhausted" if left == 0 else "low", left)

    def missing(self, witness) -> None:
        """A request goes out with no stamp to a witness that requires one."""
        if getattr(witness, "stamps", None) is not None:
            self._alert(witness, "exhausted", 0)

    def _alert(self, witness, state: str, left: int) -> None:
        if self.depth == 0 and state == "low":
            return          # ordinary use: only a recovery pass, or an empty pool, is worth a warning
        word = "exhausted" if state == "exhausted" else "low"
        self.alerts[witness.pk] = {
            "state": state, "left": left, "witness": witness.pk,
            "message": f"stamp pool for witness {witness.pk[:12]} is {word} ({left} left): payments that need "
                       "its vote, recovery of pending ones included, will stall until stamps are bought"}

    def outcome(self, witness, stamp, error) -> None:
        pk = witness.pk
        if error is None or not _is_unreachable(error):
            self.fails.pop(pk, None)
            self.skips.pop(pk, None)
            return
        if stamp is not None and isinstance(error.__cause__, ConnectionRefusedError):
            self.w.stamps[pk].append(stamp)       # never left this machine: still ours, and unseen by the witness
        n = self.fails[pk] = self.fails.get(pk, 0) + 1
        if self.depth > 0:
            self.skips[pk] = min(2 ** (n - 1), BACKOFF_MAX)


def _is_unreachable(error) -> bool:
    return type(error).__name__ == "Unreachable"


def find_death_proof(network: Network, header: dict, tid: str, parcels: dict) -> dict | None:
    """Look for evidence that ``tid`` can never be sealed.

    ``parcels`` maps input sigils to their parcels (at least ``home``,
    ``lock`` and ``salt``); a proof can only cite an input whose parcel we
    know, because witnesses check the evidence comes from its home.
    """
    for s, g in header["inputs"]:
        if s not in parcels:
            continue
        p = parcels[s]
        target = {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}
        votes = [v for v in network.find_votes(s) if v["gen"] == g and verify_vote(v)]
        groups: dict[tuple, dict] = defaultdict(dict)
        for v in votes:
            if v["tid"] != tid:
                groups[(v["constellation"], v["version"], v["tid"])][v["witness"]] = v
        for (cid, version, t), vs in groups.items():
            proof = {"kind": "seal", "sigil": s, "gen": g, "parcel": target,
                     "seal": model.seal_from_votes(list(vs.values()))}
            if proves_dead(header, tid, proof, network.registry):
                return proof
        others: dict[tuple, dict] = defaultdict(dict)
        for v in votes:
            if v["tid"] != tid:
                others[(v["constellation"], v["version"])][v["witness"]] = v
        for vs in others.values():
            proof = {"kind": "votes", "sigil": s, "gen": g, "parcel": target, "votes": list(vs.values())}
            if proves_dead(header, tid, proof, network.registry):
                return proof
    return None


def _status(w, sigil: str, gen: int | None = None) -> dict | None:
    """A witness's STATUS for ``sigil``, or None if it could not be asked. With ``gen`` it asks for
    the evidence at that generation too (SPEC §5.3); a witness object that takes no ``gen`` (an
    older implementation, a test stub) is asked the plain question and returns no ``auths``."""
    try:
        if gen is None:
            return w.status(sigil)
        try:
            return w.status(sigil, gen)
        except TypeError:
            return w.status(sigil)
    except Rejected:
        return None


def verify_status_auth(sigil: str, gen: int, tid: str, entry) -> bool:
    """Is ``entry`` (one ``auths`` item of a STATUS reply) a valid owner authorisation of
    ``(sigil, gen, tid)``? It must be the authorisation a witness would have bound on (SPEC §5.1
    step 3, checked as a holder re-check, ``now`` null): ``sigil({home, lock, salt}) = sigil``,
    ``sigil`` occurs once in the header at ``gen``, ``tid`` is the header's, and the unlock satisfies the
    lock with signatures over ``{sigil, tid, expires}``. No size limit: a member running an earlier
    build may hold an adopted entry larger than what SPEND accepts (now stored in minimal form, SPEC
    §5.4), and rejecting it would treat an honest report as a forged one; the reply cap bounds what
    we read."""
    try:
        if entry.get("gen") != gen or entry.get("tid") != tid:
            return False
        return authorises(sigil, entry["auth"]) == (gen, tid)
    except (KeyError, TypeError, ValueError, AttributeError):
        return False


def _handed_over(st: dict, version: int, flag: str) -> bool | None:
    """What a STATUS reply says about its process's charter ``version`` (SPEC §5.3).

    ``flag`` names the reply's field for having signed a successor (``frozen`` for a
    member, ``fenced`` for a standby member). Returns whether it did, or None if the
    reply is not from a process of exactly ``version`` or cannot show it (only one of the
    fields, or malformed ones): such a reply does not count (SPEC §4 rule 3). A reply with
    neither field is an older daemon's: it says nothing here (False), and rule 3 relies on
    what that daemon says about itself in ``/v0/info`` (``Wallet._serves``, ``_retired``),
    so that a home of older daemons still releases (SPEC §5.8).
    """
    if "version" not in st and flag not in st:
        return False
    v, h = st.get("version"), st.get(flag)
    if type(v) is not int or v != version or type(h) is not bool:
        return None
    return h


def _may_hold(st: dict, gen: int, tid: str) -> bool:
    """May the witness that answered STATUS ``st`` hold ``tid`` at ``gen`` (SPEC §4 rule 3)?

    A contested record (SPEC §5.4) does not name its candidates: ``tid`` may be one of
    them, and be bound and sealed once the others are proven dead. Its generation is never
    below a candidate's, so one contested below ``gen`` does not hold ``tid``.
    """
    return ((st["tid"] == CONTESTED and st["gen"] >= gen) or (st["gen"] == gen and st["tid"] == tid)
            or any(v["gen"] == gen and v["tid"] == tid for v in st["votes"]))


class Wallet:
    # A sigil is newly bound only below MAX_GEN (SPEC §5.1), and every abort moves a coin one
    # generation on. From this generation the wallet moves the coin to a fresh address of its
    # own (generation 0) before anything else, leaving room for the move itself to fail and be
    # aborted a few times before the limit.
    # How many death proofs of spent sigils the wallet keeps (``represent_releases``).
    ABORTED_KEPT = 256
    RELEASED_KEPT = 1024   # sigils whose released authorisations are remembered (``_bound_elsewhere``)
    UNFINISHED_KEPT = 64   # transitions released without a final certificate, kept so they can still be completed
    REFRESH_GEN = MAX_GEN - 4
    VOTE_INDEX_MAX = 100_000  # votes remembered to spot equivocation (oldest dropped first)

    def __init__(self, name: str, network: Network, home: str | None = None, *, trusted=None,
                 deep_threshold: int | None = None, clock=None, pledge_ttl: int = 600,
                 max_skew: int = 120, on_pledge=None, deep_after_succession: bool = True):
        self.name = name
        # Our clock bounds every authorisation we sign: a witness never newly
        # binds a sigil after ``expires`` by its own clock (SPEC §5.1), so
        # once ``expires + max_skew`` has passed on ours, a spend that failed
        # can no longer be completed by a delayed request (SPEC §4).
        self.clock = clock or getattr(network, "clock", None) or (lambda: int(time.time()))
        self.pledge_ttl = pledge_ttl
        self.max_skew = max_skew
        self.deep_threshold = deep_threshold  # receipts this large get deep confirmation (None: never)
        # History sealed by a version that was taken over (SPEC §5.5) comes from
        # retired keys whose operators may be gone: deep-confirm it at any amount.
        self.deep_after_succession = deep_after_succession
        self._confirmed: set[tuple] = set()   # (sigil, gen, tid) already deep-confirmed
        self.network = network
        self.home = home
        # Trust is the owner's choice, never a payer's: by default the wallet
        # trusts its home plus the constellations its network was configured
        # with (its directory: ``configured()``), never what its registry merely
        # learned, since gossip admits any valid genesis chain from anyone. Charters
        # a received dossier introduces are learned (to verify seals) but never
        # trusted unless the owner calls ``trust``. (The in-process ``Network``
        # has no gossip: its registry is the operator's own directory.)
        if trusted is None:
            configured = getattr(network, "configured", None)
            trusted = (configured() if configured else set(network.registry.ids())) | ({home} if home else set())
        self.policy = TrustPolicy(network.registry, trusted)
        self.verifier = Verifier(self.policy)
        self.keys: dict[str, KeyPair] = {}
        self.seeds: dict[str, str] = {}       # pk -> hex seed (KeyPair.from_seed), for persistence
        self.dossier = Dossier()
        self.holdings: dict[str, dict] = {}   # parcel id -> {"ref", "parcel", "sigil", "gen"}
        self.pledged: dict[str, tuple] = {}   # sigil -> (gen, tid, expires) we authorised; never sign twice
        self.pending: dict[str, dict] = {}    # tid -> {"header", "body", "extra"} authorised, not yet final
        self.completed: list = []             # tids completed by a retry: hand their dossiers to the payees
        self.outgoing_payments: set[str] = set()  # CLI pay operations awaiting file handoff
        self.issued: set[str] = set()         # sigils of addresses we handed out: the only ones we accept
        # Keys of addresses handed out by a wallet saved before ``issued`` existed: a parcel
        # locked to exactly sig(pk) for one of them is ours (each address had its own key).
        self.legacy_keys: set[str] = set()
        self.spent: set[str] = set()          # sigils we held and consumed: never credited again
        # seal key -> request of a seal that holds fewer votes than the home has members, kept until
        # the authorisation expires: ``top_up_seals`` asks the members that missed it (memory only).
        self._thin_seals: OrderedDict[str, dict] = OrderedDict()
        self.auto_prune = True                # pay() drops history it no longer needs (see prune)
        self.auto_settle = True               # completed transitions are SETTLEd at their homes (SPEC §5.7)
        self.kill_switches: set[str] = set()  # sigils of kill-switch parcels (multi-party transitions)
        # sigil -> {"gen", "tid", "header", "proof", "earlier"} of the last transition we aborted
        # (``earlier``: the ones before it): re-presented to any witness that still holds an
        # old binding, alone or as a candidate of a contested record (it missed the RELEASE,
        # or a successor inherited it because the committee missed it, SPEC §5.5).
        self.aborted: dict[str, dict] = {}
        # sigil -> {gen: {tid: charter hash}}: authorisations of ours that ``unpledge_if_unbound``
        # released (SPEC §4 rule 3), with the home's charter at that moment. Only these may be
        # outvoted by a short report in ``_bound_elsewhere``; forgetting one is the safe direction.
        self.released: OrderedDict[str, dict] = OrderedDict()
        # Homes the holder declares evidence-required (SPEC §4 rule 3b), in addition to the homes whose
        # charter says so (``evidence: true``, SPEC §3.7, which needs no setting here): a report of a
        # binding or vote that carries none is then set aside under the same count as rule 3a. Off by
        # default for a charter without the flag: until every member of a home is upgraded, an honest
        # member may have none.
        self.evidence_required: set[str] = set()
        # home -> warning: a pledge was released there with no release certificate, because too many
        # members or standby members run a build without them (memory only; the CLI prints it).
        self.release_warnings: dict[str, str] = {}
        # sigil -> progress of a release that reached a complete bare certificate and is not final yet (SPEC
        # §5.8): {"pledge", "version", "cert", "receipts", "standby_receipts", "attempts", "since",
        # "next_try", "waiting", "error"}. Persisted, so an interrupted release resumes. Losing it only
        # means starting the release over.
        self.releasing: dict[str, dict] = {}
        # tid -> {"header", "body", "extra", "others"} of a transition whose pledge was released with no final
        # certificate: a replay can then leave its coin bound to it for good, and completing it is the only
        # way out (``complete_released``). Persisted.
        self.unfinished: OrderedDict[str, dict] = OrderedDict()
        # Reports a member made that its own evidence disproves (bounded, newest last, memory only).
        self.false_reports: list[dict] = []
        # Called after every authorisation, before any witness sees it: save the
        # wallet here so a crash can never forget a pledge (wallet_store.save).
        self.on_pledge = on_pledge
        self.stamps: dict[str, list] = defaultdict(list)
        self._ledger = _StampLedger(self)
        # purchase_id -> order of a stamp purchase from a desk (sigil/stampdesk_client.py): the
        # serials and blinding factors without which a paid-for signature cannot be unblinded.
        self.stamp_orders: dict[str, dict] = {}
        # Witness keys that have answered a desk advertisement challenge (``sigil.advert``): for these an
        # unanswered one is a replay or a stripped reply, and nothing new is paid on it.
        self.desk_fresh_seen: set[str] = set()
        # Equivocation (docs/design/BONDS.md 5.1): the votes we have seen, bounded and oldest
        # first out, and the first proof we found against each witness.
        self._votes: OrderedDict[tuple, dict] = OrderedDict()
        self.proofs: dict[str, dict] = {}
        # Local exposure cap (BONDS.md 6): home -> {asset: most this wallet will hold there}.
        self.max_exposure: dict[str, dict[str, int]] = {}
        self.bond_seqs: dict[str, int] = {}  # witness -> highest bonds-manifest seq seen (never go back)

    def __repr__(self):
        return f"Wallet({self.name})"

    def trust(self, cid: str) -> None:
        """Trust another constellation (the owner's decision)."""
        self.policy.trust(cid)

    def _members(self, cid: str, *, reachable: bool = True) -> tuple[set, dict]:
        """The keys of ``cid``'s current charter, and the listed witnesses claiming each.

        Only a key of the current charter counts: a stale directory may still list
        retired members, or list one member twice, and neither may stand in for a
        current member's answer. Returns ``(keys, {pk: [witness, ...]})``; ``keys``
        is empty if the charter is unknown.
        """
        charter = self.network.registry.latest(cid)
        keys = set(charter["witnesses"]) if charter else set()
        src = self.network.witnesses(cid) if reachable else self.network.all_witnesses(cid)
        by_pk: dict[str, list] = defaultdict(list)
        for w in src:
            if w.pk in keys and w not in by_pk[w.pk]:
                by_pk[w.pk].append(w)
        return keys, dict(by_pk)

    # ------------------------------------------------------------- receiving

    def fresh_key(self) -> KeyPair:
        seed = secrets.token_hex(32)
        kp = KeyPair.from_seed(bytes.fromhex(seed))
        self.keys[kp.pk] = kp
        self.seeds[kp.pk] = seed
        return kp

    def address(self, home: str | None = None, lock: dict | None = None) -> dict:
        """A one-time receiving address: where the parcel lives and how it unlocks."""
        home = home or self.home
        a = {"home": home, "lock": lock or locks.sig(self.fresh_key().pk), "salt": secrets.token_hex(16)}
        self.issued.add(model.sigil_of(a))
        return a

    def receive(self, dossier: Dossier, refs: list, *, deep: bool | None = None) -> list:
        """Verify incoming parcels end-to-end and take custody of them.

        ``deep`` forces deep confirmation on or off; by default it runs for
        parcels of at least ``deep_threshold``.
        """
        received = []
        # A delta dossier (SPEC §6.1) leaves out history we already hold: verify against
        # the union, our own entries winning, so everything below sees the full ancestry.
        try:
            incoming, dossier = dossier, Dossier().merge(self.dossier).merge(dossier)
            stronger = self._stronger_seals(dossier, incoming)
        except (AttributeError, TypeError, KeyError, ValueError) as e:
            raise InvalidDossier(f"malformed dossier: {type(e).__name__}") from e
        # The threshold applies to the whole payment per asset, so splitting
        # one large payment into many small parcels cannot dodge it.
        try:
            parcels = [self.verifier.verify_parcel(dossier, r) for r in refs]
        except InvalidDossier as e:
            # A seal whose quorum counted a witness convicted since: ask for a fresh one.
            if "lacks a quorum" not in str(e):
                raise
            tids = [r["tx"] for r in refs if isinstance(r, dict) and isinstance(r.get("tx"), str)]
            try:
                fixed = self.reinforce_seals(tids, dossier)
            except (KeyError, TypeError, AttributeError, IndexError, ValueError) as err:
                raise InvalidDossier(f"malformed dossier: {type(err).__name__}") from err
            if not fixed:
                raise
            stronger |= fixed
            parcels = [self.verifier.verify_parcel(dossier, r) for r in refs]
        self.note_seals(dossier.ancestry([r["tx"] for r in refs]).seals.values())
        totals: dict[str, int] = defaultdict(int)
        for p in parcels:
            totals[p["asset"]] += p["amount"]
        for r, p in zip(refs, parcels):
            if deep or (deep is None and (
                    (self.deep_threshold is not None and totals[p["asset"]] >= self.deep_threshold)
                    or (self.deep_after_succession and self.sealed_by_succeeded_version(dossier, [r["tx"]])))):
                self.deep_confirm(dossier, [r["tx"]])
            if not self.policy.trusts(p["home"]):
                raise InvalidDossier("parcel lives in a constellation we do not trust")
            # The owner's own cap on what it holds at one home (docs/design/BONDS.md 6): refused
            # before taking custody, so nothing is taken.
            cap = cap_for(self, p["home"], p["asset"])
            if cap is not None and held_at(self, p["home"], p["asset"]) + p["amount"] > cap:
                raise InvalidDossier(f"would exceed the exposure cap at {p['home'][:12]}")
            s = model.sigil_of(p)
            # Only an address we issued, exactly (home, lock and salt): a lock
            # that merely mentions our key may still be spendable by the payer.
            legacy = (p["lock"].get("op") == "sig" and set(p["lock"]) == {"op", "pk"}
                      and p["lock"]["pk"] in self.legacy_keys)
            if s not in self.issued and not legacy:
                raise InvalidDossier("parcel is not addressed to us")
            if any(h["sigil"] == s for h in self.holdings.values()):
                raise InvalidDossier("address already used: one sigil can only ever be spent once")
            # A parcel the wallet itself already saw consumed is never credited again.
            if s in self.spent or any(r in tx["body"]["inputs"] for tx in self.dossier.transitions.values()):
                raise InvalidDossier("parcel was already spent")
            # Fail closed: "at most f report a binding" only means something when a
            # quorum answered; silent witnesses might be the ones holding it.
            # One answer per distinct key of the home's current charter.
            answered, bound, keys = self.confirm_unspent(p)
            if not keys:
                raise InvalidDossier("the parcel's home has no known charter")
            if len(answered) < quorum(len(keys)):
                raise InvalidDossier("too few of the parcel's witnesses answered to confirm it is unspent")
            if len(bound) > faults(len(keys)):
                raise InvalidDossier("parcel's sigil is already consumed")
            # Only the verified ancestry, and never over entries we already hold, except a seal
            # of ours that lost its quorum (a signer convicted since) for one that verified.
            anc = dossier.ancestry([r["tx"]])
            for key in stronger.intersection(anc.seals):
                self.dossier.seals[key] = anc.seals[key]
            self.dossier.merge(anc)
            self.holdings[model.parcel_id(r)] = {"ref": r, "parcel": p, "sigil": s, "gen": 0}
            if legacy:
                self.legacy_keys.discard(p["lock"]["pk"])
                self.issued.add(s)
            received.append(p)
        return received

    def _stronger_seals(self, merged: Dossier, incoming: Dossier) -> set:
        """Keys where ``incoming`` carries a seal that has a quorum for us and ours has not.

        ``Dossier.merge`` keeps our own seal for a transition (a hostile copy must not make our
        history unprovable). A seal of ours that counted the vote of a witness convicted since
        would then shadow every good seal a payer sends, for good. Only a seal that verifies
        under our policy (registry, convicted witnesses) replaces it, and only in ``merged``;
        ``receive`` keeps it in our dossier once the parcel is verified.
        """
        out = set()
        for key, new in incoming.seals.items():
            cur = merged.seals.get(key)
            if cur is None or cur is new or cur == new:
                continue
            if (verify_seal(new, self.network.registry, self.policy.convicted)
                    and not verify_seal(cur, self.network.registry, self.policy.convicted)):
                merged.seals[key] = new
                out.add(key)
        return out

    def confirm_unspent(self, parcel: dict) -> tuple[set, set, set]:
        """Ask every distinct member key of the parcel's home for STATUS of its sigil.

        Returns ``(answered, bound, keys)``: the member keys that answered, those among them
        that report the sigil bound to a transition, and the keys of the home's current
        charter (empty if it is unknown). Callers fail closed: they need ``quorum(len(keys))``
        answers and at most ``faults(len(keys))`` bound.
        """
        s = model.sigil_of(parcel)
        keys, members = self._members(parcel["home"])
        answered, bound = set(), set()
        for pk, ws in members.items():
            for w in ws:
                st = self._status(w, s)
                if st is None:
                    continue
                answered.add(pk)
                if st.get("tid") is not None:
                    bound.add(pk)
        return answered, bound, keys

    # ----------------------------------------------------- equivocation proofs

    @staticmethod
    def _retired(w) -> bool | None:
        """Does member ``w`` say its version is retired (``frozen``, or a standby member's
        ``fenced``)? None if it cannot say; a stub that has no such question is not asked."""
        ask = getattr(w, "retired", None)
        if ask is None:
            return False
        try:
            return bool(ask())
        except (Rejected, OSError):
            return None

    def _release_auth(self, h: dict, sigil: str, tid: str, expires: int) -> dict | None:
        """The SPEND-shaped request behind an expired pledge, as ``unheld`` takes it (SPEC §5.8)."""
        pending = self.pending.get(tid)
        if pending is None:
            return None
        parcel = h["parcel"]
        unlock = locks.empty_unlock(expires)
        for pk in keys_in(parcel["lock"]) & set(self.keys):
            unlock["sigs"][pk] = sign_unlock(self.keys[pk], sigil, tid, expires)
        mine = pending.get("mine", {}).get(sigil)
        if mine is not None and mine.get("expires") == expires:
            unlock = locks.merge_unlocks(unlock, mine)
        return {"sigil": sigil, "header": pending["header"], "home": parcel["home"], "lock": parcel["lock"],
                "salt": parcel["salt"], "unlock": unlock}

    def _warn_uncertified(self, home: str, bare: bool = False) -> None:
        """Say, once per home, that a release went through the exposed path (SPEC §5.8, "Not covered")."""
        if home in self.release_warnings:
            return
        if bare:
            what, risk = "no final release certificate", "two seals of one coin are possible through them"
        else:
            what, risk = "no release certificate", "a faulty one could bring the released payment back into a later version"
        msg = self.release_warnings[home] = (
            f"released a payment at home {home[:12]} with {what}: more members or standby members than the home "
            f"tolerates run a build without them, so {risk}. Upgrade them (cli check-home lists which)")
        log.warning("%s", msg)

    def _certify(self, h: dict, sigil: str, pledge: tuple, charter: dict, members: dict, standby: dict,
                 frozen: set, fenced: set):
        """Leave a release certificate with the home before forgetting a pledge (SPEC §4 rule 3, §5.8), so that
        nobody can bring the transition back into a later version by handing its authorisation over.

        Needs a statement from every member of the home and of its successor committee, then every one of them to
        store the certificate and sign that it did, then every one of them to store the **final** certificate made
        of those receipts (the one that lets later versions drop a replayed binding). Returns False to keep the
        pledge, True once the final certificate is stored everywhere (a frozen or fenced minority aside), and
        ``UNCERTIFIED``, ``BARE`` or ``PARTIAL`` to release with less. A home of older daemons (at least f + 1 of the members, or of the committee, do not know the
        call, which f faulty ones cannot fake) keeps no certificate (``UNCERTIFIED``) or only a bare one
        (``BARE``): the release goes through with the exposure that leaves (docs/VERIFICATION.md §1e).

        ``frozen`` and ``fenced`` are the keys that reported it in the sweep, at most f and f_k of them
        (the caller checked). They sign their statement but store nothing any more (their snapshot may
        be in a driver's hands), so no final certificate can be had: ``PARTIAL`` once everyone else
        has stored the bare one. Any n - f members that freeze later include an honest one that stored
        it before, whose snapshot carries the veto (``formal/MC_lrotz.tla``).
        """
        gen, tid, expires = pledge
        home, version = h["parcel"]["home"], charter["version"]
        req = self._release_auth(h, sigil, tid, expires)
        succ = charter.get("successor")
        committee = {} if succ is None else {pk: standby[pk] for pk in succ["committee"]}

        def old(group: dict, unknown: set) -> bool:
            return bool(group) and len(unknown) >= len(group) - quorum(len(group)) + 1

        def ask(group: dict, call) -> tuple[dict, set]:
            got, unknown = {}, set()
            for pk, ws in group.items():
                for w in ws:
                    try:
                        if not hasattr(w, "unheld"):
                            raise Unsupported("unknown method")
                        got[pk] = call(pk, w)
                        break
                    except Unsupported:
                        unknown.add(pk)
                    except (Rejected, OSError, KeyError, TypeError, ValueError):
                        pass
            return got, unknown

        body = None if req is None else model.release_payload(home, version, sigil, gen, tid, expires)

        def statement(domain: str, retired: set):
            def call(pk: str, w):
                if req is None:
                    raise Rejected("no header for this pledge")
                st = w.unheld(dict(req, version=version, **({"retired_ok": True} if pk in retired else {})))
                if not verify(pk, domain, body, st["sig"]):
                    raise Rejected("invalid release statement")
                return st["sig"]
            return call

        prog = self._progress(sigil, pledge)
        if (prog is not None and prog["version"] == version
                and release_cert_key(sigil, prog["cert"], home, self.network.registry) == (gen, tid, expires)):
            cert = prog["cert"]     # resumed: every member and standby member has already signed it
        else:
            sigs, old_members = ask(members, statement(RELEASE_WITNESS, frozen))
            standby_sigs, old_committee = ask(committee, statement(RELEASE_STANDBY, fenced))
            if old(members, old_members) or old(committee, old_committee):
                return UNCERTIFIED
            cert = {"kind": "expired", "version": version, "gen": gen, "tid": tid, "expires": expires,
                    "sigs": sigs, "standby": standby_sigs}
            if release_cert_key(sigil, cert, home, self.network.registry) is None:
                return False   # a member or too much of the committee gave no statement: keep the pledge
            prog = self.releasing[sigil] = {
                "pledge": list(pledge), "version": version, "cert": cert, "receipts": {}, "standby_receipts": {},
                "attempts": 0, "since": None, "next_try": 0, "waiting": False, "error": ""}
            self._checkpoint_release()
        failed: dict[str, bool] = {}   # member key -> whether it was only silent

        def attempt(pk: str, call) -> bool:
            try:
                call()
                return True
            except (Rejected, OSError, KeyError, TypeError, ValueError) as e:
                failed[pk] = isinstance(e, OSError) or _is_unreachable(e)
                return False

        def store(group: dict, domain: str, got: dict) -> set:
            """EXPIRE the bare certificate at every entry claiming each key (one that only says it stored must
            not stand in), with a receipt where the daemon signs one, added to ``got``; returns the keys whose
            daemon signs none. A receipt we already hold is proof that the member stored it."""
            unknown: set = set()

            def one(pk, w):
                try:
                    if not hasattr(w, "receipt"):
                        raise Unsupported("unknown method")
                    st = w.receipt(sigil, cert)
                except Unsupported:
                    unknown.add(pk)
                    w.expire(sigil, cert)
                    return
                if not verify(pk, domain, body, st["sig"]):
                    raise Rejected("invalid storage receipt")
                got[pk] = st["sig"]

            for pk, ws in group.items():
                if pk in got and verify(pk, domain, body, got[pk]):
                    continue
                got.pop(pk, None)
                for w in ws:
                    if not attempt(pk, lambda: one(pk, w)):
                        got.pop(pk, None)   # another entry claiming this key failed
                        break
            return unknown

        def excuse(retired: set) -> set:
            out = {pk for pk in failed if pk in retired}
            for pk in out:
                del failed[pk]
            return out

        unknown_members = store(members, STORED_WITNESS, prog["receipts"])
        excused = excuse(frozen)
        unknown_standby = store(committee, STORED_STANDBY, prog["standby_receipts"])
        excused |= excuse(fenced - set(members))
        if failed:
            return self._release_held_up(prog, failed, "storing the certificate")
        if unknown_members or unknown_standby:
            if old(members, unknown_members) or old(committee, unknown_standby):
                return BARE
            return self._release_held_up(prog, {pk: False for pk in unknown_members | unknown_standby},
                                         "signing a storage receipt")
        if excused:
            return PARTIAL
        final = dict(cert, stored=True, sigs={pk: prog["receipts"][pk] for pk in members},
                     standby={pk: prog["standby_receipts"][pk] for pk in committee})
        if release_cert_key(sigil, final, home, self.network.registry) is None:
            return self._release_held_up(prog, {}, "forming the final certificate")
        for group in (members, committee):
            for pk, ws in group.items():
                for w in ws:
                    attempt(pk, lambda: w.expire(sigil, final))
            excuse(frozen if group is members else fenced - set(members))
        if failed:
            return self._release_held_up(prog, failed, "storing the final certificate")
        return True

    def _progress(self, sigil: str, pledge: tuple) -> dict | None:
        """The saved release progress of ``sigil``, only if it is about exactly the standing ``pledge``."""
        prog = self.releasing.get(sigil)
        return prog if prog is not None and tuple(prog["pledge"]) == tuple(pledge) else None

    def _release_held_up(self, prog: dict, failed: dict, step: str) -> bool:
        """Record why a release is not final yet (returns False: the pledge is kept). ``failed`` maps the
        member keys that failed to whether they were only silent."""
        now = int(self.clock())
        prog["attempts"] += 1
        prog["waiting"] = bool(failed) and all(failed.values())
        if prog["since"] is None:
            prog["since"] = now
        prog["next_try"] = now + min(RETRY_BASE << min(prog["attempts"] - 1, 16), self._retry_window() // 4)
        prog["error"] = f"{step} failed at " + ", ".join(
            f"{pk[:12]} ({'silent' if quiet else 'refused'})" for pk, quiet in sorted(failed.items()))
        self._checkpoint_release()
        return False

    def _retry_window(self) -> int:
        """How long a release that only silent members hold up is retried before the transition is signed
        again and completed instead (SPEC §4 rule 1)."""
        return min(self.pledge_ttl, 600)

    def _release_waiting(self, sigil: str, now: int) -> bool:
        pledge = self.pledged.get(sigil)
        prog = None if pledge is None else self._progress(sigil, pledge)
        if not (prog and prog["waiting"] and now - prog["since"] < self._retry_window()):
            return False
        # A certificate of a version the home has left can no longer become final: nothing to wait for.
        h = next((h for h in self.holdings.values() if h["sigil"] == sigil), None)
        charter = None if h is None else self.network.registry.latest(h["parcel"]["home"])
        return charter is not None and charter["version"] == prog["version"]

    def _release_deferred(self, sigil: str, now: int) -> bool:
        """Is a waiting release of ``sigil`` not yet due for its next try?"""
        return self._release_waiting(sigil, now) and now < self.releasing[sigil]["next_try"]

    def _checkpoint_release(self) -> None:
        """Save the release progress now. Best effort: without it the release only starts over."""
        if self.on_pledge is not None:
            try:
                self.on_pledge(self)
            except OSError as e:
                log.warning("could not save release progress: %s", e)

    def release_report(self) -> list:
        """The releases that are not finished: pledges held up, and released transitions that never got a final
        certificate (``stuck`` if the home would refuse to spend the coin on anything else). Reads only."""
        now, out = int(self.clock()), []
        for s, (gen, tid, expires) in self.pledged.items():
            if now <= expires + self.max_skew:
                continue
            prog = self._progress(s, (gen, tid, expires))
            entry = {"sigil": s, "tid": tid, "state": "releasing" if prog else "pledged",
                     "remedy": "none needed: the next payment command retries the release, or signs the same "
                               "transaction again and completes it"}
            if prog:
                entry.update(attempts=prog["attempts"], error=prog["error"],
                             receipts=len(prog["receipts"]) + len(prog["standby_receipts"]),
                             needed=len(prog["cert"]["sigs"]) + len(prog["cert"]["standby"]))
            out.append(entry)
        held = {h["sigil"]: h for h in self.holdings.values()}
        for tid, rec in self.unfinished.items():
            for s, gen in rec["header"]["inputs"]:
                h = held.get(s)
                if h is None or h["gen"] != gen or s in self.pledged:
                    continue
                keys, members = self._members(h["parcel"]["home"])
                bound = set()
                for pk, ws in members.items():
                    for w in ws:
                        st = self._status(w, s)
                        if st is not None and ((st["gen"] == gen and st["tid"] in (tid, CONTESTED)) or any(
                                v["gen"] == gen and v["tid"] == tid for v in st["votes"])):
                            bound.add(pk)
                stuck = bool(bound) and self._bound_elsewhere(h, "0" * 64)   # would any other spend be refused?
                out.append({
                    "sigil": s, "tid": tid, "state": "stuck" if stuck else "released-not-final",
                    "bound": len(bound), "members": len(keys),
                    "remedy": (f"complete-released {tid} --out FILE (signs the same transaction again and PAYS it)"
                               if stuck else "none needed: the coin can be spent")})
        return out

    def complete_released(self, tid: str) -> str:
        """Sign a released transition again and complete it: the way out of a coin left bound to it (SPEC §5.8,
        "What it does not do" 3). This **makes the payment** the release had given up on, so it is only ever
        done when asked. A later authorisation is one no certificate covers; every other check of ``authorise``
        applies (never a second transition for a sigil we hold a live pledge or binding of)."""
        rec = self.unfinished.get(tid)
        if rec is None:
            raise ValueError("no released, unfinished transaction with this ID")
        header, body = rec["header"], rec["body"]
        held = {h["sigil"]: h for h in self.holdings.values()}
        for s, g in header["inputs"]:
            if s in held and held[s]["gen"] != g:
                raise ValueError("a coin of this transaction has moved on: it can no longer be completed")
            if s in self.pledged and self.pledged[s][1] != tid:
                raise ValueError("refusing to equivocate: sigil already pledged")
        if not any(s in held for s, _g in header["inputs"]):
            raise ValueError("we no longer hold a coin of this transaction")
        if self._missing_unlocks(rec):
            raise ValueError("another party's unlock is missing: that party must complete the transaction")
        had = tid in self.pending
        if not had:
            self.pending[tid] = {"header": header, "body": body, "extra": rec.get("extra"),
                                 **({"others": rec["others"]} if "others" in rec else {})}
        self.outgoing_payments.add(tid)
        try:
            unlocks = {**rec.get("others", {}), **self.authorise(header, body, rec.get("extra"), release_kill=True)}
        except ValueError:
            if not had:
                self.pending.pop(tid, None)
            raise
        self.seal(header, body, unlocks, again=True)   # on failure the pledge stands and is recovered as usual
        self.finalise(header, body, unlocks)
        self.completed.append(tid)
        self.unfinished.pop(tid, None)
        return tid

    @staticmethod
    def _serves(w, home: str, version: int) -> bool:
        """Does member ``w`` say it is a member of, or stands by for, exactly ``(home, version)``? False if it
        cannot say; a stub that has no such question is not asked."""
        ask = getattr(w, "membership", None)
        if ask is None:
            return True
        try:
            return ask() == (home, version)
        except (Rejected, OSError):
            return False

    def _status(self, w, sigil: str, gen: int | None = None) -> dict | None:
        """STATUS of ``sigil`` from ``w`` (None if it could not be asked); its votes are noted.
        With ``gen`` the reply also carries the evidence at that generation (SPEC §5.3)."""
        st = _status(w, sigil, gen)
        if st is not None:
            self.note_votes(st.get("votes"), sigil=sigil)  # a witness shows votes for what was asked, nothing else
        return st

    def _indexable(self, v: dict) -> bool:
        """Could ``v`` ever be half of a proof we would keep? Only a vote of a charter member of a
        constellation we trust (``add_proof``): any other vote is cheap for anyone to sign by the
        thousand, and must not push a real one out of the bounded index (BOND-1)."""
        version = v["version"]
        if type(version) is not int or not self.policy.trusts(v["constellation"]):
            return False
        charter = self.network.registry.charter(v["constellation"], version)
        return charter is not None and v["witness"] in charter["witnesses"]

    def note_votes(self, votes, sigil: str | None = None) -> list:
        """Remember votes seen, and keep any equivocation proof they reveal.

        Two valid votes by one witness for different transitions at one
        ``(constellation, sigil, gen)`` are a proof (SPEC §3.8). Only a proof about a
        constellation we trust, with a charter that lists the witness, is kept: a key holder
        can sign two votes for a constellation it invented. Votes that are not valid are
        ignored, and so are votes no proof could be built from (a constellation we do not
        trust, a witness its charter does not list) and, with ``sigil``, votes for any other
        sigil. The index is bounded (``VOTE_INDEX_MAX``). Returns the new proofs.
        """
        found = []
        if not isinstance(votes, list):
            return found
        for v in votes:
            try:
                key = (v["witness"], v["constellation"], v["sigil"], v["gen"])
                if not all(isinstance(x, str) for x in key[:3]) or not isinstance(v["tid"], str):
                    continue
                if (sigil is not None and v["sigil"] != sigil) or not self._indexable(v):
                    continue
                seen = self._votes.get(key)
                if seen is not None and seen["tid"] == v["tid"]:
                    self._votes.move_to_end(key)
                    continue
                if not verify_vote(v):
                    continue
                if seen is None:
                    self._votes[key] = {**model.vote_payload(v), "sig": v["sig"]}
                    while len(self._votes) > self.VOTE_INDEX_MAX:
                        self._votes.popitem(last=False)
                    continue
                proof = {"a": seen, "b": {**model.vote_payload(v), "sig": v["sig"]}}
                if self.add_proof(proof):
                    found.append(self.proofs[v["witness"]])
            except (KeyError, TypeError, RecursionError):
                continue
        return found

    def scan_votes(self, limit: int = 200) -> int:
        """Ask the home's witnesses about the input sigils of the history we hold (the newest
        ``limit``), noting every vote they show: a witness that signed two different transitions
        for one of them may show both. Returns how many sigils were asked about."""
        asked = 0
        for tid in list(self.dossier.transitions)[-limit:]:
            tx = self.dossier.transitions[tid]
            for r, (s, _g) in zip(tx["body"]["inputs"], tx["header"]["inputs"]):
                try:
                    home = self.dossier.output(r)["home"]
                except (KeyError, InvalidDossier):
                    continue
                asked += 1
                for w in self.network.witnesses(home):
                    self._status(w, s)
        return asked

    def add_proof(self, proof: dict) -> bool:
        """Keep a proof against a witness of a constellation we trust (first per witness) and
        convict the witness: its votes stop counting. False if the proof is not acceptable."""
        try:
            if not (verify_equivocation(proof, self.policy.registry) and self.policy.trusts(proof["a"]["constellation"])):
                return False
            w = proof["a"]["witness"]
            if w in self.proofs:
                return False
            self.proofs[w] = {"a": {**model.vote_payload(proof["a"]), "sig": proof["a"]["sig"]},
                              "b": {**model.vote_payload(proof["b"]), "sig": proof["b"]["sig"]}}
            self.policy.convict(self.proofs[w])
            return True
        except (KeyError, TypeError, RecursionError):
            return False

    def note_seals(self, seals) -> None:
        """Note the votes inside seals (e.g. of a received dossier)."""
        for seal in seals:
            try:
                self.note_votes(model.votes_of_seal(seal))
            except (KeyError, TypeError, RecursionError):
                continue

    def held_history(self) -> set:
        """The transitions we hold in our dossier: a payer may leave them out of the dossier
        it hands us (SPEC §6.1). Only what we still hold, never what we pruned."""
        return set(self.dossier.transitions)

    def sealed_by_succeeded_version(self, dossier: Dossier, tids) -> bool:
        """Does the ancestry of ``tids`` hold a seal by a version that was taken over?

        Such a version was succeeded without its members' cooperation (SPEC §5.5):
        its keys are retired and may have fallen into anyone's hands, so its seals
        are only as good as a deep confirmation against the successor (SPEC §9).
        """
        for seal in dossier.ancestry(tids).seals.values():
            chain = self.network.registry.chain(seal["constellation"])
            if taken_over(chain, seal["version"]):
                return True
        return False

    def deep_confirm(self, dossier: Dossier, tids) -> None:
        """Check a dossier's history against the *current* witnesses (SPEC §9).

        Seals stay valid after their charter is retired, so retired witness
        keys, colluding with an owner, could forge a seal for a sigil that was
        really consumed elsewhere. For every consumed input in the ancestry of
        ``tids`` we ask the current members of its home and require at least
        ``f + 1`` of them to report the sigil bound to the claimed transition
        at the claimed generation: at least one honest current witness vouches
        for it, and honest witnesses inherit every real binding on rotation.
        """
        anc = dossier.ancestry(tids)
        for tid, tx in anc.transitions.items():
            for r, (s, g) in zip(tx["body"]["inputs"], tx["header"]["inputs"]):
                if (s, g, tid) in self._confirmed:
                    continue
                home = dossier.output(r)["home"]
                members = self.network.registry.latest(home)
                if members is None:
                    raise InvalidDossier(f"unknown constellation {home[:12]}")
                current = set(members["witnesses"])
                p = dossier.output(r)
                seal = dossier.seals.get(model.seal_key(s, tid))
                heal = None if seal is None else {
                    "kind": "seal", "sigil": s, "gen": g, "seal": seal,
                    "parcel": {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}}
                ok = set()  # distinct current members vouching (a key listed twice counts once)
                for w in (w for ws in self._members(home)[1].values() for w in ws):
                    st = self._status(w, s)
                    if st is not None and st["tid"] == CONTESTED and heal is not None:
                        # After a rotation the evidence may not show which sibling
                        # was sealed; the seal we hold settles it (SPEC §5.2).
                        try:
                            w.release(s, heal)
                        except Rejected:
                            pass
                        st = self._status(w, s)
                    if st is None:
                        continue
                    if st["gen"] == g and st["tid"] == tid:
                        ok.add(w.pk)
                if len(ok) <= faults(len(current)):
                    raise InvalidDossier(f"deep confirmation failed for {s[:12]} in {tid[:12]}")
                self._confirmed.add((s, g, tid))

    def watch(self, dossier: Dossier, r: dict) -> dict:
        """Track a parcel we may be able to unlock under some condition (e.g. a bond)."""
        p = self.verifier.verify_parcel(dossier, r)
        self.dossier.merge(dossier.ancestry([r["tx"]]))
        self.holdings[model.parcel_id(r)] = {"ref": r, "parcel": p, "sigil": model.sigil_of(p), "gen": 0}
        return p

    def balance(self, asset: str) -> int:
        return sum(h["parcel"]["amount"] for h in self.holdings.values()
                   if h["parcel"]["asset"] == asset and keys_in(h["parcel"]["lock"]) & set(self.keys))

    # --------------------------------------------------------------- issuing

    def issue(self, name: str, supply: int, home: str | None = None, *, mint_cap: int = 0) -> str:
        """Create a new asset. Its id is the id of this genesis transition."""
        if type(supply) is not int or supply <= 0:
            raise ValueError("supply must be a positive integer")
        if type(mint_cap) is not int or mint_cap < 0:
            raise ValueError("mint cap must be a nonnegative integer")
        home = home or self.home
        a = self.address(home)
        outputs = [model.parcel(home, model.SELF_ASSET, supply, a["lock"], a["salt"])]
        if mint_cap:
            m = self.address(home)
            outputs.append(model.parcel(home, model.SELF_MINT, mint_cap, m["lock"], m["salt"]))
        b = model.body([], outputs, genesis={"name": name, "supply": supply + mint_cap})
        tid = self.dossier.add_transition(model.header([], b), b, {})
        self.dossier.add_charters(self.network.registry, [home])
        for i in range(len(outputs)):
            r = model.ref(tid, i)
            p = self.verifier.verify_parcel(self.dossier, r)
            self.holdings[model.parcel_id(r)] = {"ref": r, "parcel": p, "sigil": model.sigil_of(p), "gen": 0}
        return tid

    def mint(self, asset: str, amount: int, home: str | None = None) -> str:
        if type(amount) is not int or amount <= 0:
            raise ValueError("mint amount must be a positive integer")
        right_asset = model.MINT_PREFIX + asset
        # A failed seal (or a crash before finalise was saved) leaves a durable
        # pledge. Reuse its exact header and body, refreshing authorisations for
        # that same tid if they have expired; a new tid would equivocate.
        for tid, p in list(self.pending.items()):
            b = p["body"]
            if (b.get("memo") == "mint" and b["outputs"][0]["asset"] == asset
                    and b["outputs"][0]["amount"] == amount
                    and any(v[1] == tid for v in self.pledged.values())):
                unlocks = self.authorise(p["header"], b, p.get("extra"))
                self.seal(p["header"], b, unlocks)
                return self.finalise(p["header"], b, unlocks)
        self.release_expired_pledges()
        rights = [h for h in self.holdings.values() if h["parcel"]["asset"] == right_asset]
        if not rights:
            raise ValueError("no mint right for this asset")
        if amount > sum(h["parcel"]["amount"] for h in rights):
            raise ValueError("exceeds remaining mint cap")
        try:
            refs, cap = self.select(right_asset, amount)
        except ValueError as e:
            raise ValueError("mint right is currently pledged") from e
        a = self.address(home)
        outputs = [model.parcel(a["home"], asset, amount, a["lock"], a["salt"])]
        if cap > amount:
            m = self.address(self.dossier.output(refs[0])["home"])
            outputs.append(model.parcel(m["home"], model.MINT_PREFIX + asset, cap - amount, m["lock"], m["salt"]))
        return self.transact(refs, outputs, memo="mint")

    # --------------------------------------------------------------- spending

    @property
    def stamp_alerts(self) -> dict:
        """Witness key -> ``{state: low|exhausted, left, message}``: stamp pools that ran low or empty while
        sealing, most of all in a recovery pass. Memory only; one is dropped once its pool is refilled."""
        alerts = self._ledger.alerts
        for pk in [k for k in alerts if len(self.stamps.get(k, ())) > STAMP_LOW]:
            del alerts[pk]
        return alerts

    def release_expired_pledges(self) -> list:
        """``_release_expired_pledges`` as one recovery pass: a member that does not answer is backed off in it."""
        self._ledger.begin()
        try:
            return self._release_expired_pledges()
        finally:
            self._ledger.end()

    def _release_expired_pledges(self) -> list:
        """Settle every expired pledge; returns the sigils that are free again.

        A pledge that provably bound nothing is dropped (SPEC §4 rule 3).
        Otherwise its transition may be partly bound, so we finish it: retry
        it with a fresh authorisation of the *same* tid (rule 1), or, if it
        can never complete, abort it with a death proof (rule 2).
        """
        now = int(self.clock())
        freed, retried = [], set()
        self.top_up_seals()
        for s, (_g, tid, exp) in list(self.pledged.items()):
            if s not in self.pledged:
                continue
            if now <= exp + self.max_skew:
                # A transition we are already settling: retry it with the unlocks we hold, so
                # it completes as soon as it can (e.g. once a counter-party finished it),
                # without signing again (which would push the expiry out once more).
                if tid in self.pending and self.pending[tid].get("settling") and tid not in retried:
                    retried.add(tid)
                    self._reseal(tid)
                    if s not in self.pledged:
                        freed.append(s)
                continue
            if self._release_deferred(s, now):
                continue
            if self.unpledge_if_unbound(s):
                # Only once no input is pledged to it any more: another input of the same
                # transition may still be bound (e.g. a swap whose kill switch never reached a
                # witness), and without the pending transition it could never be settled.
                if not any(p[1] == tid for p in self.pledged.values()):
                    self.pending.pop(tid, None)
                freed.append(s)
            elif self._release_waiting(s, now):
                continue   # only silent members stand between us and a final certificate: ask them again first
            elif tid in self.pending:
                self._settle(tid)
                if s not in self.pledged:
                    freed.append(s)
            elif self._abort_unrecorded(s):
                freed.append(s)
        return freed

    def _abort_unrecorded(self, sigil: str) -> bool:
        """A pledge with no pending entry (a wallet state that lost it) of a transition that may be dead:
        no certificate can free it (none can be had without the header, nor for a transition a member ever
        held), so take the header from the members that voted or mirrored it (STATUS with ``gen``, SPEC
        §5.3) and abort it with a death proof (rule 2). True if the coin is free."""
        pledge = self.pledged.get(sigil)
        h = next((h for h in self.holdings.values() if h["sigil"] == sigil), None)
        if pledge is None or h is None:
            return False
        gen, tid, _expires = pledge
        home = h["parcel"]["home"]
        entries = list(self.network.witnesses(home))
        entries += list(self.network.committee(home)) if hasattr(self.network, "committee") else []
        for w in entries:
            st = self._status(w, sigil, gen)
            auths = st.get("auths") if st is not None else None
            for a in auths if isinstance(auths, list) else []:
                try:
                    header = a["auth"]["header"]
                    if model.transition_id(header) != tid:   # the hash says it is the one we signed
                        continue
                except (KeyError, TypeError, ValueError, AttributeError):
                    continue
                try:
                    return sigil in self.abort(header)
                except ValueError:
                    return False   # not provably dead (yet)
        return False

    def _settle(self, tid: str) -> None:
        """Complete a pending transition, or abort it if it is provably dead."""
        p = self.pending[tid]
        p["settling"] = True
        header, body = p["header"], p["body"]
        try:
            self.abort(header)
            return
        except ValueError:
            pass  # not provably dead: try to complete it
        if self._missing_unlocks(p):
            # We could never record this transition (a holder verifies every owner's unlock),
            # so we do not sign or bind for it again: once our pledges expire it is released
            # or aborted (our kill switch spent elsewhere is its death proof), and a party
            # holding every unlock can still finish it and hand it over (accept_completed).
            return
        try:
            # The other parties' unlocks of a multi-party transition (cosign) re-seal their
            # inputs: a witness already bound to this tid votes again on them even once expired.
            unlocks = {**p.get("others", {}), **self.authorise(header, body, p.get("extra"))}
            self.seal(header, body, unlocks, again=True)
        except (SealFailed, ValueError):
            return  # still in limbo (or refused for now); a later call tries again
        self.finalise(header, body, unlocks)
        self.completed.append(tid)

    def _reseal(self, tid: str) -> None:
        """Seal a pending transition again with the unlocks already signed (no new pledge)."""
        p = self.pending[tid]
        if self._missing_unlocks(p):
            return
        unlocks = {**p.get("others", {}), **p.get("mine", {})}
        try:
            self.seal(p["header"], p["body"], unlocks, again=True)
        except (SealFailed, ValueError):
            return
        self.finalise(p["header"], p["body"], unlocks)
        self.completed.append(tid)

    def _missing_unlocks(self, p: dict) -> bool:
        """Does a pending transition consume another party's input whose unlock we lack?
        (Lost, e.g., in a crash before a ``cosign`` was saved.)"""
        mine = {h["sigil"] for h in self.holdings.values()}
        others = p.get("others", {})
        return any(s not in mine and s not in others for s, _g in p["header"]["inputs"])

    def cosign(self, header: dict, unlocks: dict) -> None:
        """Keep the other parties' unlocks of a multi-party transition we authorised.

        Without them a transition interrupted after every input was bound could never be
        re-sealed by us (only the owner of an input can unlock it), and with no death proof
        possible it could never be aborted either: our inputs would stay pledged for good.
        """
        tid = model.transition_id(header)
        p = self.pending.get(tid)
        if p is None:
            return
        mine = {h["sigil"] for h in self.holdings.values()}
        others = dict(p.get("others", {}))
        others.update({s: u for s, u in unlocks.items() if s not in mine})
        p["others"] = others
        if self.on_pledge is not None:
            self.on_pledge(self)

    def refresh(self, sigils=None) -> list:
        """Move each coin at ``REFRESH_GEN`` or above to a fresh address of our own.

        A coin aborted that often would soon reach MAX_GEN, where no witness binds it
        again and the funds are stuck. The move is an ordinary spend to ourselves (a kill
        switch comes back as the new kill switch); if it fails, the coin keeps its pledge
        and is settled like any other. It runs only where asked: ``abort`` refreshes the
        coins it released, and an application (the CLI before each payment) calls it.
        ``sigils`` limits it to those coins. Returns the sigils moved.
        """
        moved = []
        busy = {s for p in self.pending.values() for s, _g in p["header"]["inputs"]}
        for h in list(self.holdings.values()):
            s, p = h["sigil"], h["parcel"]
            if (sigils is not None and s not in sigils) or h["gen"] < self.REFRESH_GEN or h["gen"] >= MAX_GEN:
                continue
            if s in self.pledged or s in busy:
                continue
            if p["lock"].get("op") != "sig" or p["lock"].get("pk") not in self.keys:
                continue  # only a coin we can unlock alone
            a = self.address(p["home"])
            out = model.parcel(p["home"], p["asset"], p["amount"], a["lock"], a["salt"])
            try:
                hd, bd, _ = self.prepare([h["ref"]], [out], memo="refresh")
                unlocks = self.authorise(hd, bd, release_kill=True)
                try:
                    self.seal(hd, bd, unlocks)
                except SealFailed:
                    self.unpledge_if_unbound(s)
                    raise
                self.finalise(hd, bd, unlocks)
            except (SealFailed, ValueError):
                continue
            moved.append(s)
        return moved

    def select(self, asset: str, amount: int) -> tuple[list, int]:
        self.release_expired_pledges()
        picked, total = [], 0
        for h in sorted(self.holdings.values(), key=lambda h: -h["parcel"]["amount"]):
            if h["parcel"]["asset"] == asset and h["parcel"]["lock"]["op"] == "sig" and h["sigil"] not in self.pledged:
                picked.append(h["ref"])
                total += h["parcel"]["amount"]
                if total >= amount:
                    return picked, total
        raise ValueError(f"{self.name}: insufficient funds")

    def payment_outputs(self, asset: str, amount: int, to_address: dict) -> tuple[list, list]:
        if type(amount) is not int or amount <= 0:
            raise ValueError("payment amount must be a positive integer")
        refs, total = self.select(asset, amount)
        outputs = [model.parcel(to_address["home"], asset, amount, to_address["lock"], to_address["salt"])]
        if total > amount:
            c = self.address()
            outputs.append(model.parcel(c["home"], asset, total - amount, c["lock"], c["salt"]))
        return refs, outputs

    def payment_outputs_many(self, asset: str, pays: list, *, refs: list | None = None,
                             change_home: str | None = None) -> tuple[list, list]:
        """Inputs and outputs of one transition paying several addresses: ``pays`` is a list of
        ``(address, amount)``. The payments are outputs ``0..len(pays)-1`` in order, followed by at
        most one change output (at ``change_home``, default our home). ``refs`` names the inputs to
        use instead of selecting them (they must cover the total)."""
        if not pays or any(type(a) is not int or a <= 0 for _addr, a in pays):
            raise ValueError("payment amounts must be positive integers")
        total = sum(a for _addr, a in pays)
        if refs is None:
            refs, held = self.select(asset, total)
        else:
            parcels = [self.dossier.output(r) for r in refs]
            if any(p["asset"] != asset for p in parcels):
                raise ValueError("inputs must all be of the paid asset")
            held = sum(p["amount"] for p in parcels)
            if held < total:
                raise ValueError(f"{self.name}: insufficient funds")
        outputs = [model.parcel(addr["home"], asset, a, addr["lock"], addr["salt"]) for addr, a in pays]
        if held > total:
            c = self.address(change_home)
            outputs.append(model.parcel(c["home"], asset, held - total, c["lock"], c["salt"]))
        return refs, outputs

    def pay(self, to: "Wallet", asset: str, amount: int, home: str | None = None) -> str:
        """Pay ``to``; the recipient chooses where the parcel lives (``home``)."""
        if type(amount) is not int or amount <= 0:
            raise ValueError("payment amount must be a positive integer")
        addr = to.address(home)
        refs, outputs = self.payment_outputs(asset, amount, addr)
        tid = self.transact(refs, outputs)
        self.represent_releases([tid])   # a successor may hold a coin of this history contested
        to.receive(self.dossier.ancestry([tid], have=to.held_history()), [model.ref(tid, 0)])
        if self.auto_prune:
            self.prune()
        return tid

    def prune(self) -> int:
        """Drop history no longer needed: keep only the ancestry of what we hold, of pending
        and aborted transitions and of completed ones not yet handed out (and every charter).

        Call it after a payment's dossier was handed over: a transition paid away in full
        leaves no holding, so its own history goes. Returns how many transitions went.
        """
        keep = {h["ref"]["tx"] for h in self.holdings.values()}
        keep |= {r["tx"] for p in self.pending.values() for r in p["body"]["inputs"]}
        keep |= set(self.completed)
        keep = {t for t in keep if t in self.dossier.transitions}
        kept = self.dossier.ancestry(keep)
        kept.charters = self.dossier.charters
        # Seals of transitions we still hold (e.g. abort evidence for pending ones) stay too.
        for key, seal in self.dossier.seals.items():
            if seal["tid"] in kept.transitions or seal["tid"] in self.pending:
                kept.seals.setdefault(key, seal)
        dropped = len(self.dossier) - len(kept)
        self.dossier = kept
        return dropped

    def prepare(self, refs: list, outputs: list, memo: str = "", gens: dict | None = None) -> tuple[dict, dict, str]:
        """Build a transition. ``gens`` gives generations of inputs we do not hold."""
        b = model.body(refs, outputs, memo=memo)
        sigils = []
        for r in refs:
            s = model.sigil_of(self.dossier.output(r))
            h = self.holdings.get(model.parcel_id(r))
            sigils.append([s, h["gen"] if h else (gens or {}).get(s, 0)])
        hd = model.header(sigils, b)
        return hd, b, model.transition_id(hd)

    def authorise(self, header: dict, body: dict, extra: dict | None = None, *,
                  release_kill: bool = False, expires: int | None = None) -> dict:
        """Sign for our own inputs. Refuses to ever sign two spends of one sigil.

        Each authorisation expires ``pledge_ttl`` seconds from the moment of signing (or at
        ``expires``, when the caller fixed it: a bond claim carries auditor signatures that bind
        that exact value): no witness will newly bind the sigil for it after that.
        Re-authorising the same transition is allowed and extends the expiry. The expiry is
        fixed only after the members have been asked, so one that does not answer costs no part
        of the authorisation's lifetime.

        An authorisation a witness would refuse as too large (SPEC §5.1 step 2a) is never signed.

        We sign only what we have checked: the header commits to ``body``,
        every input we hold sits at its own position with its own sigil and
        our current generation, and no other live pledge or binding exists.

        Kill-switch inputs (see ``kill_switch``) are not signed unless
        ``release_kill``: in a multi-party transition a party withholds its kill
        switch until it has seen the other parties' inputs bound, so a party
        that stalls can always be answered with a death proof (``abort``).
        """
        tid = model.transition_id(header)
        if (not isinstance(header.get("inputs"), list) or not isinstance(body.get("inputs"), list)
                or header.get("body") != model.body_hash(body)
                or len(header["inputs"]) != len(body["inputs"])):
            raise ValueError("header does not commit to this body")
        if expires is not None and (type(expires) is not int or expires <= 0):
            raise ValueError("expires must be a positive integer time")
        ours = []
        for r, (s, g) in zip(body["inputs"], header["inputs"]):
            h = self.holdings.get(model.parcel_id(r))
            if h is None:
                continue
            if [s, g] != [h["sigil"], h["gen"]]:
                raise ValueError("header names our input with the wrong sigil or generation")
            self._check_size(header, h, (extra or {}).get(s, {}), expires)
            prior = self.pledged.get(s)
            if prior is not None and prior[1] != tid and self.unpledge_if_unbound(s):
                prior = None  # the earlier pledge expired and provably bound nothing
            if prior is not None and prior[1] != tid:
                raise ValueError("refusing to equivocate: sigil already pledged")
            if prior is None and self._bound_elsewhere(h, tid):
                # A pledge we lost (e.g. a crash before it was saved): some
                # member already holds a binding or vote at this generation.
                raise ValueError("refusing to equivocate: sigil is already bound to another transition")
            ours.append((r, s, g, h))
        if expires is None:     # fixed last: the checks above may have waited out a silent member
            expires = int(self.clock()) + self.pledge_ttl
        unlocks = {}
        for r, s, g, h in ours:
            if s in self.kill_switches and not release_kill and (prior := self.pledged.get(s)) is None:
                continue  # withheld: no unlock and no pledge yet
            if s in self.kill_switches and not release_kill and prior[1] != tid:
                continue  # pledged elsewhere: never signed for this transition
            prior = self.pledged.get(s)
            u = locks.empty_unlock(expires)
            for pk in keys_in(h["parcel"]["lock"]) & set(self.keys):
                u["sigs"][pk] = sign_unlock(self.keys[pk], s, tid, expires)
            unlocks[s] = locks.merge_unlocks(u, (extra or {}).get(s, {}))
            # An earlier authorisation of this tid may still be in flight:
            # the pledge lasts until the latest one we ever signed expires.
            keep = prior[2] if prior is not None and prior[:2] == (g, tid) else expires
            self.pledged[s] = (g, tid, max(keep, expires))
            self._forget_release(s, g, tid)  # signed again: live, no longer a released one
        if ours:
            prev = self.pending.get(tid, {})
            self.pending[tid] = {"header": header, "body": body, "extra": extra,
                                 "mine": {**prev.get("mine", {}), **unlocks}}
            for k in ("others", "settling"):
                if k in prev:
                    self.pending[tid][k] = prev[k]
            if self.on_pledge is not None:
                self.on_pledge(self)
        return unlocks

    def _check_size(self, header: dict, h: dict, extra: dict, expires: int | None) -> None:
        """Refuse, before anything is signed or recorded, to authorise what no witness would take: the
        authorisation of holding ``h`` in ``header``, as it will be sent, longer than MAX_AUTH_BYTES
        (SPEC §5.1 step 2a). A pledge of it could be neither sealed nor released (UNHELD refuses it too)."""
        parcel = h["parcel"]
        unlock = locks.empty_unlock(int(self.clock()) + self.pledge_ttl if expires is None else expires)
        for pk in keys_in(parcel["lock"]) & set(self.keys):
            unlock["sigs"][pk] = "0" * 128       # as long as a signature
        auth = {"home": parcel["home"], "lock": parcel["lock"], "salt": parcel["salt"],
                "unlock": locks.merge_unlocks(unlock, extra), "header": header}
        if _too_big(auth, MAX_AUTH_BYTES) is not False:
            raise ValueError(f"authorisation too large: home, lock, salt, header and unlock may be at most "
                             f"{MAX_AUTH_BYTES} bytes encoded")

    def _forget_release(self, sigil: str, gen: int, tid: str) -> None:
        rec = self.released.get(sigil)
        if rec is not None and tid in rec.get(gen, {}):
            del rec[gen][tid]
            if not rec[gen]:
                del rec[gen]
            if not rec:
                del self.released[sigil]

    FALSE_REPORTS_KEPT = 64

    def _note_false_report(self, w, sigil: str, gen: int, tid: str, why: str) -> None:
        """Keep (and log) a member's report that its own evidence disproves: a proof it is faulty."""
        rec = {"witness": w.pk, "sigil": sigil, "gen": gen, "tid": tid, "why": why}
        if rec not in self.false_reports:
            self.false_reports.append(rec)
            del self.false_reports[:-self.FALSE_REPORTS_KEPT]
            log.warning("witness %s reported %s at gen %d for %s with %s", w.pk[:12], sigil[:12], gen, tid[:12], why)

    def _bound_elsewhere(self, h: dict, tid: str) -> bool:
        """Is our coin bound, at our generation, to a transition other than ``tid``? (SPEC §4 rule 3)

        Asked when we hold no pledge for it (a pledge lost in a crash, a backup, a release). Every
        report of a binding or vote for another transition is classified by the evidence the member
        returns with it (SPEC §4 rule 3b): *valid* (an owner authorisation of exactly that
        ``(sigil, gen, tid)``: a real authorisation exists, the member may be honest), *invalid* (it
        names evidence that does not verify: proof the member is faulty, so the report counts for
        nothing and is kept in ``false_reports``), or *none*. A valid report blocks, and so does one
        with none unless the home is in ``evidence_required``. Two kinds of report are set aside
        (rule 3a): one of a transition we released ourselves (``unpledge_if_unbound``: its
        authorisation had expired with margin and every member answered "not bound") when the home's
        charter is the one the release was made under, and, for a required home, one with no
        evidence. Set-aside reports are honoured only when every report is of one of these kinds
        and the members that made them, plus the members that did not answer, number at most f: no
        honest member holds a released transition, a sealed one has more than f honest voters that
        all show it, and an honest member holding any other binding returns its evidence (a valid
        report, which blocks). A contested record blocks unless it is disproved or, for a required
        home, has no evidence at all.
        """
        s, g = h["sigil"], h["gen"]
        home = h["parcel"]["home"]
        charter = self.network.registry.latest(home)
        # Evidence-less reports are set aside (rule 3b) for a home the holder declared evidence-required
        # and for one whose charter declares that every member serves evidence (SPEC §3.7).
        required = home in self.evidence_required or (charter is not None and serves_evidence(charter))
        # A release made under this charter or any earlier version of the same constellation (rule 3a):
        # what the successor's members inherited by ADOPT shows up in their own reports and is counted.
        lineage = {charter_hash(c["body"]) for c in self.network.registry.chain(home)}
        released = self.released.get(s, {}).get(g, {})
        answered: set = set()
        set_aside: set = set()
        for w in self.network.all_witnesses(home):
            st = None if w.pk in self.network.down else self._status(w, s, g)
            if st is None:
                continue
            answered.add(w.pk)
            claims = [a for a in (st.get("auths") or []) if isinstance(a, dict)]
            seen = []
            if st["gen"] == g and st["tid"] not in (None, tid):
                seen.append(st["tid"])
            seen += [v["tid"] for v in st["votes"] if v["gen"] == g and v["tid"] != tid and v["tid"] not in seen]
            for x in seen:
                if x == CONTESTED:   # candidates, of any generation, each with its own evidence
                    mine = [a for a in claims if a.get("tid") != CONTESTED]
                    ok = any(verify_status_auth(s, a.get("gen"), a.get("tid"), a) for a in mine)
                    if mine and not ok:
                        self._note_false_report(w, s, g, x, "no valid authorisation for any candidate")
                        continue
                else:
                    mine = [a for a in claims if a.get("tid") == x and a.get("gen") == g]
                    ok = any(verify_status_auth(s, g, x, a) for a in mine)
                    if mine and not ok:
                        self._note_false_report(w, s, g, x, "an authorisation that does not verify")
                        continue
                if charter is None:
                    return True
                if x != CONTESTED and released.get(x) in lineage:
                    set_aside.add(w.pk)           # rule 3a: a released transition
                elif ok or not required:
                    return True                   # a real authorisation, or no evidence where it is not required
                else:
                    set_aside.add(w.pk)           # rule 3b: no evidence where it is required
        if not set_aside:
            return False
        silent = set(charter["witnesses"]) - answered
        return len(set_aside) + len(silent) > faults(len(charter["witnesses"]))

    def seal(self, header: dict, body: dict, unlocks: dict, only=None, *, again: bool = False) -> list:
        """Seal the inputs of a transition (all of them, or the sigils in ``only``). ``again``: it has been sent
        before, so members that require stamps are asked for the votes they already hold (``request_seal``)."""
        seals, failed = [], None
        # Only a multi-party transition goes on past a failed input (see below); a transition of
        # ours alone stops at once, binding nothing more to a tid that may never complete.
        mine = {h["sigil"] for h in self.holdings.values()}
        multi = any(s not in mine for s, _g in header["inputs"])
        for r, (s, _g) in zip(body["inputs"], header["inputs"]):
            if only is not None and s not in only:
                continue
            p = self.dossier.output(r)
            self._represent_release(s, p["home"], _g)
            req = {"sigil": s, "header": header, "home": p["home"], "lock": p["lock"],
                   "salt": p["salt"], "unlock": unlocks.get(s, locks.empty_unlock())}
            try:
                seals.append(request_seal(self.network, req, self._stamp_for, self.policy.convicted, self._ledger,
                                          again=again))
                self.note_seals(seals[-1:])
                self._note_thin(seals[-1], req)
            except SealFailed as e:
                self.note_votes(e.votes + e.conflicts)
                # Go on with the other inputs, and fail at the end: binding the inputs we can
                # unlock lets a counter-party finish the transition (e.g. a swap whose other
                # party lost our kill switch's unlock in a crash), instead of both waiting.
                if not multi:
                    raise
                if failed is None:
                    failed = e
        if failed is not None:
            raise failed
        for seal in seals:
            self.dossier.add_seal(seal)
        return seals

    THIN_KEPT = 64   # seals ``top_up_seals`` keeps track of

    def _note_thin(self, seal: dict, req: dict) -> None:
        """Remember a seal that some member of its version did not vote for yet."""
        ch = self.network.registry.charter(seal["constellation"], seal["version"])
        if ch is None or len(seal["votes"]) >= len(ch["witnesses"]):
            return
        self._thin_seals[model.seal_key(seal["sigil"], seal["tid"])] = req
        while len(self._thin_seals) > self.THIN_KEPT:
            self._thin_seals.popitem(last=False)

    def top_up_seals(self) -> int:
        """Ask the members that missed a seal of ours to vote while their authorisation is live.

        A seal is valid with a quorum, but a quorum that needed a member's vote later convicted
        of equivocation (SPEC §3.6) is no seal for a holder that knows the proof, and a member that
        missed the vote cannot bind on the authorisation once it expired (SPEC §5.1). A member that
        was only restarting is back within the authorisation's life, so the missing votes are
        collected here, member by member, never replacing a vote already in the seal. For a home
        with a successor committee the request carries fresh mirror acks, as when sealing (SPEC
        §5.5): without them a member that missed the vote cannot create one. This only
        narrows the window: after the expiry a holder repairs a short seal with the seal itself as
        evidence of a late bind (SPEC §5.1 step 4a, ``reinforce_seals``).
        Returns the number of votes added. Best effort, bounded, memory only.
        """
        added, now = 0, int(self.clock())
        for key, req in list(self._thin_seals.items()):
            seal = self.dossier.seals.get(key)
            pledge = self.pledged.get(req["sigil"])
            # Only for a transition we still stand behind: completed, or our live pledge. One we
            # aborted (a death proof moved the coin on a generation) must never gain a binding.
            live = seal is not None and (seal["tid"] in self.dossier.transitions
                                         or (pledge is not None and pledge[:2] == (seal["gen"], seal["tid"])))
            # Strictly inside the authorisation's life on our own clock (no skew margin): a request
            # sent now is then no later than the original one could have been, so the sweep of
            # ``unpledge_if_unbound`` (which waits for ``expires + max_skew``) always sees its
            # binding, and the pledge is held for as long as one could still be made.
            life = req["unlock"].get("expires", 0)
            if seal is not None and pledge is not None and pledge[:2] == (seal["gen"], seal["tid"]):
                life = min(life, pledge[2])
            if not live or now > life:
                del self._thin_seals[key]
                continue
            have = {v["witness"] for v in seal["votes"]}
            new = []
            acks = None   # the home's mirror acks, collected for the first member we have to send a SPEND
            for w in self.network.witnesses(req["home"]):
                if w.pk in have or self._ledger.skip(w):
                    continue
                v = None
                if getattr(w, "stamps", None) is not None:
                    # It may have voted and the answer been lost: STATUS costs no stamp (PAID_STAMPS 17).
                    try:
                        v = _stored_vote(w.status(seal["sigil"]), w.pk, req, seal["tid"], seal["gen"], seal["version"])
                    except Rejected as e:
                        self._ledger.outcome(w, None, e)
                        continue
                if v is None:
                    if acks is None:
                        # A member of a home with a successor committee creates a vote only with them (SPEC §5.5).
                        acks = mirror_acks(self.network, req)
                    r = dict(req, mirror=acks) if acks else dict(req)
                    stamp = self._stamp_for(w)
                    if stamp is not None:
                        r["stamp"] = stamp
                    try:
                        v = w.spend(r)
                    except Rejected as e:
                        self._ledger.outcome(w, stamp, e)
                        continue
                    self._ledger.outcome(w, stamp, None)
                if (verify_vote(v) and v["sigil"] == seal["sigil"] and v["tid"] == seal["tid"]
                        and v["gen"] == seal["gen"] and v["constellation"] == seal["constellation"]
                        and v["version"] == seal["version"]):
                    new.append(v)
            if new:
                fuller = dict(seal, votes=seal["votes"] + [{"witness": v["witness"], "time": v["time"],
                                                           "sig": v["sig"]} for v in new])
                if verify_seal(fuller, self.network.registry):
                    self.dossier.seals[key] = fuller
                    added += len(new)
                    self.note_seals([fuller])
            ch = self.network.registry.charter(seal["constellation"], seal["version"])
            if ch is None or len(have) + len(new) >= len(ch["witnesses"]):
                del self._thin_seals[key]
        return added

    # The most seals one receipt may ask the home's witnesses to vote for again.
    REINFORCE_MAX = 32

    def reinforce_seals(self, tids, dossier: Dossier | None = None) -> set:
        """Replace seals in the ancestry of ``tids`` that lost their quorum by fresh ones.

        Returns the keys (``model.seal_key``) of the seals replaced in ``dossier`` (default:
        our own). A seal counts the votes of witnesses not convicted (SPEC §3.6). One that
        reached its quorum with the vote of a witness convicted since (a Byzantine member
        that equivocated for someone else) is no seal for a holder that knows the proof, and
        never recovers by itself: the payment is refused for good. The remedy is a fresh seal:
        the members of the home's current version vote again for the binding they hold, a
        member of a successor version too (it adopted the binding, SPEC §5.4) and after the
        authorisation's expiry (SPEC §4.2); a member that never bound the transition binds it
        now, on the evidence of the short seal itself (SPEC §5.1 step 4a). Anyone holding the
        dossier can ask: the spend request is the payer's own, from the dossier's unlocks. Only a seal that has its
        quorum when no witness is excluded is retried (a forged seal costs nobody a request),
        at most ``REINFORCE_MAX`` of them, and a fresh seal is kept only if it verifies under
        our own policy, so nothing we would not accept is ever stored. One that cannot be
        strengthened now (too few members hold the binding, a member is away) stays: call
        again later.

        Only the members whose votes the held seal lacks are asked, and a stamped member that holds its vote
        already is read with STATUS, so no stamp goes on a vote that exists (PAID_STAMPS section 17). A wallet
        with no stamp sends the request without one; a member that never bound may take it on the seal
        (SPEC §5.1 step 4b).
        """
        dossier = self.dossier if dossier is None else dossier
        fixed: set = set()
        reg, convicted = self.network.registry, self.policy.convicted
        for tid, tx in dossier.ancestry(tids).transitions.items():
            for r, (s, _g) in zip(tx["body"]["inputs"], tx["header"]["inputs"]):
                key = model.seal_key(s, tid)
                seal = dossier.seals.get(key)
                if seal is None or not verify_seal(seal, reg) or verify_seal(seal, reg, convicted):
                    continue
                if len(fixed) >= self.REINFORCE_MAX:
                    return fixed
                try:
                    p = dossier.output(r)
                    # ``seal`` is the evidence of a late bind (SPEC §5.1 step 4a): a member that never
                    # bound the transition may bind it after the authorisation expired, because a
                    # quorum already did (it is the very seal that lost its quorum with the conviction).
                    req = {"sigil": s, "header": tx["header"], "home": p["home"], "lock": p["lock"],
                           "salt": p["salt"], "unlock": tx["unlocks"][s], "seal": seal}
                    # The votes it holds stand: only the other members are asked (PAID_STAMPS 17).
                    fresh = request_seal(self.network, req, self._stamp_for, convicted, self._ledger,
                                         again=True, held=seal)
                except SealFailed as e:
                    self.note_votes(e.votes + e.conflicts)
                    continue
                except (KeyError, TypeError, AttributeError, IndexError, ValueError, InvalidDossier):
                    continue
                dossier.add_seal(fresh)
                self.note_seals([fresh])
                fixed.add(key)
        return fixed

    def accept_completed(self, dossier: Dossier, tid: str) -> str:
        """Finish a pending transition from a counter-party's dossier holding it complete.

        A multi-party transition needs every owner's unlock in the dossier. If ours lost one
        (e.g. a crash before a ``cosign`` was saved), the other party, which holds them all,
        completes the transition (our ``seal`` still binds our inputs for it) and hands it over:
        it is verified like any received history before we record it.
        """
        if tid not in self.pending:
            raise ValueError("no such pending transition")
        try:
            anc = dossier.ancestry([tid])
        except (KeyError, TypeError, AttributeError) as e:
            raise InvalidDossier(f"dossier does not hold transition {str(tid)[:12]}") from e
        view = Dossier()
        view.merge(self.dossier)
        view.merge(anc)
        try:
            self.verifier.verify_transition(view, tid)
            ours = [o for o in anc.transitions[tid]["body"]["outputs"] if model.sigil_of(o) in self.issued]
        except (KeyError, TypeError, ValueError, AttributeError) as e:
            raise InvalidDossier(f"malformed transition: {e}") from e
        # Deep confirmation as for a receipt (SPEC §9): large amounts, or history a succeeded
        # version sealed.
        totals: dict = defaultdict(int)
        for o in ours:
            totals[o["asset"]] += o["amount"] if isinstance(o.get("amount"), int) else 0
        if ((self.deep_threshold is not None and any(v >= self.deep_threshold for v in totals.values()))
                or (self.deep_after_succession and self.sealed_by_succeeded_version(view, [tid]))):
            self.deep_confirm(view, [tid])
        self.dossier.merge(anc)
        tx = anc.transitions[tid]
        return self.finalise(tx["header"], tx["body"], tx["unlocks"])

    def finalise(self, header: dict, body: dict, unlocks: dict) -> str:
        """Record a sealed transition and update holdings."""
        tid = self.dossier.add_transition(header, body, unlocks)
        self.pending.pop(tid, None)
        for s, _g in header["inputs"]:
            if s in self.aborted:
                # Kept, as a spent sigil's: the payment's history may still be refused by a payee
                # (a successor found the record contested) until the proof is shown again.
                self.aborted[s]["spent"] = True
        spent = [s for s, a in self.aborted.items() if a.get("spent")]
        for s in spent[:max(0, len(spent) - self.ABORTED_KEPT)]:
            del self.aborted[s]
        homes = {o["home"] for o in body["outputs"]} | {self.dossier.output(r)["home"] for r in body["inputs"]}
        self.dossier.add_charters(self.network.registry, homes)
        # A kill switch we spend comes back as a unit of the same asset: that unit is the kill
        # switch from now on, and the spent one is forgotten.
        kill_assets = set()
        for r, (s, _g) in zip(body["inputs"], header["inputs"]):
            if s in self.kill_switches:
                kill_assets.add(self.dossier.output(r)["asset"])
                self.kill_switches.discard(s)
        for r, (s, _g) in zip(body["inputs"], header["inputs"]):
            self.holdings.pop(model.parcel_id(r), None)
            self.spent.add(s)
            # A consumed sigil can never be signed for again (it is no longer held, and
            # ``spent`` keeps it from being credited): its pledge has nothing left to guard.
            self.pledged.pop(s, None)
            self.released.pop(s, None)
            self.releasing.pop(s, None)
        # A coin of an unfinished release was consumed (by it or by another spend): nothing left to complete.
        for t, rec in list(self.unfinished.items()):
            if any(s in self.spent for s, _g in rec["header"]["inputs"]):
                del self.unfinished[t]
        for i, o in enumerate(body["outputs"]):
            if model.sigil_of(o) in self.issued:
                r = model.ref(tid, i)
                p = self.dossier.output(r)
                self.holdings[model.parcel_id(r)] = {"ref": r, "parcel": p, "sigil": model.sigil_of(p), "gen": 0}
                if p["asset"] in kill_assets and p["amount"] == 1:
                    self.kill_switches.add(model.sigil_of(p))
        if self.auto_settle:
            self.settle(header, body)
        return tid

    def settlement(self, header: dict, body: dict) -> dict | None:
        """The settlement certificate of a completed transition (SPEC §3.12), or None
        while some input's seal is missing from our dossier."""
        tid = model.transition_id(header)
        inputs = []
        for r, (s, _g) in zip(body["inputs"], header["inputs"]):
            seal = self.dossier.seals.get(model.seal_key(s, tid))
            if seal is None:
                return None
            p = self.dossier.output(r)
            inputs.append({"parcel": {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}, "seal": seal})
        return {"header": header, "inputs": inputs} if inputs else None

    def settle(self, header: dict, body: dict) -> int:
        """Show every witness of every input's home that the transition is complete
        (SPEC §5.7), so they can settle and later checkpoint its inputs. Best effort:
        a witness that does not answer just keeps the full record. Returns how many
        witnesses settled something."""
        cert = self.settlement(header, body)
        if cert is None:
            return 0
        homes = {e["parcel"]["home"] for e in cert["inputs"]}
        chains = {c: self.network.registry.chain(c) for c in homes if self.network.registry.chain(c)}
        n = 0
        for home in homes:
            for w in self.network.witnesses(home):
                if len(chains) > 1 and hasattr(w, "gossip"):
                    try:  # the seals of the other homes verify against their charters
                        w.gossip({"charters": chains})
                    except (Rejected, ValueError, KeyError, TypeError):
                        pass
                try:
                    n += bool(w.settle(cert).get("settled"))
                except (Rejected, AttributeError):
                    continue
        return n

    def transact(self, refs: list, outputs: list, *, extra_unlocks: dict | None = None, memo: str = "") -> str:
        # Witnesses attest only sigils and a body hash. Validate what that hash
        # commits to before any owner signature or irreversible binding leaves.
        check_transfer_values(self.dossier, refs, outputs)
        self.top_up_seals()   # members that missed an earlier seal of ours are back by now, perhaps
        header, body, _ = self.prepare(refs, outputs, memo)
        unlocks = self.authorise(header, body, extra_unlocks)
        try:
            self.seal(header, body, unlocks)
        except SealFailed:
            for s, _g in header["inputs"]:
                self.unpledge_if_unbound(s)
            raise
        return self.finalise(header, body, unlocks)

    def unpledge_if_unbound(self, sigil: str) -> bool:
        """Drop a pledge only once it is provably dead (SPEC §4).

        That needs both: our authorisation has expired with margin for clock
        skew (``now > expires + max_skew``), so no delayed request can still
        newly bind the sigil; and every member of the home answered and
        none holds a binding or vote for it (or a contested record, of which it may
        be a candidate), nor (with a successor committee) does any standby member
        hold it in its mirror log. The wallet then leaves a release certificate with all
        of them (``_certify``). Each of them must also say that it serves the home's
        current version (asked before its STATUS): one that has not adopted or entered
        standby yet may still be handed the binding.

        "Every member" means one answer from each distinct key of the home's
        *current* charter: an entry for a retired key, or a second entry for one
        member, never stands in for a member that did not answer.

        "Current" is checked, not assumed: our registry may be behind the home (a
        rotation or takeover we have not learned yet), and members of a version that
        handed over answer from their own records, which do not show what its
        successor bound before our authorisation expired. So every member must
        answer as a member of exactly the version we checked, and at most f of them
        (and at most f_k standby members) may report having signed a successor: a
        successor needs a quorum of signers, of which more than f are honest.
        Otherwise we keep the pledge until we learn the successor (issue #81).
        """
        pledge = self.pledged.get(sigil)
        h = next((h for h in self.holdings.values() if h["sigil"] == sigil), None)
        if pledge is None or h is None:
            return False
        gen, tid, expires = pledge
        if int(self.clock()) <= expires + self.max_skew:
            return False  # a request still in flight could bind it
        home = h["parcel"]["home"]
        prog = self._progress(sigil, pledge)   # ``waiting`` stays set only if nothing but silence stops us
        # A wallet that missed a rotation would ask the retired members, which answer "nothing
        # bound" for what the current ones voted: learn the newest charter before the sweep.
        # A refresh that fails changes nothing here: the sweep below also refuses while any
        # member answers that its version is retired, whatever the registry says.
        refresh = getattr(self.network, "refresh_charters", None)
        if refresh is not None:
            try:
                refresh(home)
            except (Rejected, OSError):
                pass
        charter = self.network.registry.latest(home)
        if charter is None:
            return False
        keys, members = self._members(home, reachable=False)
        if not keys or set(members) != keys:
            return False  # some current member is not even listed
        # A listed entry outside the current charter (a retired member, during or after a
        # rotation) does not count as an answer, but one that does answer must be clean too:
        # it may hold a vote the current members have not inherited yet.
        for w in self.network.all_witnesses(home):
            if w.pk in keys or w.pk in self.network.down:
                continue
            st = self._status(w, sigil)
            if st is not None and _may_hold(st, gen, tid):
                return self._release_blocked(prog)
        version = charter["version"]
        frozen = set()  # distinct member keys reporting that they froze for a successor
        for ws in members.values():
            for w in ws:  # every entry claiming the key must answer, and none may hold it
                if w.pk in self.network.down or not self._serves(w, home, charter["version"]):
                    return False  # unreachable, or not (yet) a member of this version: ADOPT may still hand it the binding
                st = self._status(w, sigil)
                if st is None:
                    return False  # unreachable: it might hold a vote
                if st["tid"] == CONTESTED and st["gen"] >= gen:
                    return self._release_blocked(prog)  # ``tid`` may be a candidate, not shown here (SPEC §5.4)
                handed = _handed_over(st, version, "frozen")
                if handed is None:
                    return False  # another version, or a reply that cannot say
                if handed:
                    frozen.add(w.pk)
                if _may_hold(st, gen, tid):
                    return self._release_blocked(prog)
        # A successor is signed by a quorum (n - f keys) of this version, so at least
        # n - 2f >= f + 1 of the keys that froze for it are honest and say so: more than f
        # frozen keys means the home may have moved on, and a successor's bindings are in
        # no record of ours. Up to f frozen (a rotation that never completed, or liars)
        # cannot be one.
        if len(frozen) > faults(len(keys)):
            return False
        # A binding the successor committee mirrored is inherited by the members of a
        # successor if the home is taken over (SPEC §5.4/§5.5): it is not dead either.
        committee = charter.get("successor")
        committee_members: dict = {}
        fenced = set()  # distinct standby keys reporting that they fenced
        if committee is not None:
            committee_members = {m.pk: m for m in self.network.committee(home)}
            for pk in committee["committee"]:
                m = committee_members.get(pk)
                if m is None or not self._serves(m, home, charter["version"]):
                    return False  # a late STANDBY may still hand it the binding (SPEC §5.5)
                st = self._status(m, sigil, gen)
                if st is None:
                    return False  # unreachable: it might hold the binding
                handed = _handed_over(st, version, "fenced")
                if handed is None:
                    return False
                if handed:
                    fenced.add(pk)
                if [gen, tid] in st["bindings"]:
                    # SPEC §5.3: a member returns the authorisation behind a binding it mirrors. One
                    # that names this very binding with an authorisation that does not verify is
                    # faulty (an honest member keeps only what it verified), so its claim counts for
                    # nothing; a claim with valid evidence or with none (an older member) holds.
                    mine = [a for a in (st.get("auths") or []) if isinstance(a, dict)
                            and a.get("gen") == gen and a.get("tid") == tid]
                    if mine and not any(verify_status_auth(sigil, gen, tid, a) for a in mine):
                        self._note_false_report(m, sigil, gen, tid, "a mirrored binding whose authorisation does not verify")
                        continue
                    return self._release_blocked(prog)
            # A takeover is signed by a quorum of the committee: as for frozen members,
            # more than f_k fenced keys means a successor may exist.
            if len(fenced) > faults(len(committee["committee"])):
                return False
        # Nothing holds it. Say so durably, at every member, before we forget it: otherwise a faulty member
        # could hand the authorisation to a later version, which would adopt it and seal it.
        entries = [] if committee is None else list(self.network.committee(home))
        standby = {pk: [m for m in entries if m.pk == pk] for pk in committee_members}
        certified = self._certify(h, sigil, pledge, charter, members, standby, frozen, fenced)
        if not certified:
            return False
        # Every answer above came from the version we believe is current. If a member now says its
        # version is retired (frozen for a successor, or a standby member fenced for one) but its
        # STATUS did not, a rotation or succession moved on during the sweep: its members can hold a
        # vote that these answers cannot show, and a member that cannot say is treated the same way.
        # Those whose STATUS said so are counted above: a completed rotation or succession leaves at
        # least f + 1 honest members frozen (f_k + 1 fenced), and every member answered, so more than
        # f (f_k) say so whatever chain our registry holds (SPEC §4 rule 3).
        asked = [(w, frozen) for ws in members.values() for w in ws]
        asked += [(m, fenced) for m in committee_members.values()]
        for w, counted in asked:
            said = self._retired(w)
            if said is None or (said and w.pk not in counted):
                return False
        # If the local registry advanced while gathering replies, the new charter
        # needs its own complete STATUS sweep before this pledge may be released.
        if self.network.registry.latest(home) != charter:
            return False
        # The pledge the sweep was about must still be the one standing: authorising the same
        # transition again during the sweep (a second thread, a re-entrant call) extended it, and
        # its new unlocks may already be on the wire, which the answers above cannot show.
        if self.pledged.get(sigil) != pledge:
            return False
        del self.pledged[sigil]
        self.releasing.pop(sigil, None)
        if certified in (UNCERTIFIED, BARE, PARTIAL):
            if certified != PARTIAL:
                self._warn_uncertified(home, bare=certified == BARE)
            p = self.pending.get(tid)
            if p is not None:
                self.unfinished[tid] = {k: p[k] for k in ("header", "body", "extra", "others") if k in p}
                self.unfinished.move_to_end(tid)
                while len(self.unfinished) > self.UNFINISHED_KEPT:
                    self.unfinished.popitem(last=False)
        # Remember what was released and under which charter: the members answered "no binding" and
        # none can newly bind it (expiry + skew), so a later report of it by a few members is not
        # evidence of an honest binding (``_bound_elsewhere``). It survives a rotation or succession: the
        # members that inherited a binding by ADOPT report it, and are counted there.
        rec = self.released.setdefault(sigil, {})
        rec.setdefault(gen, {})[tid] = charter_hash(charter)
        self.released.move_to_end(sigil)
        while len(self.released) > self.RELEASED_KEPT:
            self.released.popitem(last=False)
        return True

    @staticmethod
    def _release_blocked(prog: dict | None) -> bool:
        """A member holds the binding: waiting for silent members is over (returns False, "keep the pledge")."""
        if prog is not None:
            prog["waiting"] = False
        return False

    # -------------------------------------------------------------- recovery

    def abort(self, header: dict) -> list:
        """Recover our inputs from a transition that can never complete."""
        tid = model.transition_id(header)
        proof = find_death_proof(self.network, header, tid, self._parcels_for(header))
        if proof is None and self._pull_kill_switch(header):
            proof = find_death_proof(self.network, header, tid, self._parcels_for(header))
        if proof is None:
            raise ValueError("no proof that the transition is dead")
        # A verified death proof means ``tid`` can never be sealed (SPEC §8
        # Lemma 2), so our inputs are free at the next generation now; the
        # witnesses still bound to ``tid`` are released with the same proof.
        released = []
        for h in self.holdings.values():
            s = h["sigil"]
            pledge = self.pledged.get(s)
            if pledge is None or pledge[1] != tid:
                continue
            home = h["parcel"]["home"]
            # A contested record may also hold a transition we aborted earlier.
            self._represent_release(s, home, pledge[0])
            for w in self.network.witnesses(home):
                self._share_charters(w, proof)  # a witness can only verify evidence from charters it knows
                try:
                    w.release(s, proof)
                except Rejected:
                    pass  # not bound to tid, or unreachable: counted below
            # Drop the pledge only once the input is really spendable at g + 1: a
            # quorum of the home answers unbound at a generation <= g + 1. Otherwise
            # keep the pledge and the pending transition so abort can be retried.
            keys, members = self._members(home)
            free = {pk for pk, ws in members.items() for w in ws
                    if (st := self._status(w, s)) is not None and st["tid"] is None and st["gen"] <= pledge[0] + 1}
            if not keys or len(free) < quorum(len(keys)):
                continue
            # Best effort: tell the home's successor committee too, so a successor
            # sees the binding died instead of finding the sigil contested (SPEC §5.5).
            for m in (self.network.committee(h["parcel"]["home"]) if hasattr(self.network, "committee") else []):
                self._share_charters(m, proof)  # it can only verify a proof from charters it knows
                try:
                    m.note_release(s, {"kind": "release", "gen": pledge[0], "tid": tid, "header": header,
                                       "proof": proof})
                except Rejected:
                    pass
            if self.pledged.get(s) != pledge:
                continue  # changed while we asked the members: judge it again next time
            h["gen"] = pledge[0] + 1
            del self.pledged[s]
            self.releasing.pop(s, None)
            self.unfinished.pop(tid, None)
            prev = self.aborted.get(s)
            earlier = [] if prev is None else prev.get("earlier", []) + [
                {k: v for k, v in prev.items() if k != "earlier"}]
            self.aborted[s] = {"gen": pledge[0], "tid": tid, "header": header, "proof": proof, "earlier": earlier}
            released.append(s)
        if not any(p[1] == tid for p in self.pledged.values()):
            self.pending.pop(tid, None)
        # A coin that has now been aborted close to the generation limit moves on at once.
        # A coin whose move did not complete is pledged to the move: not free, not reported.
        self.refresh(set(released))
        return [s for s in released if s not in self.pledged]

    def _represent_release(self, sigil: str, home: str, gen: int) -> None:
        """Before spending ``sigil`` at ``gen``, release it again at every witness that
        still holds a binding we aborted below ``gen``.

        A successor that inherited both an aborted binding and the one at ``gen`` made the
        record contested, at ``gen`` or above: only our death proof of the first settles it.
        The home's successor committee is told again too, so that no successor gets there.
        It is told at every attempt, on purpose: a standby member's STATUS does not list
        releases, and a member that stored one loses it if it enters standby for the next
        version with snapshots that miss it, so "already told" cannot be known here. A member
        that holds the release answers False and stores nothing.
        """
        last = self.aborted.get(sigil)
        dead = [] if last is None else [a for a in last.get("earlier", []) + [last] if a["gen"] < gen]
        if not dead:
            return
        for w, st in _each(self.network.witnesses(home), lambda w: (w, _status(w, sigil))):
            if st is not None:
                self.note_votes(st.get("votes"), sigil=sigil)
            if st is None or st["tid"] is None or (st["tid"] != CONTESTED and st["gen"] >= gen):
                continue
            for a in dead:
                self._share_charters(w, a["proof"])
                try:
                    w.release(sigil, a["proof"])
                except Rejected:
                    pass
        for m in (self.network.committee(home) if hasattr(self.network, "committee") else []):
            for a in dead:
                if "header" not in a:
                    continue  # aborted by a wallet that did not keep the header
                self._share_charters(m, a["proof"])
                try:
                    m.note_release(sigil, {"kind": "release", "gen": a["gen"], "tid": a["tid"],
                                           "header": a["header"], "proof": a["proof"]})
                except Rejected:
                    pass

    def represent_releases(self, tids, dossier: Dossier | None = None) -> int:
        """Show the death proofs we kept (``abort``) to the witnesses that still hold, or lost,
        the binding they killed, for every input in the ancestry of ``tids``; returns the
        sigils whose members were asked.

        Releases the home's standby members never saw leave a successor with the record
        *contested* (SPEC §5.4, §5.5), and a payee that deep-confirms (SPEC §9) such a payment
        is refused for good until someone presents the proof: only the payer holds it. Call it
        before handing a payment over (``pay`` does), or when a payee reports a failed deep
        confirmation. ``dossier`` is the history to look through (default ours, which may have been
        pruned once the payment left). A witness releases only for a valid proof: this is harmless.
        """
        shown = 0
        try:
            anc = (self.dossier if dossier is None else dossier).ancestry(tids)
        except (KeyError, TypeError, AttributeError, InvalidDossier):
            return 0
        for tx in anc.transitions.values():
            for r, (s, g) in zip(tx["body"]["inputs"], tx["header"]["inputs"]):
                if s in self.aborted:
                    try:
                        self._represent_release(s, anc.output(r)["home"], g)
                    except (KeyError, TypeError, AttributeError):
                        continue
                    shown += 1
        return shown

    def _share_charters(self, w, proof: dict) -> None:
        """Hand a witness the charter chains a death proof's evidence comes from (gossip)."""
        if not hasattr(w, "gossip"):
            return  # in-process witnesses share our registry
        cids = {proof.get("parcel", {}).get("home")}
        cids |= {proof.get("seal", {}).get("constellation")}
        cids |= {v.get("constellation") for v in proof.get("votes", []) if isinstance(v, dict)}
        chains = {c: self.network.registry.chain(c) for c in cids if c and self.network.registry.chain(c)}
        if chains:
            try:
                w.gossip({"charters": chains})
            except (Rejected, ValueError, KeyError, TypeError):
                pass

    def kill_switch(self, home: str | None = None) -> dict:
        """A fresh one-unit parcel to add to a multi-party transition as a kill switch.

        It is its own asset (a genesis needs no witness), comes back to us in
        the transition's outputs, and its unlock is withheld until the other
        parties' inputs are bound. Returns its holding.
        """
        home = home or self.home
        busy = set(self.pledged) | {s for p in self.pending.values() for s, _g in p["header"]["inputs"]}
        for h in self.holdings.values():
            # Reuse the unit an earlier swap returned, rather than issue a new asset each time.
            if h["sigil"] in self.kill_switches and h["sigil"] not in busy and h["parcel"]["home"] == home:
                return h
        tid = self.issue("kill-switch", 1, home)
        h = self.holdings[model.parcel_id(model.ref(tid, 0))]
        self.kill_switches.add(h["sigil"])
        return h

    def _pull_kill_switch(self, header: dict) -> bool:
        """Spend a kill switch of ``header`` we never signed for it, so it can never complete.

        Sealing it to another transition at the generation ``header`` names is
        a death proof for ``header`` (SPEC §3.9), with which ``abort`` frees our
        other inputs. A kill switch we already signed for ``header`` is pledged
        and is never spent elsewhere (SPEC §4 rule 1).
        """
        tid = model.transition_id(header)
        for s, g in header["inputs"]:
            h = next((h for h in self.holdings.values() if h["sigil"] == s), None)
            if h is None or s not in self.kill_switches or s in self.pledged or h["gen"] != g:
                continue
            a = self.address(h["parcel"]["home"])
            out = model.parcel(a["home"], h["parcel"]["asset"], h["parcel"]["amount"], a["lock"], a["salt"])
            try:
                hd, bd, _ = self.prepare([h["ref"]], [out], memo=f"kill {tid[:16]}")
                unlocks = self.authorise(hd, bd, release_kill=True)
                self.seal(hd, bd, unlocks)
                self.finalise(hd, bd, unlocks)
            except (SealFailed, ValueError):
                continue
            self.kill_switches.add(model.sigil_of(out))
            return True
        return False

    def _parcels_for(self, header: dict) -> dict:
        """The parcels behind a header's input sigils, as far as our dossier knows them."""
        wanted, found = {s for s, _ in header["inputs"]}, {}
        for tid, tx in self.dossier.transitions.items():
            for i in range(len(tx["body"]["outputs"])):
                p = self.dossier.output(model.ref(tid, i))
                s = model.sigil_of(p)
                if s in wanted:
                    found[s] = p
        return found

    # ----------------------------------------------------------------- stamps

    def buy_stamps(self, cid: str, count: int) -> dict:
        """Buy ``count`` stamps from every stamp-selling witness of ``cid``; returns how many each sold.

        A seller that refuses, does not answer or returns an invalid blind signature is
        skipped (with the stamps it did sell kept), so one bad seller never stops the others.
        """
        sold = {}
        for w in self.network.all_witnesses(cid):
            if w.stamps is None:
                continue
            got = sold[w.pk] = 0
            for _ in range(count):
                try:
                    self.stamps[w.pk].append(buy_stamp(w.stamps.public, w.sell_stamp))
                except (Rejected, ValueError):  # ValueError: an invalid blind signature
                    break
                got = sold[w.pk] = got + 1
            if got:
                self._ledger.alerts.pop(w.pk, None)
        return sold

    def _stamp_for(self, w):
        pool = self.stamps.get(w.pk)
        if not pool:
            self._ledger.missing(w)
            return None
        stamp = pool.pop()
        self._ledger.took(w)
        return stamp
