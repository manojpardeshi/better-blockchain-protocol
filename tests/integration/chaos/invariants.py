"""What the chaos harness observes, and the global safety invariants it checks.

``Observer`` sees every request and reply that passes through a ``FaultProxy`` (and the
final STATUS sweep), and keeps every *verified* vote in them, every SPEND header (so a tid
can be resolved to the inputs it consumes), and which process emitted which vote.

``check`` evaluates, after a run (docs/SPEC.md §4, §5, §8):

* **S1 no double consumption**: no sigil is an input of two complete transitions, where a
  transition is complete when every input has a valid seal, built from *any* votes seen
  anywhere (witness replies, STATUS, dossiers) and checked against the final charter chains.
  **S1b**: no two tids are sealed at one (sigil, gen), in any versions (Lemma 1 + rotation).
* **S2 no honest equivocation**: no honest witness key signed two tids for one
  (constellation, sigil, gen), across processes and versions.
* **S5 durability**: every vote an honest process sent is still in its STATUS at the end
  (after any number of SIGKILLs and restarts, disk-full episodes included).
* **S6 expiry**: no honest, correctly clocked witness of the version the wallet checked (or a
  later one) voted for a transition during the interval after an honest wallet released its
  pledge and before it authorised the same transition again (SPEC §4 rule 3). **S6b**: no
  honest witness of version 0 ever created a vote, by
  its own clock, later than the latest ``expires`` any request for that binding carried
  (it never newly binds on an expired authorisation, SPEC §5.1 step 4).
* **S3 conservation** and **S4 fresh verification** are wallet-level and live in run.py.
"""

import threading
from collections import defaultdict
from dataclasses import dataclass

from sigil.charter import quorum
from sigil.model import VOTE_FIELDS, transition_id
from sigil.proofs import verify_seal, verify_vote

VOTE_KEYS = frozenset(VOTE_FIELDS) | {"sig"}


@dataclass
class ReleasedPledge:
    sigil: str
    gen: int
    tid: str
    version: int
    sweep_started_order: int
    released_order: int
    sweep_started_clock: int
    released_clock: int
    max_skew: int
    reauthorised_order: int | None = None
    reauthorised_clock: int | None = None
    status_sweep: dict | None = None


def _vote_key(v: dict) -> tuple:
    return (v["witness"], v["constellation"], v["version"], v["sigil"], v["gen"], v["tid"])


class Observer:
    def __init__(self):
        self.lock = threading.Lock()
        self.votes: dict[tuple, dict] = {}          # vote key -> vote (verified)
        self.vote_seen: dict[tuple, int] = {}        # first observation in the event order
        self.registry_broadcasts: dict[tuple, dict] = {}  # (cid, version) -> first post-install registry broadcast
        self.order = 0
        self.headers: dict[str, dict] = {}          # tid -> header (from SPEND / MIRROR requests)
        self.expires: dict[tuple, int] = {}         # (sigil, tid) -> latest unlock.expires requested
        self.emitted: dict[str, set] = defaultdict(set)   # proxy name -> vote keys it relayed from its process
        self.pk_of: dict[str, str] = {}             # proxy name -> pk of the process behind it
        self.methods: dict[str, int] = defaultdict(int)
        self.replies: dict[str, int] = defaultdict(int)
        self._checked: dict[str, bool] = {}         # sig -> verified?
        self.notes: list = []
        self.taps: list = []                        # callables(source, method, req, status, rep): the modes' ledgers

    # ------------------------------------------------------------ collection

    def _verified(self, v: dict) -> bool:
        sig = v.get("sig")
        if not isinstance(sig, str):
            return False
        ok = self._checked.get(sig)
        if ok is None:
            ok = self._checked[sig] = verify_vote(v)
        return ok

    def _scan(self, x, out: list, depth: int = 0) -> None:
        if depth > 12:
            return
        if isinstance(x, dict):
            if VOTE_KEYS <= x.keys():
                out.append(x)
            for y in x.values():
                self._scan(y, out, depth + 1)
        elif isinstance(x, list):
            for y in x:
                self._scan(y, out, depth + 1)

    def add_vote(self, v: dict, source: str | None = None) -> bool:
        try:
            if not self._verified(v):
                return False
            k = _vote_key(v)
        except (TypeError, KeyError, ValueError):
            return False
        with self.lock:
            if k not in self.votes:
                self.order += 1
                self.vote_seen[k] = self.order
                self.votes[k] = {f: v[f] for f in VOTE_KEYS}
            if source is not None and self.pk_of.get(source) == v["witness"]:
                self.emitted[source].add(k)
        return True

    def mark(self) -> int:
        """Order a wallet event against votes observed by the fault proxies."""
        with self.lock:
            self.order += 1
            return self.order

    def record_registry_broadcast(self, cid: str, version: int, body_hash: str) -> None:
        """Mark the first post-install registry broadcast for this successor."""
        with self.lock:
            key = (cid, version)
            if key not in self.registry_broadcasts:
                self.order += 1
                self.registry_broadcasts[key] = {"gossip_started_order": self.order, "charter_hash": body_hash}

    def add_header(self, header) -> None:
        try:
            tid = transition_id(header)
        except (TypeError, KeyError, ValueError, AttributeError):
            return
        with self.lock:
            self.headers.setdefault(tid, header)

    def record(self, source: str, method: str, req, status, rep) -> None:
        with self.lock:
            self.methods[method] += 1
            self.replies[f"{method}:{status}"] += 1
        for tap in self.taps:
            try:
                tap(source, method, req, status, rep)
            except Exception as e:  # noqa: BLE001 - a ledger must never break the traffic
                self.notes.append(f"tap {tap!r} failed: {e!r}")
        if isinstance(req, dict):
            r = req.get("request")
            if isinstance(r, dict) and "header" in r:
                self.add_header(r["header"])
                try:
                    tid, exp = transition_id(r["header"]), r["unlock"]["expires"]
                    if isinstance(exp, int) and not isinstance(exp, bool):
                        with self.lock:
                            k = (r["sigil"], tid)
                            self.expires[k] = max(exp, self.expires.get(k, exp))
                except (KeyError, TypeError, ValueError, AttributeError):
                    pass
            found: list = []
            self._scan(req, found)
            for v in found:
                self.add_vote(v)
        if rep is not None:
            found = []
            self._scan(rep, found)
            for v in found:
                self.add_vote(v, source)

    # ------------------------------------------------------------ analysis

    def seals(self, registry, extra_seals=()) -> dict:
        """``{(sigil, gen): {tid: [(cid, version)]}}`` of every valid seal assemblable."""
        groups: dict[tuple, set] = defaultdict(set)
        with self.lock:
            votes = list(self.votes.values())
        for v in votes:
            groups[(v["constellation"], v["version"], v["sigil"], v["gen"], v["tid"])].add(v["witness"])
        out: dict[tuple, dict] = defaultdict(lambda: defaultdict(list))
        for (cid, version, s, g, t), pks in groups.items():
            charter = registry.charter(cid, version)
            if charter is None:
                continue
            if len(pks & set(charter["witnesses"])) >= quorum(len(charter["witnesses"])):
                out[(s, g)][t].append((cid, version))
        for seal in extra_seals:
            if verify_seal(seal, registry):
                out[(seal["sigil"], seal["gen"])][seal["tid"]].append((seal["constellation"], seal["version"]))
        return out


def check(obs: Observer, registry, *, honest: set, clocked: set, released: list, final_status: dict,
          extra_seals=(), extra_headers=None, uncertain: list | None = None) -> list:
    """Every safety violation found, as ``{"kind", ...}`` dicts.

    ``honest``: witness keys that run honest code; ``clocked``: those whose clock stayed
    within the configured skew bound (S6 applies to them only); ``released``: pledges
    ``ReleasedPledge`` events from honest wallets, with the home's version then.
    Event orders are marked under the Observer lock; a later authorisation of
    the *same* tid ends the unpledged interval. ``uncertain`` receives matches
    whose signing order cannot be proved within the clock-skew margin.
    For S6, ``operator_registry_broadcast`` gives the first post-install registry
    broadcast attempt for the signed tip matching the vote's
    constellation and version. A null means the harness saw no such attempt
    (including genesis). Targeted gossip to successor witnesses may precede
    this broadcast. The marker is diagnostic only.
    ``final_status``: ``{proxy name: {sigil: status}}`` read at the end.
    """
    violations = []
    headers = dict(obs.headers)
    headers.update(extra_headers or {})
    sealed = obs.seals(registry, extra_seals)

    # S1b: one sealed tid per (sigil, gen)
    for (s, g), tids in sealed.items():
        if len(tids) > 1:
            violations.append({"kind": "S1b-two-seals-one-generation", "sigil": s, "gen": g,
                               "tids": {t: v for t, v in tids.items()}})
    # S1: no sigil consumed by two complete transitions
    sealed_set = {(s, g, t) for (s, g), tids in sealed.items() for t in tids}
    complete = [t for t, h in headers.items()
                if h.get("inputs") and all((s, g, t) in sealed_set for s, g in h["inputs"])]
    consumers: dict[str, set] = defaultdict(set)
    for t in complete:
        for s, _g in headers[t]["inputs"]:
            consumers[s].add(t)
    for s, ts in consumers.items():
        if len(ts) > 1:
            violations.append({"kind": "S1-double-consumption", "sigil": s, "tids": sorted(ts)})

    # S2: an honest key never signs two tids for one (constellation, sigil, gen)
    with obs.lock:
        votes = list(obs.votes.values())
        vote_seen = dict(obs.vote_seen)
        broadcasts = dict(obs.registry_broadcasts)
    by: dict[tuple, set] = defaultdict(set)
    for v in votes:
        if v["witness"] in honest:
            by[(v["witness"], v["constellation"], v["sigil"], v["gen"])].add(v["tid"])
    for (pk, cid, s, g), ts in by.items():
        if len(ts) > 1:
            violations.append({"kind": "S2-honest-equivocation", "witness": pk, "sigil": s, "gen": g,
                               "tids": sorted(ts)})

    # S5: every vote an honest process sent is still in its STATUS at the end
    for source, keys in obs.emitted.items():
        pk = obs.pk_of.get(source)
        if pk not in honest or source not in final_status:
            continue
        held = set()
        for st in final_status[source].values():
            for v in (st or {}).get("votes", []):
                try:
                    held.add(_vote_key(v))
                except (KeyError, TypeError):
                    pass
        for k in keys:
            if k not in held:
                violations.append({"kind": "S5-vote-forgotten", "process": source, "vote": list(k)})

    # A pending multi-input transition may later re-authorise the same tid. Use
    # signed time and the clock-skew bound to prove a vote belongs to the gap.
    # Observation order alone is insufficient: a proxy can deliver a signed
    # pre-release vote only after the wallet releases. Conversely, a vote known
    # before the STATUS sweep means release violated rule 3's no-binding test.
    # Older-version stragglers are excluded (SPEC §8).
    rel = defaultdict(list)
    for r in released:
        rel[(r.sigil, r.gen, r.tid)].append(r)
    for v in votes:
        k = (v["sigil"], v["gen"], v["tid"])
        if v["witness"] not in honest or v["witness"] not in clocked:
            continue
        seen = vote_seen.get(_vote_key(v))
        for r in rel[k]:
            if not isinstance(v["version"], int) or v["version"] < r.version:
                continue
            detail = {"witness": v["witness"], "sigil": v["sigil"], "gen": v["gen"],
                      "tid": v["tid"], "time": v["time"], "version": v["version"],
                      "vote_constellation": v["constellation"],
                      "operator_registry_broadcast": broadcasts.get((v["constellation"], v["version"])),
                      "release_version": r.version, "vote_seen_order": seen,
                      "sweep_started_order": r.sweep_started_order, "released_order": r.released_order,
                      "sweep_started_clock": r.sweep_started_clock, "released_clock": r.released_clock,
                      "reauthorised_order": r.reauthorised_order, "reauthorised_clock": r.reauthorised_clock,
                      "max_skew": r.max_skew}
            if r.status_sweep is not None:
                detail["wallet_status_sweep"] = r.status_sweep
            if seen is not None and seen <= r.sweep_started_order:
                # This current-or-later-version vote was already visible before
                # the wallet began its all-member STATUS sweep. A later version
                # also proves that the wallet checked a stale charter.
                violations.append({"kind": "S6-release-despite-prior-vote", **detail})
                break
            if (isinstance(v["time"], int) and
                    v["time"] < r.sweep_started_clock - r.max_skew - 1):
                if uncertain is not None:
                    uncertain.append({"kind": "S6-prior-vote-observed-outside-sweep", **detail})
                continue
            if (r.reauthorised_clock is not None and isinstance(v["time"], int) and
                    v["time"] > r.reauthorised_clock + r.max_skew + 1):
                # Definitely signed after the owner renewed this same tid.
                continue
            if (isinstance(v["time"], int) and
                    v["time"] > r.released_clock + r.max_skew + 1 and
                    (r.reauthorised_clock is None or
                     v["time"] < r.reauthorised_clock - r.max_skew - 1)):
                violations.append({"kind": "S6-vote-after-pledge-release", **detail})
                break
            if uncertain is not None:
                uncertain.append({"kind": "S6-vote-order-uncertain", **detail})
    # S6b: no honest founding member (version 0: it never inherits a binding by ADOPT) votes,
    # by its own clock, after the latest expiry any request for that binding carried, so it
    # never newly bound on an expired authorisation (SPEC §5.1 step 4). One second of slack:
    # the expiry check and the vote's time are two clock reads.
    for v in votes:
        exp = obs.expires.get((v["sigil"], v["tid"]))
        if (exp is not None and v["witness"] in honest and v["version"] == 0
                and isinstance(v["time"], int) and v["time"] > exp + 1):
            violations.append({"kind": "S6b-bound-after-expiry", "witness": v["witness"], "sigil": v["sigil"],
                               "gen": v["gen"], "tid": v["tid"], "time": v["time"], "expires": exp})
    return violations
