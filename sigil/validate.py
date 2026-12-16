"""Holder-side validation: the receiver, not the network, checks *what*.

A *dossier* is everything needed to verify a parcel from the moment its
asset was created: the transitions in its ancestry, the seals binding
each consumed sigil, the owner unlocks, and the charters of every
constellation involved. Nobody else stores your history; you carry it,
and you hand the relevant part to whoever you pay.
"""

import json
from collections import Counter
from dataclasses import dataclass

from . import model
from .charter import MAX_WITNESSES, Registry
from .locks import evaluate, keys_in, well_formed
from .model import MINT_PREFIX, SELF_ASSET, SELF_MINT, base_asset, resolve_asset
from .proofs import verify_equivocation, verify_seal


class InvalidDossier(Exception):
    pass


@dataclass(frozen=True)
class Limits:
    """Resource bounds a holder puts on a dossier a stranger hands it (docs/V1_SCOPE.md §5.1).

    They are checked while the dossier is walked, before the signature work they
    bound, and every refusal is an ``InvalidDossier``. The defaults are far above
    anything an honest payment needs (docs/BENCHMARKS.md, research/results/dossier_growth.md:
    about 2.4 KB and 0.7 ms per hop at n = 4, a 512-hop chain is 1.2 MB) and bound a
    hostile payer's cost to a few seconds of CPU. Pass ``Limits(...)`` to ``TrustPolicy``
    to change them; there are no module-level knobs.

    ``max_transitions`` and ``max_depth`` count only transitions new to the verifier: history
    it already verified is cached and costs nothing, so a long-lived coin whose ancestry the
    payee holds is never refused for its age.
    """

    max_bytes: int = 16 << 20            # encoded payment file / dossier, where the caller has bytes
    max_transitions: int = 2000          # transitions one verification walks that are new to the verifier
    max_depth: int = 2000                # longest chain of such transitions
    max_inputs: int = 256                # inputs of one transition
    max_outputs: int = 256               # outputs of one transition
    max_votes_per_seal: int = MAX_WITNESSES  # a seal cannot honestly hold more votes than a charter has members
    max_signature_checks: int = 50_000   # upper bound on signatures one verification may ask for
    max_charter_chains: int = 64         # constellations a dossier carries (gossip.MAX_CHARTERS)
    max_charter_versions: int = 1024     # versions of one chain (gossip.MAX_CHAIN)

    def check_size(self, data) -> None:
        """Refuse encoded input (``bytes`` or ``str``) over ``max_bytes`` before parsing it."""
        self.check_size_of(len(data))

    def check_size_of(self, size: int) -> None:
        """The same check for a size known without reading (``os.stat`` of a payment file)."""
        if size > self.max_bytes:
            raise InvalidDossier(f"dossier exceeds max_bytes ({size} > {self.max_bytes})")


DEFAULT_LIMITS = Limits()


class Dossier:
    def __init__(self):
        self.transitions: dict[str, dict] = {}   # tid -> {"header", "body", "unlocks"}
        self.seals: dict[str, dict] = {}         # "sigil:tid" -> seal
        self.charters: dict[str, list] = {}      # constellation id -> charter chain

    def add_transition(self, header: dict, body: dict, unlocks: dict) -> str:
        tid = model.transition_id(header)
        self.transitions[tid] = {"header": header, "body": body, "unlocks": unlocks}
        return tid

    def add_seal(self, seal: dict) -> None:
        self.seals[model.seal_key(seal["sigil"], seal["tid"])] = seal

    def add_charters(self, registry: Registry, cids) -> None:
        for cid in cids:
            chain = registry.chain(cid)
            if len(chain) > len(self.charters.get(cid, [])):
                self.charters[cid] = chain

    def merge(self, other: "Dossier") -> "Dossier":
        """Add what ``other`` has and we lack. Entries we already hold are
        never replaced: a tid fixes the header and body but not the unlocks,
        and a seal key not its votes, so a hostile copy could otherwise make
        our own history unprovable."""
        for tid, tx in other.transitions.items():
            self.transitions.setdefault(tid, tx)
        for key, seal in other.seals.items():
            self.seals.setdefault(key, seal)
        for cid, chain in other.charters.items():
            mine = self.charters.get(cid, [])
            if len(chain) > len(mine) and chain[: len(mine)] == mine:  # extensions only, never a fork
                self.charters[cid] = chain
        return self

    def output(self, r: dict) -> dict:
        """The parcel created at ``r`` with its asset resolved (unverified)."""
        tx = self.transitions.get(r["tx"])
        if tx is None:
            raise InvalidDossier(f"missing transition {r['tx'][:12]}")
        outs = tx["body"]["outputs"]
        if not isinstance(r["i"], int) or isinstance(r["i"], bool) or not 0 <= r["i"] < len(outs):
            raise InvalidDossier("output index out of range")
        p = dict(outs[r["i"]])
        p["asset"] = resolve_asset(p["asset"], r["tx"])
        return p

    def ancestry(self, tids, have=None) -> "Dossier":
        """The minimal sub-dossier needed to verify outputs of ``tids``.

        ``have``: transitions the recipient already holds (SPEC §6.1, delta dossiers);
        they and their ancestry are left out, unless named in ``tids`` themselves.
        """
        have = set(have or ()) - set(tids)
        out, stack = Dossier(), list(tids)
        while stack:
            tid = stack.pop()
            if tid in out.transitions or tid in have:
                continue
            tx = self.transitions[tid]
            out.transitions[tid] = tx
            for (s, _), r in zip(tx["header"]["inputs"], tx["body"]["inputs"]):
                key = model.seal_key(s, tid)
                if key in self.seals:
                    out.seals[key] = self.seals[key]
                stack.append(r["tx"])
        homes = {o["home"] for tx in out.transitions.values() for o in tx["body"]["outputs"]}
        out.charters = {c: ch for c, ch in self.charters.items() if c in homes}
        return out

    def to_json(self) -> str:
        return json.dumps({"transitions": self.transitions, "seals": self.seals, "charters": self.charters}, sort_keys=True)

    @classmethod
    def from_json(cls, data: str, limits: Limits | None = None) -> "Dossier":
        """Parse a dossier. With ``limits``, input over ``max_bytes`` is refused before parsing and
        anything unparseable is an ``InvalidDossier``; without, behaviour is as it always was
        (the wallet's own store, which is trusted and may be large)."""
        if limits is None:
            return cls._from_obj(json.loads(data))
        limits.check_size(data)
        try:
            return cls._from_obj(json.loads(data))
        except (ValueError, TypeError, KeyError, RecursionError) as e:
            raise InvalidDossier(f"malformed dossier: {type(e).__name__}") from e

    @classmethod
    def _from_obj(cls, obj) -> "Dossier":
        d = cls()
        d.transitions, d.seals, d.charters = obj["transitions"], obj["seals"], obj["charters"]
        return d

    def __len__(self):
        return len(self.transitions)


class TrustPolicy:
    """A holder's own security assumptions.

    There is no global security parameter in Sigil: each holder decides
    which constellations it believes are honest-majority, and keeps a list
    of witnesses convicted of equivocation whose votes no longer count.
    """

    def __init__(self, registry: Registry | None = None, trusted=None, limits: Limits | None = None):
        self.registry = registry or Registry()
        self.limits = limits or DEFAULT_LIMITS
        self.trusted = set(trusted) if trusted is not None else None  # None: trust any known charter
        self.convicted: set[str] = set()
        self.epoch = 0

    def trusts(self, cid: str) -> bool:
        return cid in self.registry and (self.trusted is None or cid in self.trusted)

    def trust(self, cid: str) -> None:
        if self.trusted is not None:
            self.trusted.add(cid)
        self.epoch += 1

    def convict(self, proof: dict) -> bool:
        # Only a proof about a charter we know that lists the witness: a key holder can sign
        # two votes for a constellation it invented.
        if not verify_equivocation(proof, self.registry):
            return False
        self.convicted.add(proof["a"]["witness"])
        self.epoch += 1
        return True


# Anything a hostile dossier can provoke while being walked; always reported
# as InvalidDossier, never leaked to the caller.
_MALFORMED = (KeyError, TypeError, ValueError, AttributeError, IndexError, RecursionError)


def _amount_ok(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool) and x > 0


class Verifier:
    """Verifies parcels against a trust policy, remembering what it has seen.

    Verified transitions are cached, so a holder never re-verifies history
    it already accepted: the cost of receiving a payment is proportional to
    the history that is *new to you*, not to the age of the asset.
    """

    def __init__(self, policy: TrustPolicy):
        self.policy = policy
        self._ok: set[str] = set()
        self._epoch = policy.epoch
        self._sig_budget = policy.limits.max_signature_checks

    def verify_parcel(self, dossier: Dossier, r: dict) -> dict:
        self._sig_budget = self.policy.limits.max_signature_checks  # one budget per receive
        try:
            self._add_charters(dossier)
            self._verify(dossier, r["tx"])
            return dossier.output(r)
        except _MALFORMED as e:
            raise InvalidDossier(f"malformed dossier: {type(e).__name__}") from e

    def verify_transition(self, dossier: Dossier, tid: str) -> None:
        self._sig_budget = self.policy.limits.max_signature_checks
        try:
            self._verify(dossier, tid)
        except _MALFORMED as e:
            raise InvalidDossier(f"malformed dossier: {type(e).__name__}") from e

    def _charge(self, n: int) -> None:
        """Spend ``n`` signature checks of this verification's budget, before doing the work."""
        self._sig_budget -= n
        if self._sig_budget < 0:
            raise InvalidDossier(f"dossier exceeds max_signature_checks ({self.policy.limits.max_signature_checks})")

    def _add_charters(self, dossier: Dossier) -> None:
        lim, registry = self.policy.limits, self.policy.registry
        if len(dossier.charters) > lim.max_charter_chains:
            raise InvalidDossier(f"dossier exceeds max_charter_chains ({lim.max_charter_chains})")
        for cid, chain in dossier.charters.items():
            if len(chain) > lim.max_charter_versions:
                raise InvalidDossier(f"charter chain exceeds max_charter_versions ({lim.max_charter_versions})")
            if len(chain) > len(registry.chain(cid)):  # a chain we already know is not verified again
                self._charge(sum(len(c["sigs"]) for c in chain))
            try:
                registry.add_chain(cid, chain)
            except ValueError as e:
                raise InvalidDossier(str(e)) from e

    def _verify(self, dossier: Dossier, tid: str) -> None:
        if self._epoch != self.policy.epoch:  # trust changed: re-verify from scratch
            self._ok.clear()
            self._epoch = self.policy.epoch
        if not isinstance(tid, str):
            raise InvalidDossier("transition id must be a string")
        lim = self.policy.limits
        stack, expanded, intact = [tid], set(), set()
        depth: dict[str, int] = {}  # transitions new to us: length of the longest new chain ending there

        def check_intact(t: str) -> None:
            # The cache remembers *ids*. A dossier entry under a cached id is
            # the verified transition only if it hashes to that id (the
            # header commits to the body), so check that before trusting it:
            # otherwise a payer could pair a known id with a forged body.
            if t in intact:
                return
            tx = dossier.transitions.get(t)
            if not isinstance(tx, dict):
                raise InvalidDossier(f"missing transition {t[:12]}")
            h = tx["header"]
            if model.transition_id(h) != t or model.body_hash(tx["body"]) != h["body"]:
                raise InvalidDossier("transition does not match its id")
            intact.add(t)

        while stack:
            cur = stack[-1]
            if cur in self._ok:
                check_intact(cur)
                stack.pop()
                continue
            tx = dossier.transitions.get(cur)
            if not isinstance(tx, dict):
                raise InvalidDossier(f"missing transition {cur[:12]}")
            try:
                parents = [r["tx"] for r in tx["body"]["inputs"]]
            except (KeyError, TypeError) as e:
                raise InvalidDossier("malformed inputs") from e
            if not all(isinstance(p, str) for p in parents):
                raise InvalidDossier("malformed inputs")
            if len(parents) > lim.max_inputs:
                raise InvalidDossier(f"transition exceeds max_inputs ({lim.max_inputs})")
            for p in parents:
                if p in self._ok:
                    check_intact(p)  # its outputs are read from this dossier
            pending = [p for p in parents if p not in self._ok]
            if pending:
                # Ancestors were pushed once already and are still not
                # verified: the history loops back on itself.
                if cur in expanded:
                    raise InvalidDossier(f"cyclic history at {cur[:12]}")
                expanded.add(cur)
                if len(expanded) > lim.max_transitions:
                    raise InvalidDossier(f"dossier exceeds max_transitions ({lim.max_transitions})")
                stack.extend(pending)
                continue
            depth[cur] = 1 + max((depth.get(p, 0) for p in parents), default=0)
            if depth[cur] > lim.max_depth:
                raise InvalidDossier(f"ancestry exceeds max_depth ({lim.max_depth})")
            if len(depth) > lim.max_transitions:
                raise InvalidDossier(f"dossier exceeds max_transitions ({lim.max_transitions})")
            self._check(dossier, cur, tx)
            self._ok.add(cur)
            stack.pop()

    def _check(self, d: Dossier, tid: str, tx: dict) -> None:
        try:
            h, b, unlocks = tx["header"], tx["body"], tx["unlocks"]
            if model.transition_id(h) != tid or model.body_hash(b) != h["body"]:
                raise InvalidDossier("transition does not match its id")
            outputs = b["outputs"]
            if len(outputs) > self.policy.limits.max_outputs:
                raise InvalidDossier(f"transition exceeds max_outputs ({self.policy.limits.max_outputs})")
            if not outputs or not all(self._parcel_ok(o) for o in outputs):
                raise InvalidDossier("malformed output")
            if b["genesis"] is not None:
                return self._check_genesis(b, h)
            self._check_spend(d, tid, h, b, unlocks)
        except _MALFORMED as e:
            raise InvalidDossier(f"malformed transition: {type(e).__name__}") from e

    @staticmethod
    def _parcel_ok(o: dict) -> bool:
        return (
            isinstance(o, dict) and set(o) == {"home", "asset", "amount", "lock", "salt"}
            and isinstance(o["home"], str) and isinstance(o["asset"], str) and isinstance(o["salt"], str)
            and _amount_ok(o["amount"]) and well_formed(o["lock"])
        )

    @staticmethod
    def _check_genesis(b: dict, h: dict) -> None:
        g = b["genesis"]
        if b["inputs"] or h["inputs"]:
            raise InvalidDossier("genesis cannot consume inputs")
        if not isinstance(g, dict) or not _amount_ok(g.get("supply")) or not isinstance(g.get("name"), str):
            raise InvalidDossier("malformed asset charter")
        if any(o["asset"] not in (SELF_ASSET, SELF_MINT) for o in b["outputs"]):
            raise InvalidDossier("genesis may only create its own asset")
        if sum(o["amount"] for o in b["outputs"]) != g["supply"]:
            raise InvalidDossier("genesis outputs must equal declared supply")

    def _check_spend(self, d: Dossier, tid: str, h: dict, b: dict, unlocks: dict) -> None:
        refs = b["inputs"]
        if not refs or len(refs) != len(h["inputs"]):
            raise InvalidDossier("inputs do not match header")
        if len({s for s, _ in h["inputs"]}) != len(h["inputs"]):
            raise InvalidDossier("duplicate sigil")
        parcels = check_transfer_values(d, refs, b["outputs"])
        for r, p, (s, gen) in zip(refs, parcels, h["inputs"]):
            if model.sigil_of(p) != s:
                raise InvalidDossier("header sigil does not match input parcel")
            seal = d.seals.get(model.seal_key(s, tid))
            if seal is None:
                raise InvalidDossier(f"input {s[:12]} is not sealed")
            if seal["gen"] != gen or seal["constellation"] != p["home"]:
                raise InvalidDossier("seal does not match the input's home or generation")
            # A seal is filed under the key it is for, but the key is the sender's word: the
            # seal itself must be for this sigil and this transition (SPEC §6 rule 4), or a
            # valid seal of another transition of the input would seal this one.
            if seal["sigil"] != s or seal["tid"] != tid:
                raise InvalidDossier("seal is for another transition")
            if not self.policy.trusts(p["home"]):
                raise InvalidDossier(f"untrusted constellation {p['home'][:12]}")
            votes = seal["votes"]
            if len(votes) > self.policy.limits.max_votes_per_seal:
                raise InvalidDossier(f"seal exceeds max_votes_per_seal ({self.policy.limits.max_votes_per_seal})")
            self._charge(len(votes) + len(keys_in(p["lock"])))  # worst case for this input, before any signature
            if not verify_seal(seal, self.policy.registry, self.policy.convicted):
                raise InvalidDossier("seal lacks a quorum of valid votes")
            # Witnesses cannot steal: even a fully corrupt quorum cannot
            # produce the owner's unlock.
            if not evaluate(p["lock"], unlocks.get(s, {}), s, tid, None):
                raise InvalidDossier("owner did not authorise this spend")


def check_transfer_values(dossier: Dossier, refs: list, outputs: list) -> list:
    """Check a spend's references, parcels and conservation before a wallet signs it.

    The holder verifier uses the same checks after sealing. This does not verify
    signatures or seals; those still require the completed transition.
    """
    if not isinstance(refs, list) or not refs:
        raise InvalidDossier("spend needs inputs")
    if any(not isinstance(r, dict) or set(r) != {"tx", "i"} or not isinstance(r["tx"], str)
           or type(r["i"]) is not int or r["i"] < 0 for r in refs):
        raise InvalidDossier("malformed input reference")
    if len({model.parcel_id(r) for r in refs}) != len(refs):
        raise InvalidDossier("duplicate input")
    if not isinstance(outputs, list) or not outputs or not all(Verifier._parcel_ok(o) for o in outputs):
        raise InvalidDossier("malformed output")
    parcels = [dossier.output(r) for r in refs]
    if len({model.sigil_of(p) for p in parcels}) != len(parcels):
        raise InvalidDossier("duplicate sigil")
    totals_in, totals_out = Counter(), Counter()
    for p in parcels:
        totals_in[p["asset"]] += p["amount"]
    for o in outputs:
        if o["asset"] in (SELF_ASSET, SELF_MINT):
            raise InvalidDossier("asset placeholders are only valid in genesis")
        totals_out[o["asset"]] += o["amount"]
    for asset in set(totals_in) | set(totals_out):
        x = base_asset(asset)
        m = MINT_PREFIX + x
        if totals_in[x] + totals_in[m] != totals_out[x] + totals_out[m]:
            raise InvalidDossier(f"value not conserved for {x[:12]}")
        if totals_out[m] > totals_in[m]:
            raise InvalidDossier("mint right cannot grow")
    return parcels
