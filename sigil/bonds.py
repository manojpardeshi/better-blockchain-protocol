"""Witness bonds: publication, verification and cover (docs/design/BONDS.md).

A bond is a parcel locked by ``locks.bond``. Nothing on the wire links it to a witness,
so a witness *publishes* a signed manifest (``GET /v0/bonds``) naming the bond parcels it
claims, with the history of each. The manifest is only discovery: a holder re-derives every
fact from the parcel itself (its lock names the witness, its history proves it exists, a
STATUS quorum proves it is unspent), so a wrong or missing manifest costs convenience, never
safety. This module is the holder's side of that: a strict lock parser, the manifest check,
``verify_bond`` and the cover a constellation's bonds give.
"""

from dataclasses import asdict, dataclass, field

from . import locks
from .charter import Registry, faults, quorum
from .crypto import KeyPair, verify
from .validate import Dossier, InvalidDossier

MAX_MANIFEST_BYTES = 4 << 20   # a bonds document larger than this is refused (BONDS.md 3.2)
MAX_BONDS = 16                 # bond entries one manifest may list
MIN_AUDITORS = 3
MIN_K = 2
DEFAULT_MIN_UNBOND = 90 * 86400  # the policy value proposed in BONDS.md section 2


class BondError(ValueError):
    """A bonds document that is not acceptable."""


def _is_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _is_pk(x) -> bool:
    if not (isinstance(x, str) and len(x) == 64):
        return False
    try:
        bytes.fromhex(x)
    except ValueError:
        return False
    return x == x.lower()


# ------------------------------------------------------------- the lock

def parse_bond_lock(lock) -> dict | None:
    """The exact shape ``locks.bond`` builds, or None.

    ``{"operator", "unbond_time", "witness", "auditors", "k"}``. Anything else is refused: a
    bare ``equivocation`` (the equivocator claims its own bond), an extra ``any`` branch that
    lets someone spend earlier, ``k = 0``, the operator among the auditors, reordered branches.
    """
    try:
        if not (isinstance(lock, dict) and set(lock) == {"op", "of"} and lock["op"] == "any"
                and isinstance(lock["of"], list) and len(lock["of"]) == 2):
            return None
        unbond, claim = lock["of"]
        if not (isinstance(unbond, dict) and set(unbond) == {"op", "of"} and unbond["op"] == "all"
                and isinstance(unbond["of"], list) and len(unbond["of"]) == 2):
            return None
        sig_node, after_node = unbond["of"]
        if not (isinstance(sig_node, dict) and set(sig_node) == {"op", "pk"} and sig_node["op"] == "sig"
                and isinstance(after_node, dict) and set(after_node) == {"op", "t"} and after_node["op"] == "after"):
            return None
        if not (isinstance(claim, dict) and set(claim) == {"op", "of"} and claim["op"] == "all"
                and isinstance(claim["of"], list) and len(claim["of"]) == 2):
            return None
        eq_node, multi_node = claim["of"]
        if not (isinstance(eq_node, dict) and set(eq_node) == {"op", "witness"} and eq_node["op"] == "equivocation"
                and isinstance(multi_node, dict) and set(multi_node) == {"op", "k", "pks"} and multi_node["op"] == "multi"):
            return None
        operator, t = sig_node["pk"], after_node["t"]
        witness, k, auditors = eq_node["witness"], multi_node["k"], multi_node["pks"]
        if not (_is_pk(operator) and _is_pk(witness) and _is_int(t) and _is_int(k) and isinstance(auditors, list)
                and all(_is_pk(a) for a in auditors)):
            return None
        if not (1 <= k <= len(auditors)) or len(set(auditors)) != len(auditors) or operator in auditors:
            return None
        out = {"operator": operator, "unbond_time": t, "witness": witness, "auditors": list(auditors), "k": k}
        # Round trip: the lock is exactly what locks.bond builds from these fields.
        return out if locks.bond(operator, t, witness, auditors, k) == lock else None
    except (KeyError, TypeError, ValueError, RecursionError):
        return None


# --------------------------------------------------------- the manifest

def sign_manifest(key: KeyPair, manifest: dict, dossier: dict | None = None) -> dict:
    """The signed bonds document a witness serves: ``{manifest, sig, dossier}``."""
    return {"manifest": manifest, "sig": key.sign("bonds", manifest),
            "dossier": dossier if dossier is not None else {"transitions": {}, "seals": {}, "charters": {}}}


def build_document(key: KeyPair, cid: str, dossier: Dossier, refs: list, *, seq: int, issued: int) -> dict:
    """A signed bonds document for ``key``'s witness listing the bond parcels ``refs`` (history
    from ``dossier``). Raises ``BondError`` for a ref that is not a bond on this witness."""
    entries, tids = [], []
    for r in refs:
        try:
            p = dossier.output(r)
        except (InvalidDossier, KeyError, TypeError) as e:
            raise BondError(f"bond {r} is not in the dossier") from e
        info = parse_bond_lock(p["lock"])
        if info is None or info["witness"] != key.pk:
            raise BondError(f"bond {r} is not a bond on this witness's key")
        entries.append({"home": p["home"], "ref": r, "asset": p["asset"], "amount": p["amount"],
                        "unbond_time": info["unbond_time"]})
        tids.append(r["tx"])
    anc = dossier.ancestry(tids)
    manifest = {"witness": key.pk, "constellation": cid, "seq": seq, "issued": issued, "bonds": entries}
    return sign_manifest(key, manifest, {"transitions": anc.transitions, "seals": anc.seals, "charters": anc.charters})


def _entry_ok(e) -> bool:
    return (isinstance(e, dict) and set(e) == {"home", "ref", "asset", "amount", "unbond_time"}
            and isinstance(e["home"], str) and isinstance(e["asset"], str)
            and isinstance(e["ref"], dict) and set(e["ref"]) == {"tx", "i"}
            and isinstance(e["ref"]["tx"], str) and _is_int(e["ref"]["i"]) and e["ref"]["i"] >= 0
            and _is_int(e["amount"]) and e["amount"] > 0 and _is_int(e["unbond_time"]))


def verify_manifest(doc, witness_pk: str, registry: Registry, *, min_seq: int = 0) -> dict:
    """The manifest of a bonds document, if it is the named witness's own and well formed.

    Checks the witness's signature (so a third party cannot list junk under its name), that
    the constellation it names has a charter listing the witness, that every entry is well
    formed and that ``seq`` does not go back below ``min_seq`` (the highest the caller has
    seen). It does not say the bonds are good: that is ``verify_bond``. Raises ``BondError``.
    """
    try:
        m, sig = doc["manifest"], doc["sig"]
        if not isinstance(m, dict) or set(m) != {"witness", "constellation", "seq", "issued", "bonds"}:
            raise BondError("malformed manifest")
        if m["witness"] != witness_pk:
            raise BondError("manifest is for another witness")
        if not (isinstance(sig, str) and verify(witness_pk, "bonds", m, sig)):
            raise BondError("bad manifest signature")
        if not isinstance(m["constellation"], str) or not _is_int(m["seq"]) or m["seq"] < 0 or not _is_int(m["issued"]):
            raise BondError("malformed manifest")
        charter = registry.latest(m["constellation"])
        if charter is None or witness_pk not in charter["witnesses"]:
            raise BondError("the manifest's constellation does not list this witness")
        if not isinstance(m["bonds"], list) or len(m["bonds"]) > MAX_BONDS or not all(_entry_ok(e) for e in m["bonds"]):
            raise BondError("malformed bond entries")
        if m["seq"] < min_seq:
            raise BondError(f"manifest seq {m['seq']} is older than the {min_seq} already seen")
        dossier = doc.get("dossier", {})
        if not (isinstance(dossier, dict) and set(dossier) <= {"transitions", "seals", "charters"}):
            raise BondError("malformed manifest dossier")
        return m
    except (KeyError, TypeError, AttributeError, RecursionError) as e:
        raise BondError(f"malformed bonds document: {type(e).__name__}") from e


def manifest_dossier(doc) -> Dossier:
    """The dossier of a bonds document (empty if it carries none)."""
    d = Dossier()
    try:
        raw = doc.get("dossier") or {}
        d.transitions, d.seals, d.charters = (dict(raw.get("transitions", {})), dict(raw.get("seals", {})),
                                              dict(raw.get("charters", {})))
    except (AttributeError, TypeError, ValueError) as e:
        raise BondError("malformed manifest dossier") from e
    return d


# ---------------------------------------------------------- verification

@dataclass
class BondReport:
    ok: bool = False
    reasons: list = field(default_factory=list)
    amount: int = 0
    asset: str | None = None
    home: str | None = None
    unbond_time: int | None = None
    auditors: list = field(default_factory=list)
    k: int = 0
    witness: str | None = None
    ref: dict | None = None
    unspent: bool | None = None   # None: could not be confirmed
    independent: bool | None = None  # None: operator independence cannot be checked by code
    value: int = 0                # 0 unless ok

    def to_json(self) -> dict:
        return asdict(self)


def verify_bond(wallet, entry: dict, dossier: Dossier, *, witness_pk: str, serving_cid: str, now: int,
                min_unbond: int = DEFAULT_MIN_UNBOND, min_auditors: int = MIN_AUDITORS, min_k: int = MIN_K,
                deep: bool = True, shared_operators=()) -> BondReport:
    """Does ``entry`` name a bond that backs ``witness_pk``? Fails closed (BONDS.md 4).

    ``wallet`` supplies the holder's trust policy and the STATUS and deep-confirmation
    checks. ``serving_cid`` is the constellation the witness serves; ``shared_operators`` is a
    collection of constellation pairs known to share operators (a bond home may not be one).
    """
    rep = BondReport(witness=witness_pk, ref=entry.get("ref") if isinstance(entry, dict) else None)
    fail = rep.reasons.append
    try:
        ref = entry["ref"]
        home = dossier.output(ref)["home"]
        # 1. A bond is only as good as its home's quorum: the holder must trust it.
        policy = wallet.policy
        if not isinstance(home, str) or (policy.trusted is not None and home not in policy.trusted):
            fail("bond home not trusted")
            return rep
        parcel = wallet.verifier.verify_parcel(dossier, ref)
    except (InvalidDossier, KeyError, TypeError, AttributeError) as e:
        fail(f"bond history is not valid: {e}")
        return rep
    rep.amount, rep.asset, rep.home = parcel["amount"], parcel["asset"], parcel["home"]

    # 2. The lock must be exactly a bond on this witness.
    info = parse_bond_lock(parcel["lock"])
    if info is None:
        fail("lock is not a bond lock")
    else:
        rep.unbond_time, rep.auditors, rep.k = info["unbond_time"], info["auditors"], info["k"]
        if info["witness"] != witness_pk:
            fail("bond names another witness")
        # 3. Independent, enough auditors: no single auditor can slash, one outage does not stop a claim.
        if len(info["auditors"]) < min_auditors:
            fail(f"fewer than {min_auditors} auditors")
        if info["k"] < min_k:
            fail(f"k below {min_k}")
        # 5. How long it still backs the witness.
        if info["unbond_time"] - now < min_unbond:
            fail("unbond horizon is shorter than the minimum")
    # 4. Home independence.
    if parcel["home"] == serving_cid:
        fail("bond is homed at the constellation the witness serves")
    else:
        # A second constellation id over the same keys is the same operators (BOND-3): the witnesses that
        # double-spend at one could withdraw the bond at the other. Code can see shared *keys*; the
        # witness itself may not vote on its own bond, and no more members may be shared than the bond
        # home's own fault bound, or its safety assumption already fails.
        here = wallet.network.registry.latest(parcel["home"])
        there = wallet.network.registry.latest(serving_cid)
        if here is not None and witness_pk in here["witnesses"]:
            fail("the witness is a member of the bond's home")
        if here is not None and there is not None:
            shared = set(here["witnesses"]) & set(there["witnesses"])
            if len(shared) > faults(len(here["witnesses"])):
                fail("bond home shares members with the witness's constellation")
    if any(frozenset((parcel["home"], serving_cid)) == frozenset(p) for p in shared_operators):
        fail("bond home shares operators with the witness's constellation")
    # 6. Unspent: a STATUS quorum, never the manifest.
    answered, bound, keys = wallet.confirm_unspent(parcel)
    if not keys or len(answered) < quorum(len(keys)):
        rep.unspent = None
        fail("too few of the bond home's witnesses answered to confirm it is unspent")
    elif len(bound) > faults(len(keys)):
        rep.unspent = False
        fail("bond already spent")
    else:
        rep.unspent = True
    # 7. Deep confirmation of the bond's ancestry (a bond is what a retired-key forgery targets).
    if deep and not rep.reasons:
        try:
            wallet.deep_confirm(dossier, [ref["tx"]])
        except InvalidDossier as e:
            fail(f"deep confirmation failed: {e}")
    # 8.
    rep.ok = not rep.reasons
    rep.value = rep.amount if rep.ok else 0
    return rep


# ------------------------------------------------------------------ cover

def witness_values(reports) -> dict:
    """Per asset, the verified value one witness's bonds add up to."""
    out: dict = {}
    for r in ([reports] if isinstance(reports, BondReport) else (reports or [])):
        if r is not None and r.ok and r.asset is not None:
            out[r.asset] = out.get(r.asset, 0) + r.value
    return out


def bond_cover(reports: list, n: int) -> dict:
    """``B(C)`` per asset: the sum of the ``2q - n`` smallest verified values among ``n`` witnesses.

    ``reports`` holds one entry per witness that published something (a ``BondReport``, a
    list of them, or None); a witness missing from it counts as 0. A double-spend needs
    ``2q - n`` colluding witnesses at least, and the cheapest set is what it costs
    (assets are not converted, so each asset is counted on its own).
    """
    if n <= 0:
        return {}
    q = quorum(n)
    needed = 2 * q - n
    per = [witness_values(r) for r in reports][:n]
    per += [{}] * (n - len(per))
    assets = sorted({a for v in per for a in v})
    return {a: sum(sorted(v.get(a, 0) for v in per)[:needed]) for a in assets}


def cover_needed(n: int) -> int:
    """How many witnesses must collude to sign two conflicting seals: ``2q - n``."""
    return 2 * quorum(n) - n


def constellation_bonds(wallet, cid: str, *, now: int, min_unbond: int = DEFAULT_MIN_UNBOND,
                        min_seq: dict | None = None, shared_operators=(), deep: bool = True,
                        min_auditors: int = MIN_AUDITORS, min_k: int = MIN_K, docs: dict | None = None) -> dict:
    """Fetch and verify every witness's bonds for ``cid`` (the ``cli bonds`` report).

    Returns ``{"constellation", "n", "f", "q", "needed", "cover", "witnesses": [...],
    "unbonded": [pk, ...], "seqs": {pk: seq}}``. Each witness entry carries its manifest
    ``seq``, the ``BondReport`` of every listed bond, or an ``error``. If ``docs`` is a dict it
    is filled with each witness's (verified) bonds document, ``{pk: doc}``.
    """
    charter = wallet.network.registry.latest(cid)
    if charter is None:
        raise BondError("unknown constellation")
    members = list(charter["witnesses"])
    n = len(members)
    by_pk = {}
    for w in wallet.network.witnesses(cid):
        by_pk.setdefault(w.pk, w)
    witnesses, per, seqs = [], [], {}
    for pk in members:
        item = {"witness": pk, "seq": None, "bonds": [], "error": None}
        witnesses.append(item)
        w = by_pk.get(pk)
        if w is None or not hasattr(w, "bonds"):
            item["error"] = "witness not reachable" if w is None else "witness does not serve bonds"
            per.append(None)
            continue
        try:
            doc = w.bonds()
            if doc is None:
                item["error"] = "publishes no bonds"
                per.append(None)
                continue
            m = verify_manifest(doc, pk, wallet.network.registry, min_seq=(min_seq or {}).get(pk, 0))
            if m["constellation"] != cid:
                raise BondError("manifest is for another constellation")
            seqs[pk] = m["seq"]
            item["seq"] = m["seq"]
            if docs is not None:
                docs[pk] = doc
            dossier = manifest_dossier(doc)
            reports = [verify_bond(wallet, e, dossier, witness_pk=pk, serving_cid=cid, now=now, min_unbond=min_unbond,
                                   shared_operators=shared_operators, deep=deep, min_auditors=min_auditors,
                                   min_k=min_k) for e in m["bonds"]]
        except Exception as e:  # one witness's bad document never stops the report
            item["error"] = str(e) or type(e).__name__
            per.append(None)
            continue
        item["bonds"] = [r.to_json() for r in reports]
        per.append(reports)
    cover = bond_cover(per, n)
    unbonded = [pk for pk, r in zip(members, per) if not witness_values(r)]
    return {"constellation": cid, "n": n, "f": faults(n), "q": quorum(n), "needed": cover_needed(n),
            "cover": cover, "witnesses": witnesses, "unbonded": unbonded, "seqs": seqs}


def bond_entry_file(ref: dict, dossier: Dossier) -> dict:
    """One entry of a bonds document in the form ``claim-bond --bond`` reads."""
    return {"ref": ref, "dossier": {"transitions": dossier.transitions, "seals": dossier.seals,
                                    "charters": dossier.charters}}


__all__ = ["BondError", "BondReport", "bond_cover", "build_document", "constellation_bonds", "parse_bond_lock", "sign_manifest",
           "verify_bond", "verify_manifest", "witness_values"]
