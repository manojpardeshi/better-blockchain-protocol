"""Transferable evidence that a stamp desk was paid and owes signatures (PAID_STAMPS section 15.3, WIRE.md).

A desk that takes a payment and delivers nothing cannot be forced to: without an atomic exchange nothing makes it,
and "it did not deliver" is a negative nobody can prove. What a buyer holds is the obligation:

* the desk's signed quote: ``count`` stamps for ``amount`` of ``asset`` paid to a one-time address, until ``expires``;
* a sealed payment of exactly that to that address, whose memo commits to the blinded values to be signed;
* the witness's signed advertisement, naming that desk key, price and stamp key as its own.

No separate receipt is needed: the quote is the desk's signed offer, made before anything is paid, and the payment's
memo fixes which values it is owed on. The bundle is public-safe: it holds no serial and no blinding factor, so
whoever holds it cannot use what the desk would sign. A desk answers it by signing: the blind signatures verify
against the blinded values and the stamp key, for anyone, and are useless without the buyer's factors.
"""

import json

from .advert import ADVERT_TAG, advert_payload
from .charter import Registry
from .crypto import verify as verify_sig
from .desk import ORDERS_MEMO, verify_quote
from .encoding import digest
from . import model
from .stamps import parse_hex
from .validate import DEFAULT_LIMITS, Dossier, InvalidDossier, Limits, TrustPolicy, Verifier

FORMAT = "sigil-desk-evidence/1"

DOES_NOT_PROVE = [
    "that the desk did not deliver: non-delivery is a negative; ask the desk for the signatures and judge its answer",
    "that the desk received any request after the payment (the coin sits at the quoted address either way)",
    "that the payment was not refunded: only the payer knows the refund address it asked for",
    "who paid: whoever holds the bundle can show it",
]


class BadEvidence(ValueError):
    """The bundle does not show what it claims."""


def export(wallet, purchase_id: str | None = None) -> list:
    """A bundle for every paid stamp order of ``wallet`` not yet delivered or refunded (or just ``purchase_id``)."""
    out = []
    for order in wallet.stamp_orders.values():
        tid = order.get("payment_tid")
        if (order.get("state") == "done" or "serials" not in order or tid is None or order.get("quote") is None
                or tid in wallet.pending or tid not in wallet.dossier.transitions
                or (purchase_id is not None and order["purchase_id"] != purchase_id)):
            continue
        out.append({"format": FORMAT, "purchase_id": order["purchase_id"], "quote": order["quote"],
                    "payment": {"dossier": json.loads(wallet.dossier.ancestry([tid]).to_json()),
                                "refs": [order["ref"]]},
                    "blinded": order["blinded"], "commitments": order.get("commitments"),
                    "advert": order.get("advert")})
    return out


def _payment(registry: Registry, bundle: dict, limits: Limits) -> tuple[dict, dict, int]:
    """The quoted output, verified: ``(parcel, transition, time by which it was sealed)``."""
    payment = bundle["payment"]
    ref, = payment["refs"]
    dossier = Dossier.from_json(json.dumps(payment["dossier"]), limits)
    dossier.charters = {}      # the verifier's registry alone says who the witnesses are
    verifier = Verifier(TrustPolicy(registry, trusted=registry.ids(), limits=limits))
    parcel = verifier.verify_parcel(dossier, ref)
    tx = dossier.transitions[ref["tx"]]
    sealed = 0
    for r, (sigil, _gen) in zip(tx["body"]["inputs"], tx["header"]["inputs"]):
        seal = dossier.seals[model.seal_key(sigil, ref["tx"])]
        ch = registry.charter(seal["constellation"], seal["version"])
        votes = sorted(model.votes_of_seal(seal), key=lambda v: v["time"])
        counted = set()
        for v in votes:     # the earliest time by which a quorum had voted
            if v["witness"] in ch["witnesses"] and verify_sig(v["witness"], "vote", model.vote_payload(v), v["sig"]):
                counted.add(v["witness"])
                if len(counted) >= len(ch["witnesses"]) - (len(ch["witnesses"]) - 1) // 3:
                    sealed = max(sealed, v["time"])
                    break
    return parcel, tx, sealed


def _advert(registry: Registry, advert, quote: dict) -> dict | None:
    """The witness's advertisement, checked (its age does not matter for evidence), or None if there is none."""
    if advert is None:
        return None
    payload = advert_payload(*(advert[k] for k in ("witness", "constellation", "version", "stamps", "desk",
                                                    "issued", "expires")))
    charter = registry.charter(advert["constellation"], advert["version"])
    desk = advert["desk"]
    if not (verify_sig(advert["witness"], ADVERT_TAG, payload, advert["sig"]) and charter is not None
            and advert["witness"] in charter["witnesses"]):
        raise BadEvidence("the advertisement is not signed by a member of a constellation in the registry")
    if not (desk["pk"] == quote["desk"] and desk["asset"] == quote["asset"]
            and quote["amount"] == quote["count"] * desk["amount"]):
        raise BadEvidence("the advertisement names another desk or price than the quote")
    return advert


def verify(chains: dict, bundle: dict, *, signatures: list | None = None, limits: Limits = DEFAULT_LIMITS) -> dict:
    """Check ``bundle`` against the charter ``chains`` the caller agrees to (``{cid: chain}``, as
    ``sigil.verify_payment``). Returns what it shows; raises ``BadEvidence``. ``signatures`` are the desk's
    answer, if it gave one: ``discharged`` says whether they sign every blinded value."""
    try:
        registry = Registry()
        for cid, chain in chains.items():
            registry.add_chain(cid, chain)
        if bundle["format"] != FORMAT:
            raise BadEvidence("not a desk evidence bundle")
        quote = bundle["quote"]
        address = quote["address"]
        if not verify_quote(quote, quote["desk"]):
            raise BadEvidence("the quote's signature does not verify (its terms or address were changed)")
        parcel, tx, sealed = _payment(registry, bundle, limits)
        if not (model.sigil_of(parcel) == model.sigil_of(address) and parcel["asset"] == quote["asset"]
                and parcel["amount"] == quote["amount"] and parcel["lock"] == address["lock"]
                and parcel["home"] == address["home"]):
            raise BadEvidence("the payment does not pay the quote")
        blinded = bundle["blinded"]
        values = [parse_hex(b) for b in blinded]
        if len(values) != quote["count"] or len(set(values)) != len(values):
            raise BadEvidence("the blinded values do not match the quoted count")
        bound = digest("desk-blinded", [format(v, "x") for v in values])
        memo = tx["body"].get("memo", "")
        committed = isinstance(memo, str) and memo.startswith(ORDERS_MEMO)
        if committed:
            commitments, i = bundle["commitments"], bundle["payment"]["refs"][0]["i"]
            if not (memo == ORDERS_MEMO + digest("desk-orders", commitments) and i < len(commitments)
                    and commitments[i] == bound):
                raise BadEvidence("the payment commits to other blinded values")
        advert = _advert(registry, bundle.get("advert"), quote)
        discharged = False
        if signatures is not None and advert is not None and advert["stamps"] is not None:
            n, e = parse_hex(advert["stamps"]["n"]), parse_hex(advert["stamps"]["e"])
            discharged = len(signatures) == len(values) and all(
                pow(parse_hex(s), e, n) == v for s, v in zip(signatures, values))
        return {"purchase_id": bundle["purchase_id"], "desk": quote["desk"],
                "witness": None if advert is None else advert["witness"], "vouched_by_witness": advert is not None,
                "paid": {"asset": quote["asset"], "amount": quote["amount"], "tid": bundle["payment"]["refs"][0]["tx"],
                         "sealed_by": sealed},
                "owes": {"count": quote["count"], "blinded_digest": bound},
                "commits_to_blinded": committed, "quote_expires": quote["expires"],
                "paid_before_quote_expiry": sealed <= quote["expires"], "discharged": discharged,
                "does_not_prove": DOES_NOT_PROVE}
    except BadEvidence:
        raise
    except InvalidDossier as e:
        raise BadEvidence(f"the payment does not verify: {e}") from None
    except (KeyError, TypeError, ValueError, AttributeError, IndexError, RecursionError) as e:
        raise BadEvidence(f"malformed evidence: {type(e).__name__}: {e}") from None
