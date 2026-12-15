"""Verify the parcel histories in a public CLI payment file using an agreed registry."""

import argparse
import json
import sys
from pathlib import Path

from sigil.charter import Registry
from sigil.validate import Dossier, InvalidDossier, TrustPolicy, Verifier
from sigil.encoding import load_unique_json


def verify_payment(chains: dict, payment: dict) -> dict:
    if not isinstance(chains, dict) or not chains:
        raise ValueError("the agreed registry must contain at least one constellation")
    registry = Registry()
    for cid, chain in chains.items():
        if not isinstance(chain, list) or not chain:
            raise ValueError("expected a nonempty charter chain for each constellation")
        registry.add_chain(cid, chain)
    policy = TrustPolicy(registry, trusted=registry.ids())
    verifier = Verifier(policy)

    if not isinstance(payment, dict) or not isinstance(payment.get("refs"), list) or not payment["refs"]:
        raise ValueError("expected a payment file with a nonempty refs list")
    payload = payment.get("dossier")
    if not isinstance(payload, dict) or not all(isinstance(payload.get(k), dict)
                                                for k in ("transitions", "seals", "charters")):
        raise ValueError("expected a dossier with transitions, seals and charters")
    dossier = Dossier.from_json(json.dumps(payload))
    seen = set()
    verified = []
    for ref in payment["refs"]:
        if (not isinstance(ref, dict) or set(ref) != {"tx", "i"} or not isinstance(ref["tx"], str)
                or type(ref["i"]) is not int or ref["i"] < 0):
            raise ValueError("invalid payment output reference")
        key = (ref["tx"], ref["i"])
        if key in seen:
            raise ValueError("duplicate payment output reference")
        seen.add(key)
        parcel = verifier.verify_parcel(dossier, ref)
        if not policy.trusts(parcel["home"]):
            raise InvalidDossier("payment output home is outside the agreed registry")
        verified.append({"ref": ref, "asset": parcel["asset"], "home": parcel["home"],
                         "amount": parcel["amount"]})
    return {"verified": verified}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, required=True, help="agreed charter registry JSON")
    parser.add_argument("payment", type=Path, help="CLI payment file with complete parcel histories")
    args = parser.parse_args(argv)
    try:
        receipt = verify_payment(load_unique_json(args.registry.read_bytes()), load_unique_json(args.payment.read_bytes()))
    except (OSError, ValueError, InvalidDossier, KeyError, TypeError, AttributeError, IndexError, RecursionError) as exc:
        print(f"payment verification failed: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(receipt, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
