"""A local estimate of exposure to each home, against the bonds that back it (docs/design/BONDS.md 6).

**Limitation.** A witness sees a sigil, a header and a lock; the body (assets, amounts) is hidden
behind the header's hash. So a witness cannot count value, and nothing in the protocol can
enforce "at most X of value at constellation C". What follows is therefore an *estimate* made
by a party that holds parcels, with prices it supplies: it can refuse to *receive* more than a
cap at a home (the wallet cap), and an issuer can refuse to put its asset's supply at a home
that is not backed. Whether a deployment's *total* exposure is bounded depends on its holders and
issuers running this policy.
"""

from decimal import Decimal, InvalidOperation

from . import model
from .bonds import cover_needed
from .locks import keys_in

CAP_FRACTION = Decimal("0.5")  # the default cap: this share of the verified bond cover


def _price(values, asset) -> Decimal | None:
    """The price of one unit of ``asset`` in the holder's unit; ``None`` if it has none.

    ``values`` None means every asset is worth 1 (one unit for everything). A mint right counts
    as its asset.
    """
    if values is None:
        return Decimal(1)
    p = values.get(model.base_asset(asset))
    if p is None:
        return None
    try:
        d = Decimal(str(p))
    except InvalidOperation as e:
        raise ValueError(f"price of {asset[:12]} is not a number") from e
    if not d.is_finite() or d < 0:
        raise ValueError(f"price of {asset[:12]} must be a non-negative number")
    return d


def _fmt(d: Decimal) -> str:
    return format(d.normalize(), "f")


def held_by_home(wallet) -> dict:
    """``{home: {asset: amount}}`` of what this wallet can spend (parcels locked to its keys)."""
    out: dict = {}
    mine = set(wallet.keys)
    for h in wallet.holdings.values():
        p = h["parcel"]
        if keys_in(p["lock"]) & mine:
            out.setdefault(p["home"], {})
            out[p["home"]][p["asset"]] = out[p["home"]].get(p["asset"], 0) + p["amount"]
    return out


def converted_cover(report: dict, values) -> Decimal:
    """``B(C)`` in one unit: the sum of the ``2q - n`` smallest per-witness bond values, each
    witness's verified bonds converted at ``values`` (an asset without a price counts for 0)."""
    n = report["n"]
    per = []
    for item in report["witnesses"]:
        total = Decimal(0)
        for b in item["bonds"]:
            if b["ok"]:
                price = _price(values, b["asset"])
                total += Decimal(b["value"]) * (price if price is not None else 0)
        per.append(total)
    per += [Decimal(0)] * (n - len(per))
    return sum(sorted(per)[:cover_needed(n)], Decimal(0))


def exposure_report(wallet, bond_reports: dict, values=None, caps=None) -> dict:
    """Per home: what the wallet holds, what that is worth, the bond cover, the cap and a status.

    ``bond_reports`` maps a home to its ``bonds.constellation_bonds`` result (a home without one
    has no verified bond). ``caps`` maps a home to an explicit cap in the same unit as the
    values; the default cap is half the verified cover. Status: ``unbacked`` (no verified bond
    cover and no explicit cap: the cap is 0), ``over`` (value above the cap), else ``ok``; an
    asset with no price is listed under ``unpriced`` and makes the status ``unpriced`` unless
    it is ``over`` already (what cannot be valued cannot be called safe).
    """
    held = held_by_home(wallet)
    out = {}
    for home in sorted(set(held) | set(bond_reports) | set(caps or {})):
        amounts = held.get(home, {})
        value, unpriced = Decimal(0), []
        for asset, amt in sorted(amounts.items()):
            price = _price(values, asset)
            if price is None:
                unpriced.append(asset)
            else:
                value += price * amt
        rep = bond_reports.get(home)
        cover = converted_cover(rep, values) if rep is not None else Decimal(0)
        explicit = (caps or {}).get(home)
        cap = Decimal(str(explicit)) if explicit is not None else cover * CAP_FRACTION
        if cover == 0 and explicit is None:
            status = "unbacked"
        elif value > cap:
            status = "over"
        else:
            status = "unpriced" if unpriced else "ok"
        out[home] = {"held": amounts, "value": _fmt(value), "bond_cover": _fmt(cover), "cap": _fmt(cap),
                     "status": status, "unpriced": unpriced,
                     "bonded_witnesses": 0 if rep is None else rep["n"] - len(rep["unbonded"]),
                     "n": None if rep is None else rep["n"]}
    return out


def economics_scenario(report: dict, values=None, *, max_concurrent_loss=0) -> dict:
    """A scenario for ``research/economics.py`` with the *verified* bond values.

    ``assumed_collectible_bond`` is a witness's verified bond value in one unit and ``bond_id``
    the bond parcel's id. The stamp fields are placeholders (no paid gate, price 0): they are
    the operator's inputs, as is ``max_concurrent_loss`` (an assumption, not a measurement).
    """
    members = []
    for item in report["witnesses"]:
        total, ids = Decimal(0), []
        for b in item["bonds"]:
            if b["ok"]:
                price = _price(values, b["asset"])
                total += Decimal(b["value"]) * (price if price is not None else 0)
                ids.append(model.parcel_id(b["ref"]))
        m = {"id": item["witness"], "assumed_collectible_bond": _fmt(total), "paid_stamp_gate": False,
             "stamp_price": 0, "variable_sale_cost": 0, "variable_spend_cost": 0,
             "allocated_fixed_cost_per_stamp": 0}
        if total > 0:
            m["bond_id"] = ids[0] if len(ids) == 1 else model.parcel_id({"bonds": ids})
        members.append(m)
    return {"witnesses": members, "max_concurrent_loss": max_concurrent_loss}


# ----------------------------------------------------------- the wallet cap

def cap_for(wallet, home: str, asset: str):
    """The wallet's cap on ``asset`` at ``home`` (the asset's own entry, else ``"*"``), or None."""
    caps = wallet.max_exposure.get(home, {})
    base = model.base_asset(asset)
    return caps.get(base, caps.get("*"))


def held_at(wallet, home: str, asset: str) -> int:
    return held_by_home(wallet).get(home, {}).get(asset, 0)


def check_cap(wallet, home: str, asset: str, extra: int) -> None:
    """Raise ``ValueError`` if holding ``extra`` more of ``asset`` at ``home`` passes the cap."""
    cap = cap_for(wallet, home, asset)
    if cap is not None and held_at(wallet, home, asset) + extra > cap:
        raise ValueError(f"would exceed the exposure cap at {home[:12]}")


def parse_cap(spec: str) -> tuple[str, str, int]:
    """``HOME:ASSET=AMOUNT`` (``ASSET`` may be ``*``) -> ``(home, asset, amount)``."""
    try:
        left, amount = spec.rsplit("=", 1)
        home, asset = left.split(":", 1)
        n = int(amount)
        if not home or not asset or n < 0:
            raise ValueError
    except ValueError:
        raise ValueError(f"cap must be HOME:ASSET=AMOUNT (ASSET may be *), not {spec!r}") from None
    return home, asset, n
