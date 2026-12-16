#!/usr/bin/env python3
"""Turn a bench/results.json into the stamp and bond economics tables of docs/design/PAID_STAMPS.md and BONDS.md.

    python3 bench/economics_report.py bench/results.json [--price 5 --asset-usd 0.01 ...] > economics.json

Every *measured* input is read from the results file (CPU microseconds, bytes, stored bytes, orders per
second: all sandbox figures, see docs/BENCHMARKS.md). Every *assumption about the outside world* is a flag
with a default that is printed next to the result under ``assumptions``: the price of a vCPU-hour, of
bandwidth and of disk, how long a record is kept, and what one unit of the stamp price's asset is worth.
Change the flags, not the code, when you have real numbers; nothing here is a measurement of them.
"""

import argparse
import json
import os
import statistics
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from sigil.bonds import cover_needed  # noqa: E402
from sigil.charter import faults, quorum  # noqa: E402
from sigil.exposure import CAP_FRACTION, converted_cover, exposure_report  # noqa: E402

ASSUMPTIONS = {
    "vcpu_hour_usd": 0.04,        # one vCPU-hour on a commodity cloud VM (list price order of magnitude)
    "egress_gb_usd": 0.08,        # a witness's outbound bytes
    "attacker_gb_usd": 0.05,      # the attacker's own outbound bytes (bulk transit, order of magnitude)
    "storage_gb_month_usd": 0.10, # SSD block storage
    "storage_months": 36,         # a record is kept (no deletion before compaction); capitalised over this horizon
    "asset_usd": 0.01,            # what one unit of the stamp price is worth: an operator decision, not a measurement
    "price": 5,                   # units of that asset per stamp (the desk's --price amount)
    "starter_count": 3,           # stamps per client per window (deskd default)
    "starter_window_s": 86400,
    "rate_limit_rps": 20.0,       # witness default per client, off loopback
    "rate_burst": 100,
    # bonds (BONDS.md section 12): every one of these is an assumption about the world
    "bond_usd": 25000.0,          # what each witness's operator locks
    "claimer_bps": 1000,          # the auditors' policy default: the claimer's share of a claimed bond
    "payments_per_s": 20.0,       # payments per second accepted at the home
    "mean_payment_usd": 200.0,
    "detection_s": 60.0,          # from the second vote to a holder wallet holding both: gossip and a scan, not measured
    "pledge_ttl_s": 600,          # Wallet default: how long one authorisation stays usable
}


def med(runs: list, key: str) -> float:
    return statistics.median(r[key] for r in runs)


def cell(res: dict, name: str) -> dict:
    runs = res["reject_http"][name]["runs"]
    return {"requests_per_s": med(runs, "requests_per_s"), "cpu_us": med(runs, "witness_cpu_us_per_request"),
            "bytes_out": med(runs, "bytes_out_per_request"), "bytes_in": med(runs, "bytes_in_per_request"),
            "statuses": runs[0]["statuses"]}


def report(res: dict, A: dict) -> dict:
    costs = res["costs"] if "costs" in res else res
    cpu_usd_per_us = A["vcpu_hour_usd"] / 3600 / 1e6
    out: dict = {"assumptions": A, "classes": {}, "desk": {}, "starter": {}, "capacity": {}}
    store = costs["store_growth"]
    stored = {"rust": store["rust_redb"]["bytes_per_input"],
              "python": next(r["bytes_per_input"] for r in store["python_sqlite"]["rows"] if r["stamps"])}
    prim = costs["stamp_primitives"]
    sign_us = {"rust": prim["rust_us"]["stamp_sign_blinded_us"], "python": prim["python_us"]["stamp_sign_blinded_us"]["median"]}
    gb = 1e9
    for kind in ("rust", "python"):
        for tls in ("http", "tls"):
            tag = f"{kind}_{tls}"
            rows = {}
            for cls in ("ok_stamped", "replay", "no_stamp", "bad_stamp", "burn", "garbage", "rate_limited", "no_stamp_newconn"):
                try:
                    c = cell(costs, f"{tag}_{cls}")
                except KeyError:
                    continue
                keeps = cls in ("ok_stamped", "burn")  # a redeemed stamp is a durable row; ok also keeps the record
                durable = (stored[kind] if cls == "ok_stamped" else 100 if cls == "burn" else 0)  # a burn keeps only the stamp row
                witness_usd = (c["cpu_us"] * cpu_usd_per_us + c["bytes_in"] / gb * A["egress_gb_usd"]  # the reply: bytes the client received
                               + durable / gb * A["storage_gb_month_usd"] * A["storage_months"])
                spends_stamp = cls in ("ok_stamped", "burn")
                attacker_usd = (c["bytes_out"] / gb * A["attacker_gb_usd"]  # the request: bytes the client sent
                                + (A["price"] * A["asset_usd"] if spends_stamp else 0.0))
                rows[cls] = {**c, "durable_bytes": durable, "witness_usd": witness_usd, "attacker_usd": attacker_usd,
                             "attacker_over_witness": attacker_usd / witness_usd if witness_usd else None,
                             "keeps_a_row": keeps,
                             "clients_at_rate_limit_to_fill_one_core": c["requests_per_s"] / A["rate_limit_rps"]}
            out["classes"][tag] = rows
    # the break-even price: what a stamp must be paid to cover the witness's marginal cost of selling and honouring it
    for kind in ("rust", "python"):
        if kind not in costs["desk"]:
            continue  # a --quick run measures the desk against the Rust witness only
        ok = out["classes"][f"{kind}_http"]["ok_stamped"]
        sell = sign_us[kind] * cpu_usd_per_us
        desk_orders = costs["desk"][kind]["orders"]
        big = max(desk_orders, key=int)
        desk_cpu_ms = desk_orders[big]["desk_process_cpu_ms"]["median"]
        desk_per_stamp = desk_cpu_ms / int(big) / 1e3 * A["vcpu_hour_usd"] / 3600
        be = sell + desk_per_stamp + ok["witness_usd"]
        out["desk"][kind] = {"sign_us": sign_us[kind], "sell_usd": sell, "desk_cpu_ms_per_order": desk_cpu_ms, "desk_batch": int(big),
                             "desk_usd_per_stamp": desk_per_stamp, "honour_usd": ok["witness_usd"],
                             "break_even_stamp_usd": be, "break_even_in_price_units": be / A["asset_usd"],
                             "storage_share_of_honour": (stored[kind] / gb * A["storage_gb_month_usd"] * A["storage_months"]) / ok["witness_usd"],
                             "stamps_signed_per_s_per_core": 1e6 / sign_us[kind]}
    # the starter allowance
    for kind in ("rust", "python"):
        if kind not in out["desk"]:
            continue
        per_free = out["desk"][kind]["sell_usd"] + out["desk"][kind]["honour_usd"]
        rows = []
        for n in (10 ** 3, 10 ** 5, 10 ** 6, 10 ** 7):
            stamps_day = n * A["starter_count"] * 86400 / A["starter_window_s"]
            rows.append({"identities": n, "free_stamps_per_day": stamps_day, "witness_usd_per_day": stamps_day * per_free,
                         "stored_gb_per_day": stamps_day * stored[kind] / gb,
                         "signing_cores": stamps_day * sign_us[kind] / 1e6 / 86400})
        out["starter"][kind] = {"usd_per_free_stamp_to_witness": per_free, "rows": rows,
                                "ipv6_slash48_identities": 65536, "ipv6_slash32_identities": 2 ** 32}
    # capacity: legitimate load against one core
    for kind in ("rust", "python"):
        if kind not in costs["desk"]:
            continue  # a --quick run measures the desk against the Rust witness only
        ok = out["classes"][f"{kind}_http"]["ok_stamped"]
        sell_per_s_core = 1e6 / sign_us[kind]
        out["capacity"][kind] = {
            "accepted_spends_per_s_per_core": ok["requests_per_s"],
            "stamps_sold_per_s_per_core": sell_per_s_core,
            "payments_per_s_per_core_if_every_stamp_is_bought_fresh": 1 / (1 / ok["requests_per_s"] + 1 / sell_per_s_core),
            "cpu_ratio_sell_to_honour": sign_us[kind] / ok["cpu_us"] if ok["cpu_us"] else None}
    return out


class _Stub:
    """Just enough of a wallet for ``exposure_report``: one holding of ``usd`` USD at ``home``."""

    def __init__(self, home: str, usd: float):
        pk = "a" * 64
        self.keys = {pk: None}
        self.holdings = {"h": {"parcel": {"home": home, "asset": "USD", "amount": usd, "lock": {"op": "sig", "pk": pk}}}}


def bond_scenario(res: dict, A: dict) -> dict:
    """The worked scenario of docs/design/BONDS.md section 12, with ``sigil/exposure.py``'s own rules.

    The measured parts are the confirmation and claim times; the bond size, the payment size and rate, the
    detection delay and the value of what is stolen are the operator's or the world's.
    """
    costs = res["costs"] if "costs" in res else res
    lat = {n: v["median"] for n, v in ((int(k.split("_n")[1]), v) for k, v in costs["payment_latency"].items())}
    aud = costs["auditor"]["sign_wall_ms"]["median"]
    out = {"assumptions": {k: A[k] for k in ("bond_usd", "claimer_bps", "payments_per_s", "mean_payment_usd", "detection_s", "pledge_ttl_s")},
           "rows": []}
    r = A["claimer_bps"] / 10000
    for n in (4, 7, 16, 31):
        b = A["bond_usd"]
        # every witness bonded at b: B(C) is the sum of the cheapest 2q - n bonds
        report = {"n": n, "unbonded": [], "witnesses": [
            {"witness": f"w{i}", "bonds": [{"ok": True, "asset": "USD", "value": int(b), "ref": {"tx": "t", "i": i}}]} for i in range(n)]}
        cover = float(converted_cover(report, None))
        home = "c" * 64
        cap_value = int(cover * float(CAP_FRACTION))
        cap_report = exposure_report(_Stub(home, cap_value), {home: report})[home]
        over_report = exposure_report(_Stub(home, cap_value + 1), {home: report})[home]
        lat_s = lat.get(n, lat[max(lat)]) / 1e3
        claim_s = lat_s + aud / 1e3  # the claim is one payment at the bond's home plus the auditors' signatures
        window = A["detection_s"] + claim_s
        flow = A["payments_per_s"] * A["mean_payment_usd"]
        exposure_in_window = flow * window
        out["rows"].append({
            "n": n, "f": faults(n), "q": quorum(n), "colluders_needed": cover_needed(n), "bond_usd_each": b,
            "cover_usd": cover, "wallet_cap_usd": float(cap_report["cap"]), "cap_status_at_cap": cap_report["status"],
            "cap_status_just_over": over_report["status"],
            "deterrent_usd_if_claimer_is_the_attacker": cover * (1 - r),
            "confirmation_s_measured_sandbox": lat_s, "claim_s_measured_sandbox": claim_s,
            "window_s": window, "flow_usd_per_s": flow, "exposure_in_window_usd": exposure_in_window,
            "unprofitable_if_attacker_gain_below_usd": cover * (1 - r),
            "max_payments_per_s_at_cap": float(cap_report["cap"]) / (A["mean_payment_usd"] * window),
            "pledge_window_exposure_usd": flow * A["pledge_ttl_s"],
            "pledge_window_within_cap": flow * A["pledge_ttl_s"] <= float(cap_report["cap"]),
        })
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("results")
    for k, v in ASSUMPTIONS.items():
        ap.add_argument("--" + k.replace("_", "-"), type=type(v), default=v)
    a = ap.parse_args(argv)
    with open(a.results) as f:
        res = json.load(f)
    A = {k: getattr(a, k) for k in ASSUMPTIONS}
    out = report(res, A)
    out["bonds"] = bond_scenario(res, A)
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
