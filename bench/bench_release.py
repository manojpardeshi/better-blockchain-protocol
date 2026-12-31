#!/usr/bin/env python3
"""What releasing a pledge costs (SPEC §5.8, docs/BENCHMARKS.md).

A Python wallet authorises payments it never sends, waits for them to expire, and releases them one by one
against real daemons over loopback HTTP. A release asks every member and standby member four things in turn,
one request at a time: STATUS, then the three round trips of the certificate (UNHELD, RECEIPT, EXPIRE).

    python3 bench/bench_release.py --kind rust|python [--committee 4] [--releases 20] [--reps 5]
"""

import argparse
import json
import os
import signal
import statistics
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from sigil.server import RemoteNetwork, RemoteWitness  # noqa: E402
from sigil.wallet import Wallet  # noqa: E402
from tests.integration.harness import Constellations, wait_until  # noqa: E402

CALLS = ("status", "unheld", "receipt", "expire")


def one_run(kind: str, committee: int, releases: int) -> dict:
    with tempfile.TemporaryDirectory(prefix="sigil-release-") as tmp:
        c = Constellations(tmp)
        cid = c.create("rel", [kind] * 4, committee=[kind] * committee or None, dead_man=600)
        c.start_all()
        spent = {name: 0.0 for name in CALLS}
        count = dict.fromkeys(CALLS, 0)
        original = RemoteWitness._call

        def timed(self, method, body):
            t = time.perf_counter()
            try:
                return original(self, method, body)
            finally:
                if method in spent:
                    spent[method] += time.perf_counter() - t
                    count[method] += 1

        try:
            net = RemoteNetwork({cid: c.urls(c.indices(cid))},
                                committees={cid: c.urls(c.indices(cid, role="standby"))} if committee else None)
            alice, bob = Wallet("alice", net, cid, pledge_ttl=30, max_skew=1), Wallet("bob", net, cid)
            coins = [alice.issue("USD", 10) for _ in range(releases)]
            for coin in coins:
                header, body, _ = alice.prepare(*alice.payment_outputs(coin, 1, bob.address()))
                alice.authorise(header, body)
            sigils = list(alice.pledged)
            wait_until(max(p[2] for p in alice.pledged.values()) + 2.5, "the authorisations to expire")
            RemoteWitness._call = timed
            times = []
            for sigil in sigils:
                t = time.perf_counter()
                if not alice.unpledge_if_unbound(sigil):
                    raise RuntimeError("a release failed")
                times.append((time.perf_counter() - t) * 1e3)
            if alice.release_warnings or alice.release_report():
                raise RuntimeError("a release was not final")
        finally:
            RemoteWitness._call = original
            c.stop_all(signal.SIGTERM)
        return {"release_p50_ms": statistics.median(times),
                **{f"{name}_ms": spent[name] * 1e3 / releases for name in CALLS},
                **{f"{name}_requests": count[name] / releases for name in CALLS}}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", choices=("rust", "python"), default="rust")
    ap.add_argument("--committee", type=int, default=0)
    ap.add_argument("--releases", type=int, default=20)
    ap.add_argument("--reps", type=int, default=5)
    a = ap.parse_args()
    runs = [one_run(a.kind, a.committee, a.releases) for _ in range(a.reps)]
    out = {"bench": "release", "kind": a.kind, "committee": a.committee, "releases": a.releases,
           "loadavg_end": list(os.getloadavg()), "runs": runs,
           "median": {k: statistics.median(r[k] for r in runs) for k in runs[0]},
           "release_p50_ms_range": [min(r["release_p50_ms"] for r in runs), max(r["release_p50_ms"] for r in runs)]}
    print(json.dumps(out))


if __name__ == "__main__":
    main()
