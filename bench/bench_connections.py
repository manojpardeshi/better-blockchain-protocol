#!/usr/bin/env python3
"""Re-measure every HTTP figure of docs/BENCHMARKS.md that depended on kept-alive connections.

The witness closes each connection after its reply (WIRE.md "Request framing"), so these are all one
connection per request: SPEND at 1, 16 and 64 clients (the cost suite's spend_http, plus 64), by committee
size, the reject path, the memory store against redb, and the release path (bench_release.py). Each
figure is the median of ``--reps`` runs, with the load average taken before and after each section.

    cargo build --release --locked --manifest-path rust/Cargo.toml
    python3 bench/bench_connections.py --reps 5 --out bench/results-connections.json
"""

import argparse
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from costs import (KINDS, SPEND_KEYS, Lab, _pick, environment, environment_end, py_json, reject_http,  # noqa: E402
                   spend_committee, spend_http, summarise)
from run_all import http_server, rust, write_results  # noqa: E402

BENCH = os.path.dirname(os.path.abspath(__file__))


def clients64(lab: Lab, reps: int) -> dict:
    out: dict = {}
    for _ in range(reps):
        with lab.server("rust") as (url, pid):
            lab.load(url, pid, 300, 16)
            out.setdefault("rust_http_c64", []).append(_pick(lab.load(url, pid, 6000, 64), *SPEND_KEYS))
    return {k: summarise(v, "votes_per_s") for k, v in out.items()}


def memory_store(reps: int) -> dict:
    out: dict = {}
    for _ in range(reps):
        for name, extra in (("redb", ["--threads", "1"]), ("memory", ["--threads", "1", "--unsafe-memory-store"])):
            with http_server("rust", extra, "0") as c:
                out.setdefault(name, []).append(rust("http", "--url", c.url(0), "--n", "20000", "--concurrency", "16",
                                                     "--gen-threads", "3", pin="1-3"))
    return {k: summarise(v, "votes_per_s") for k, v in out.items()}


def release(reps: int) -> dict:
    return {f"{kind}_committee{size}": py_json([sys.executable, os.path.join(BENCH, "bench_release.py")],
                                               "--kind", kind, "--committee", size, "--reps", reps)
            for kind in KINDS for size in (0, 4)}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--out", default=os.path.join(BENCH, "results-connections.json"))
    a = ap.parse_args()
    res: dict = {"environment": environment(tempfile.gettempdir(), "")}

    def section(name, fn):
        print(name, "...", flush=True)
        before = os.getloadavg()
        res[name] = fn()
        res.setdefault("loadavg", {})[name] = [list(before), list(os.getloadavg())]
        write_results(a.out, res)

    with tempfile.TemporaryDirectory(prefix="sigil-conn-") as root:
        lab_dir = os.path.join(root, "lab")
        os.makedirs(lab_dir)
        lab = Lab(lab_dir, False, 4, stamp_pool=5000)
        try:
            section("release", lambda: release(a.reps))
            section("spend_http", lambda: spend_http(lab, False, a.reps))
            section("clients64", lambda: clients64(lab, a.reps))
            section("memory_store", lambda: memory_store(a.reps))
            section("reject_http", lambda: reject_http(lab, False, a.reps))
        finally:
            lab.close()
        section("spend_committee", lambda: spend_committee(False, a.reps, root))
    environment_end(res["environment"])
    write_results(a.out, res)


if __name__ == "__main__":
    main()
