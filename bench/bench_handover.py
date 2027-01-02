#!/usr/bin/env python3
"""How large a hand-over gets with the number of sigils a home holds, and what ADOPT costs (docs/BENCHMARKS.md).

Builds the FREEZE snapshots of ``q`` of the ``n`` members for N plain one-input payments (a ``bind`` with the
owner's authorisation and the member's own vote per sigil, all really signed), then sends ADOPT to a real
daemon, Rust and Python, twice: with the ``q`` snapshots as they were, and merged into one
(``merge_snapshots``), and with ``--how paged`` in pages (WIRE.md "Hand-over in pages"). Reports body
sizes, wall time and the daemon's peak resident memory; for ``paged`` also the time and peak of the new
member answering a FREEZE of what it adopted, in pages.

    python3 bench/bench_handover.py --sigils 1000,10000,100000 [--n 4]
    python3 bench/bench_handover.py --sigils 100000,300000 --how paged
"""

import argparse
import json
import os
import signal
import sys
import tempfile
import time
import urllib.error
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from bench.bench_costs import _spend_request  # noqa: E402
from sigil import KeyPair, model, paging  # noqa: E402
from sigil.charter import charter_body, charter_hash, faults, quorum, sign_charter  # noqa: E402
from sigil.encoding import canonical  # noqa: E402
from sigil.server import MAX_ADMIN_BODY, RemoteWitness  # noqa: E402
from sigil.succession import merge_snapshots  # noqa: E402
from sigil.witness import vote_payload  # noqa: E402
from sigil.witnessd import load_key  # noqa: E402
from tests.integration.harness import Constellations  # noqa: E402


def vote(kp: KeyPair, cid: str, sigil: str, tid: str) -> dict:
    v = {"constellation": cid, "version": 0, "witness": kp.pk, "sigil": sigil, "gen": 0, "tid": tid,
         "time": int(time.time())}
    v["sig"] = kp.sign("vote", vote_payload(v))
    return v


def snapshots(cid: str, voters: list, count: int) -> list:
    owner, exp = KeyPair.from_seed(b"bench-owner"), int(time.time()) + 86400
    out = [{} for _ in voters]
    for i in range(count):
        r = _spend_request(cid, owner, "handover", i, exp)
        sigil, tid = r["sigil"], model.transition_id(r["header"])
        bind = {"kind": "bind", "gen": 0,
                "auth": {k: r[k] for k in ("home", "lock", "salt", "unlock", "header")}}
        for snap, kp in zip(out, voters):
            snap[sigil] = [bind, {"kind": "vote", "vote": vote(kp, cid, sigil, tid)}]
    return out


def merged_logs(cid: str, voters: list, count: int):
    """What the merged hand-over holds, ``(sigil, canonical entries)`` in sigil order, made without ever
    holding the entries as objects (300 000 sigils would not fit)."""
    owner, exp = KeyPair.from_seed(b"bench-owner"), int(time.time()) + 86400
    out = []
    for i in range(count):
        r = _spend_request(cid, owner, "handover", i, exp)
        sigil, tid = r["sigil"], model.transition_id(r["header"])
        bind = {"kind": "bind", "gen": 0, "auth": {k: r[k] for k in ("home", "lock", "salt", "unlock", "header")}}
        out.append((sigil, [canonical(bind)] + [canonical({"kind": "vote", "vote": vote(kp, cid, sigil, tid)})
                                               for kp in voters]))
    out.sort()
    return out


def peak_rss_mb(pid: int) -> float:
    with open(f"/proc/{pid}/status") as f:
        return next(int(line.split()[1]) for line in f if line.startswith("VmHWM:")) / 1024


def adopt(tmp: str, kind: str, n: int, count: int, how: str) -> dict:
    c = Constellations(os.path.join(tmp, f"{kind}-{count}-{how}"))
    token = os.path.join(c.dir, "admin.token")
    with open(token, "w") as f:
        f.write("bench-admin-token-0123456789abcdef\n")
    os.chmod(token, 0o600)
    cid = c.create("big", ["python"] * n)
    old = [load_key(w["key"]) for w in c.witnesses]
    new = c.add_members(cid, [kind], {kind: ["--admin-token", token]})[0]
    with open(c.registry) as f:
        chain = json.load(f)[cid]
    body0 = chain[-1]["body"]
    keys = [c.expected_pk(new)] + [k.pk for k in old[1:]]
    body1 = charter_body(body0["name"], 1, keys, charter_hash(body0))
    c.write_chain(cid, chain + [{"body": body1, "sigs": {k.pk: sign_charter(k, body1) for k in old[:quorum(n)]}}])
    if how == "paged":
        return paged(c, token, kind, n, count, new, cid, body1, old)
    snaps = snapshots(cid, old[:quorum(n)], count)
    one = len(json.dumps(snaps[0]))
    t = time.perf_counter()
    sent = snaps if how == "separate" else [merge_snapshots(snaps)]
    merge_s = time.perf_counter() - t
    data = json.dumps({"constellation": cid, "version": 1, "snapshots": sent, "checkpoint": []}).encode()
    del snaps, sent
    row = {"daemon": kind, "n": n, "f": faults(n), "sigils": count, "how": how, "snapshot_bytes": one,
           "adopt_body_bytes": len(data), "over_cap": len(data) > MAX_ADMIN_BODY,
           "client_merge_s": round(merge_s, 3) if how == "merged" else None}
    c.start_all([new])
    try:
        req = urllib.request.Request(c.url(new) + "/v0/adopt", data=data, headers={
            "Content-Type": "application/json", "Authorization": "Bearer bench-admin-token-0123456789abcdef"})
        row["idle_rss_mb"] = round(peak_rss_mb(c.procs[new].pid))
        t = time.perf_counter()
        try:
            with urllib.request.urlopen(req, timeout=1800) as r:
                r.read()
            row["adopt_s"] = round(time.perf_counter() - t, 2)
        except (urllib.error.URLError, OSError) as e:
            row["error"] = str(e)[:200]
        row["peak_rss_mb"] = round(peak_rss_mb(c.procs[new].pid))
    finally:
        c.stop_all(signal.SIGKILL)
    return row


def paged(c, token: str, kind: str, n: int, count: int, new: int, cid: str, body1: dict, old: list) -> dict:
    t = time.perf_counter()
    logs = merged_logs(cid, old[:quorum(n)], count)
    pages = paging.cut(logs, paging.PAGE_BYTES)
    del logs
    size = sum(map(len, pages))
    row = {"daemon": kind, "n": n, "f": faults(n), "sigils": count, "how": "paged", "bytes": size,
           "pages": len(pages), "over_cap": size > paging.MAX_HANDOVER_BYTES,
           "client_build_s": round(time.perf_counter() - t, 1)}
    if row["over_cap"]:
        return row
    c.start_all([new])
    pid = c.procs[new].pid
    try:
        w = RemoteWitness(c.url(new), 60, admin_token="bench-admin-token-0123456789abcdef")
        row["idle_rss_mb"] = round(peak_rss_mb(pid))
        t = time.perf_counter()
        w.handover(cid, 1, charter_hash(body1), pages, [])
        row["adopt_s"] = round(time.perf_counter() - t, 2)
        row["peak_rss_mb"] = round(peak_rss_mb(pid))
        del pages
        # The new member as a source: its FREEZE answered in pages. Writing 5 resets the peak.
        with open(f"/proc/{pid}/clear_refs", "w") as f:
            f.write("5")
        row["rss_before_freeze_mb"] = round(peak_rss_mb(pid))
        keys = [c.expected_pk(new)] + [k.pk for k in old[1:]]
        body2 = charter_body(body1["name"], 2, keys, charter_hash(body1))
        fetched = [0, 0]

        def page(data: bytes):
            fetched[0] += 1
            fetched[1] += len(data)

        t = time.perf_counter()
        out = w._call("freeze", {"charter": body2, "page_bytes": paging.PAGE_BYTES}, budget=3600)
        for i in range(out.get("pages", 0)):
            page(canonical(w._call("snapshot_page", {"capture": out["capture"], "index": i})["page"]))
        row["freeze_s"] = round(time.perf_counter() - t, 2)
        row["freeze_pages"], row["freeze_bytes"] = fetched
        row["freeze_peak_rss_mb"] = round(peak_rss_mb(pid))
    finally:
        c.stop_all(signal.SIGKILL)
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sigils", default="1000,10000,100000")
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--kinds", default="rust,python")
    ap.add_argument("--how", default="separate,merged,paged")
    a = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="sigil-handover-") as tmp:
        for count in map(int, a.sigils.split(",")):
            for kind in a.kinds.split(","):
                for how in a.how.split(","):
                    print(json.dumps(dict(adopt(tmp, kind, a.n, count, how), load=os.getloadavg()[0])), flush=True)


if __name__ == "__main__":
    main()
