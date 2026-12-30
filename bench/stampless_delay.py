"""How long does a flood of forged seals delay an honest stampless repair (SPEC §5.1 step 4b, PAID_STAMPS 17)?

    python bench/stampless_delay.py --impl python|rust [--scenario NAME] [--repairs 10]

Four stamped daemons of one implementation on loopback, with a rate limit and ``--trusted-proxy 127.0.0.1/32``, so the
load generator can name any number of client addresses in ``X-Forwarded-For``. Some payments are sealed while one
member is left out; the attacker then sends that member forged seals (every one different, so none is remembered) and
an honest payee asks it to take the real seals, one repair at a time, retrying every two seconds. Printed: the seconds
each repair waited, and what was offered to the member. Scenarios: ``none``; ``steady-240`` / ``steady-2400`` (that
many addresses, taking turns); ``new-10`` / ``new-20`` / ``new-40`` (that many addresses never seen before per second,
four requests each, one failure allowance).
"""

import argparse
import copy
import http.client
import itertools
import json
import os
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

from common import Cluster, RUST_BIN  # noqa: E402

from sigil import Wallet, model  # noqa: E402
from sigil.server import RemoteNetwork  # noqa: E402

TOKEN = "bench-admin-token"
# name -> (kind of addresses, how many / how many new per second, requests per second offered)
SCENARIOS = {"none": (None, 0, 0),
             "steady-240": ("steady", 240, 60), "steady-2400": ("steady", 2400, 60), "steady-9600": ("steady", 9600, 200),
             "new-10": ("new", 10, 40), "new-20": ("new", 20, 80), "new-40": ("new", 40, 160)}
HONEST_EVERY = 2.0


def address(i: int) -> str:
    return f"10.{(i >> 16) & 255}.{(i >> 8) & 255}.{i & 255}"


class Member:
    """One member's ``/v0/spend``, each request on behalf of a client address."""

    def __init__(self, port: int):
        self.port = port
        self.local = threading.local()
        self.conns: list = []

    def close(self) -> None:
        for conn in self.conns:
            conn.close()

    def spend(self, client: str, request: dict) -> tuple[int, dict]:
        body = json.dumps({"request": request}).encode()
        for attempt in (0, 1):
            conn = getattr(self.local, "conn", None)
            if conn is None:
                conn = self.local.conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30)
                self.conns.append(conn)
            try:
                conn.request("POST", "/v0/spend", body, {"Content-Type": "application/json", "X-Forwarded-For": client})
                r = conn.getresponse()
                return r.status, json.loads(r.read())
            except (OSError, http.client.HTTPException):
                conn.close()
                self.local.conn = None
                if attempt:
                    raise


def forge(request: dict, n: int) -> dict:
    """The same request with a quorum of signatures that do not verify (``S`` below the group order, so the
    whole verification is done)."""
    votes = [dict(v, sig=v["sig"][:64] + f"{n:062x}" + "00") for v in request["seal"]["votes"]]
    return dict(request, seal=dict(request["seal"], votes=votes))


class Flood:
    def __init__(self, member: Member, request: dict, kind: str | None, size: int, rate: float):
        self.member, self.request, self.kind, self.size, self.rate = member, request, kind, size, rate
        self.stop = threading.Event()
        self.sent = self.refused_429 = 0
        self.pool = ThreadPoolExecutor(8)
        self.thread = threading.Thread(target=self.run, daemon=True)

    def one(self, client: str, n: int) -> None:
        status, _ = self.member.spend(client, forge(self.request, n))
        self.refused_429 += status == 429

    def run(self) -> None:
        start = time.monotonic()
        for n in itertools.count():
            due = start + n / self.rate
            if self.stop.wait(max(0.0, due - time.monotonic())):
                return
            client = address(n % self.size) if self.kind == "steady" else address(1_000_000 + n // 4)
            self.pool.submit(self.one, client, n + 1)
            self.sent += 1

    def __enter__(self):
        if self.kind is not None:
            self.thread.start()
        return self

    def __exit__(self, *exc):
        self.stop.set()
        if self.kind is not None:
            self.thread.join()
        self.pool.shutdown(cancel_futures=True)


def sealed_without_the_last(cluster: Cluster, cid: str, count: int) -> list:
    """``count`` requests, each a transition sealed by every member but the last, with that seal as evidence."""
    net = RemoteNetwork(cluster.directory(), timeout=10)
    for w in net.all_witnesses(cid):
        w.admin_token = TOKEN
    alice, bob = Wallet("alice", net, cid), Wallet("bob", net, cid)
    away = net.all_witnesses(cid)[-1]
    coins = [alice.issue(f"C{i}", 10) for i in range(count)]
    alice.buy_stamps(cid, count)
    net.down.add(away.pk)
    out = []
    for asset in coins:
        sigil = next(h["sigil"] for h in alice.holdings.values() if h["parcel"]["asset"] == asset)
        refs, outputs = alice.payment_outputs(asset, 10, bob.address())
        tid = alice.transact(refs, outputs)
        tx = alice.dossier.transitions[tid]
        p = alice.dossier.output(tx["body"]["inputs"][0])
        out.append({"sigil": sigil, "header": tx["header"], "home": p["home"], "lock": p["lock"], "salt": p["salt"],
                    "unlock": tx["unlocks"][sigil], "seal": copy.deepcopy(alice.dossier.seals[model.seal_key(sigil, tid)])})
    return out


def measure(impl: str, scenario: str, repairs: int = 10, warmup: float = 60.0, patience: float = 40.0,
            wrap: list | None = None) -> dict:
    kind, size, rate = SCENARIOS[scenario]
    with tempfile.TemporaryDirectory() as d:
        token = os.path.join(d, "token")
        with open(token, "w") as f:
            f.write(TOKEN + "\n")
        os.chmod(token, 0o600)
        cluster = Cluster(os.path.join(d, "c"), wrap=wrap)
        args = ["--stamps", "--admin-token", token, "--trusted-proxy", "127.0.0.1/32", "--rate-limit", "200",
                "--rate-burst", "1000"]
        cid = cluster.create("x", [impl] * 4, extra_args={impl: args})
        try:
            cluster.start_all()
            requests = sealed_without_the_last(cluster, cid, repairs + 1)
            member = Member(cluster.witnesses[cluster.indices(cid)[-1]]["port"])
            waits = []
            with Flood(member, requests[-1], kind, size, rate) as flood:
                started = time.monotonic()
                if kind is not None:
                    time.sleep(warmup)
                for i, req in enumerate(requests[:repairs]):
                    began, tries = time.monotonic(), 0
                    while True:
                        tries += 1
                        status, reply = member.spend(f"198.51.100.{i + 1}", req)
                        if "ok" in reply or time.monotonic() - began >= patience:
                            break
                        time.sleep(HONEST_EVERY)
                    waits.append({"seconds": round(time.monotonic() - began, 1), "tries": tries,
                                  "admitted": "ok" in reply, "last": None if "ok" in reply else reply.get("message")})
                elapsed = time.monotonic() - started
            return {"impl": impl, "scenario": scenario, "offered_per_s": round(flood.sent / elapsed, 1),
                    "refused_429": flood.refused_429, "admitted": sum(w["admitted"] for w in waits), "of": repairs,
                    "mean_wait_s": round(sum(w["seconds"] for w in waits) / repairs, 1),
                    "max_wait_s": max(w["seconds"] for w in waits), "patience_s": patience, "waits": waits}
        finally:
            cluster.stop_all()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--impl", choices=("python", "rust"), default="python")
    ap.add_argument("--scenario", action="append", choices=list(SCENARIOS))
    ap.add_argument("--repairs", type=int, default=10)
    ap.add_argument("--warmup", type=float, default=60.0)
    ap.add_argument("--patience", type=float, default=40.0)
    a = ap.parse_args()
    if a.impl == "rust" and not os.path.exists(RUST_BIN):
        print(f"{RUST_BIN} missing: cargo build --release --locked in rust/", file=sys.stderr)
        return 2
    for scenario in a.scenario or list(SCENARIOS):
        out = measure(a.impl, scenario, a.repairs, a.warmup, a.patience)
        print(json.dumps({k: v for k, v in out.items() if k != "waits"}), flush=True)
        print("  waits:", " ".join(f"{w['seconds']}{'' if w['admitted'] else '+'}" for w in out["waits"]), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
