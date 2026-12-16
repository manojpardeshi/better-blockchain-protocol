#!/usr/bin/env python3
"""Cost measurements for docs/BENCHMARKS.md, docs/design/PAID_STAMPS.md and docs/design/BONDS.md.

Each subcommand prints one JSON object. ``bench/costs.py`` (called by ``bench/run_all.py``) drives them
and the HTTP load generator; they can be run alone:

    python3 bench/bench_costs.py stampkey   --out DIR --pool-size 8000      # RSA stamp key + a pool of valid stamps
    python3 bench/bench_costs.py corpus     --dir D --cid CID --n 4000 --pool DIR/pool.json
    python3 bench/bench_costs.py stampmicro --iters 200                     # reference stamp and signature primitives
    python3 bench/bench_costs.py desk       --witness-url URL --stamp-token T [--depths 1,10,100]
    python3 bench/bench_costs.py storegrowth --sizes 500,2500
    python3 bench/bench_costs.py fillstore  --store PATH --cid CID --records 10000
    python3 bench/bench_costs.py auditor    --reps 20

All of it is "sandbox" measurement: see docs/BENCHMARKS.md for what that does and does not mean.
"""

import argparse
import json
import os
import re
import secrets
import shutil
import statistics
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import ROOT, manual_spend  # noqa: E402,F401  (ROOT puts the repository on sys.path)

from sigil import KeyPair, Network, Wallet, model, wallet_store  # noqa: E402
from sigil.charter import Registry, charter_body, constellation_id  # noqa: E402
from sigil.locks import empty_unlock, sig, sign_unlock  # noqa: E402
from sigil.stamps import StampMint, blind, full_domain_hash, unblind, verify_stamp  # noqa: E402
from sigil.store import WitnessStore  # noqa: E402
from sigil.witness import Witness  # noqa: E402

SAMPLE_CAP = 120


def _thin(xs: list, cap: int = SAMPLE_CAP) -> list:
    if len(xs) <= cap:
        return [round(x, 4) for x in xs]
    step = len(xs) / cap
    return [round(xs[int(i * step)], 4) for i in range(cap)]


def pct(xs, p):
    xs = sorted(xs)
    return xs[round((len(xs) - 1) * p)] if xs else 0.0


def stats(xs: list) -> dict:
    """Summary of raw samples (any unit), plus the samples themselves (thinned to ``SAMPLE_CAP``)."""
    if not xs:
        return {"n": 0}
    return {"n": len(xs), "median": statistics.median(xs), "mean": statistics.fmean(xs), "min": min(xs),
            "p10": pct(xs, 0.1), "p90": pct(xs, 0.9), "p99": pct(xs, 0.99), "max": max(xs), "samples": _thin(xs)}


def timed(fn, reps: int, unit: float = 1e6) -> dict:
    """``reps`` calls of ``fn``, each timed on its own; the unit is 1e6 for microseconds."""
    out = []
    for _ in range(reps):
        t = time.perf_counter()
        fn()
        out.append((time.perf_counter() - t) * unit)
    return stats(out)


# ------------------------------------------------------------------ stamp key and corpus

def _rsa_with_crt(bits: int = 2048):
    from cryptography.hazmat.primitives.asymmetric import rsa
    key = rsa.generate_private_key(public_exponent=65537, key_size=bits)
    nums = key.private_numbers()
    return nums


def _crt_signer(nums):
    """``m -> m^d mod n`` through the CRT: about four times cheaper than the witness's plain ``pow``."""
    p, q, dp, dq, qinv = nums.p, nums.q, nums.dmp1, nums.dmq1, nums.iqmp

    def sign(m: int) -> int:
        s1, s2 = pow(m % p, dp, p), pow(m % q, dq, q)
        return s2 + q * ((qinv * (s1 - s2)) % p)
    return sign


def cmd_stampkey(a) -> dict:
    """An RSA stamp key for the benchmark witnesses, and ``--pool-size`` valid stamps signed with the CRT
    (so the pool costs about a millisecond each, not the 5 ms the witness's plain ``pow`` takes)."""
    os.makedirs(a.out, exist_ok=True)
    nums = _rsa_with_crt(a.bits)
    n, e, d = nums.public_numbers.n, nums.public_numbers.e, nums.d
    sign = _crt_signer(nums)
    side = os.path.join(a.out, "stamps.json")
    fd = os.open(side, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump({k: format(v, "x") for k, v in (("n", n), ("e", e), ("d", d))}, f)
    pool = []
    t0 = time.perf_counter()
    for _ in range(a.pool_size):
        serial = secrets.token_hex(16)
        s = sign(full_domain_hash(n, serial))
        assert pow(s, e, n) == full_domain_hash(n, serial)
        pool.append({"serial": serial, "sig": format(s, "x")})
    with open(os.path.join(a.out, "pool.json"), "w") as f:
        json.dump(pool, f)
    return {"bench": "stampkey", "bits": a.bits, "pool": len(pool), "seconds": time.perf_counter() - t0,
            "stamp_bytes": len(json.dumps(pool[0], separators=(",", ":"))) if pool else 0}


def _spend_request(cid: str, owner: KeyPair, tag: str, i: int, exp: int, home: str | None = None) -> dict:
    lock = sig(owner.pk)
    salt = f"{tag}-{i:08}"
    s = model.sigil_of({"home": home or cid, "lock": lock, "salt": salt})
    h = {"inputs": [[s, 0]], "body": "b" * 64}
    tid = model.transition_id(h)
    u = empty_unlock(exp)
    u["sigs"][owner.pk] = sign_unlock(owner, s, tid, exp)
    return {"sigil": s, "header": h, "home": home or cid, "lock": lock, "salt": salt, "unlock": u}


def cmd_corpus(a) -> dict:
    """Request-body files (one JSON body per line) for each request class a stamp-requiring witness sees."""
    os.makedirs(a.dir, exist_ok=True)
    owner = KeyPair.from_seed(b"bench-owner")
    exp = int(time.time()) + 86400
    with open(a.pool) as f:
        pool = json.load(f)
    n = a.n
    if len(pool) < 2 * n:
        raise SystemExit(f"stamp pool holds {len(pool)} stamps; {2 * n} are needed")
    tag = f"corpus-{os.getpid()}-{secrets.token_hex(3)}"
    wrong_home = "00" * 32

    def write(name: str, bodies: list) -> int:
        with open(os.path.join(a.dir, name + ".jsonl"), "w") as f:
            for b in bodies:
                f.write(json.dumps({"request": b}, separators=(",", ":")) + "\n")
        return sum(len(json.dumps({"request": b}, separators=(",", ":"))) for b in bodies) // max(1, len(bodies))

    out = {}
    ok = []
    for i in range(n):
        r = _spend_request(a.cid, owner, tag + "-ok", i, exp)
        r["stamp"] = pool[i]
        ok.append(r)
    out["ok_stamped"] = write("ok_stamped", ok)
    ns = [_spend_request(a.cid, owner, tag + "-ns", i, exp) for i in range(n)]
    out["no_stamp"] = write("no_stamp", ns)
    bad = []
    for i in range(n):
        r = _spend_request(a.cid, owner, tag + "-bad", i, exp)
        r["stamp"] = {"serial": secrets.token_hex(16), "sig": secrets.token_hex(256)}
        bad.append(r)
    out["bad_stamp"] = write("bad_stamp", bad)
    burn = []
    for i in range(n):
        r = _spend_request(a.cid, owner, tag + "-burn", i, exp, home=wrong_home)
        r["stamp"] = pool[n + i]
        burn.append(r)
    out["burn"] = write("burn", burn)
    with open(os.path.join(a.dir, "garbage.jsonl"), "w") as f:
        for i in range(n):
            f.write("{" + "x" * 600 + str(i) + "\n")
    out["garbage"] = 603
    return {"bench": "corpus", "n": n, "mean_body_bytes": out}


# ------------------------------------------------------------------ primitives

def cmd_stampmicro(a) -> dict:
    from sigil.crypto import KeyPair as KP
    from sigil.crypto import verify as ed_verify
    nums = _rsa_with_crt(2048)
    n, e, d = nums.public_numbers.n, nums.public_numbers.e, nums.d
    mint = StampMint.from_numbers(n, e, d)
    pub = mint.public
    serial = secrets.token_hex(16)
    b, r = blind(pub, serial)
    s = mint.sign_blinded(b)
    stamp = {"serial": serial, "sig": format(unblind(pub, s, r), "x")}
    assert verify_stamp(pub, stamp)
    bad = {"serial": serial, "sig": format(unblind(pub, s, r) ^ 1, "x")}
    it = a.iters
    fresh = [{"serial": secrets.token_hex(16)} for _ in range(it)]
    for f in fresh:
        f["sig"] = stamp["sig"]
    owner = KP.from_seed(b"micro-owner")
    msg = {"sigil": "a" * 64, "tid": "b" * 64, "expires": 1 << 40}
    ed_sig = owner.sign("unlock", msg)
    out = {
        "stamp_blind_us": timed(lambda: blind(pub, serial), it),
        "stamp_sign_blinded_us": timed(lambda: mint.sign_blinded(b), max(20, it // 4)),
        "stamp_unblind_us": timed(lambda: unblind(pub, s, r), it),
        "stamp_verify_valid_us": timed(lambda: verify_stamp(pub, stamp), it),
        "stamp_verify_invalid_us": timed(lambda: verify_stamp(pub, bad), it),
        "stamp_fdh_us": timed(lambda: full_domain_hash(n, serial), it),
        "ed25519_sign_us": timed(lambda: owner.sign("unlock", msg), it),
        "ed25519_verify_us": timed(lambda: ed_verify(owner.pk, "unlock", msg, ed_sig), it),
    }
    # redeem: a valid first redemption (verify + set insert), then the replay (set lookup only)
    mint2 = StampMint.from_numbers(n, e, d)
    stamps = []
    for _ in range(min(it, 100)):
        sr = secrets.token_hex(16)
        bb, rr = blind(pub, sr)
        stamps.append({"serial": sr, "sig": format(unblind(pub, mint2.sign_blinded(bb), rr), "x")})
    t = []
    for st in stamps:
        t0 = time.perf_counter()
        assert mint2.redeem(st)
        t.append((time.perf_counter() - t0) * 1e6)
    out["stamp_redeem_valid_us"] = stats(t)
    t = []
    for st in stamps:
        t0 = time.perf_counter()
        assert not mint2.redeem(st)
        t.append((time.perf_counter() - t0) * 1e6)
    out["stamp_redeem_replay_us"] = stats(t)
    return {"bench": "python_stampmicro", "rsa_bits": 2048, "rows": out}


# ------------------------------------------------------------------ the desk

class _Phases:
    """Wrap methods to add up the wall time and the call count spent in each, for one order at a time."""

    def __init__(self):
        self.t: dict = {}
        self.calls: dict = {}
        self._undo: list = []

    def wrap(self, obj, name: str, label: str | None = None):
        label = label or name
        orig = getattr(obj, name)

        def inner(*a, **kw):
            t0 = time.perf_counter()
            try:
                return orig(*a, **kw)
            finally:
                self.t[label] = self.t.get(label, 0.0) + time.perf_counter() - t0
                self.calls[label] = self.calls.get(label, 0) + 1

        setattr(obj, name, inner)
        self._undo.append((obj, name, orig))

    def reset(self):
        self.t.clear()
        self.calls.clear()

    def restore(self):
        for obj, name, orig in reversed(self._undo):
            setattr(obj, name, orig)


def _build_deep_coin(alice: Wallet, bob: Wallet, asset: str, net, depth: int):
    """Pass one coin back and forth until it has ``depth`` hops of history; return its holder."""
    holders = (alice, bob)
    for i in range(depth):
        src, dst = holders[i % 2], holders[(i + 1) % 2]
        src.pay(dst, asset, 100)
        net.clock.advance(1)
    return holders[depth % 2]


def cmd_desk(a) -> dict:
    """Quote, purchase, starter and buyer costs of the stamp desk, against a real stamp-selling witness.

    The desk's payment home (4 witnesses) is the in-process reference ``Network``: what the payer's and the
    desk's wallets do there is Python CPU, with no network round trips (they are counted, not waited for).
    The stamp-selling witness is a separate process (``--witness-url``) reached over loopback HTTP, as the
    desk reaches it in a deployment: one HTTP call per blind signature.
    """
    from sigil.desk import BadRequest, Desk, DeskStore, Refused
    from sigil.server import RemoteWitness
    from sigil.witness import Witness as W

    tmp = tempfile.mkdtemp(prefix="sigil-deskbench-")
    sim = Network()
    clock = sim.clock
    H = sim.create_constellation("home", a.home_witnesses)
    alice = Wallet("alice", sim, H, clock=clock)
    usd = alice.issue("USD", 10 ** 9)
    # the payer's and the desk's coins live at H; give the payer a pile of coins to pay with
    key = KeyPair.generate()
    wallet_dir, db_path = os.path.join(tmp, "wallet"), os.path.join(tmp, "desk.db")
    dwallet = Wallet("desk", sim, H, clock=clock)
    dwallet.on_pledge = lambda w: wallet_store.save(w, wallet_dir)
    wallet_store.save(dwallet, wallet_dir)
    witness = RemoteWitness(a.witness_url, admin_token=a.stamp_token)
    price = 5
    desk = Desk(dwallet, wallet_dir, DeskStore(db_path), witness, key, asset=usd, price=price, payment_home=H,
                public_url="http://127.0.0.1:1", clock=clock, starter_count=10 ** 6, max_batch=64,
                max_open_per_client=10 ** 6, max_open_total=10 ** 9)
    public = witness.stamps.public
    ph = _Phases()
    ph.wrap(dwallet.verifier, "verify_parcel", "verify_payment")
    ph.wrap(dwallet, "receive", "take_custody")
    ph.wrap(desk, "_signatures", "blind_sign_via_witness")
    ph.wrap(desk, "_save", "wallet_save")
    ph.wrap(W, "status", "home_status")
    out: dict = {"bench": "python_desk", "home_witnesses": a.home_witnesses, "price": price, "stamp_bits": public["n"].bit_length()}

    def pid() -> str:
        return secrets.token_hex(32)

    def pay(quote: dict, who=alice, amount=None) -> tuple:
        refs, outputs = who.payment_outputs(quote["asset"], amount or quote["amount"], quote["address"])
        t0 = time.perf_counter()
        tid = who.transact(refs, outputs)
        t_pay = time.perf_counter() - t0
        payment = {"dossier": json.loads(who.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}
        return payment, t_pay

    # ---- quotes
    ids = [pid() for _ in range(a.reps)]
    q_t, quotes = [], []
    for i in ids:
        t0 = time.perf_counter()
        quotes.append(desk.quote(i, 1, f"client-{i[:4]}"))
        q_t.append((time.perf_counter() - t0) * 1e3)
    out["quote_ms"] = stats(q_t)
    out["quote_reply_bytes"] = len(json.dumps({"ok": quotes[0]}))
    q_again = []
    for i in ids:
        t0 = time.perf_counter()
        desk.quote(i, 1, f"client-{i[:4]}")
        q_again.append((time.perf_counter() - t0) * 1e3)
    out["quote_replay_ms"] = stats(q_again)

    # ---- cheap rejections
    cheap = {}
    cheap["bad_purchase_id"] = timed(lambda: _expect(BadRequest, lambda: desk.purchase("zz", {"dossier": {}, "refs": []}, ["1"])), 50, 1e3)
    cheap["unknown_purchase"] = timed(lambda: _expect(Refused, lambda: desk.purchase(pid(), {"dossier": {"transitions": {}, "seals": {}, "charters": {}}, "refs": [{"tx": "a" * 64, "i": 0}]}, ["2"])), 50, 1e3)
    out["cheap_rejections_ms"] = cheap

    # ---- open quotes: every quote makes a key and a sigil in the desk wallet, saved whole before it is answered
    scaling = []
    sd = tempfile.mkdtemp(prefix="sigil-quotescale-")
    swallet = Wallet("scale", sim, H, clock=clock)
    swallet_dir = os.path.join(sd, "wallet")
    swallet.on_pledge = lambda w: wallet_store.save(w, swallet_dir)
    wallet_store.save(swallet, swallet_dir)
    sdesk = Desk(swallet, swallet_dir, DeskStore(os.path.join(sd, "desk.db")), witness, key, asset=usd, price=price,
                 payment_home=H, public_url="http://127.0.0.1:1", clock=clock, starter_count=0, max_batch=64,
                 max_open_per_client=10 ** 9, max_open_total=10 ** 9)
    done, ms = 0, []
    for target in a.open_quotes:
        while done < target:
            t0 = time.perf_counter()
            sdesk.quote(pid(), 1, "flood")
            ms.append((time.perf_counter() - t0) * 1e3)
            done += 1
        window = ms[-min(20, len(ms)):]
        scaling.append({"open_quotes": done, "quote_ms_median_of_last_20": statistics.median(window),
                        "wallet_dir_bytes": _file_bytes(swallet_dir)})
    out["quote_scaling"] = scaling
    sdesk.store.close()
    shutil.rmtree(sd, ignore_errors=True)

    # ---- full orders by batch size
    orders = {}
    for count in a.counts:
        rows = {"cpu_ms": [], "wall_ms": [], "phases_ms": {}, "buyer": {}, "purchase_bytes": [], "reply_bytes": []}
        buyer = {"blind_ms": [], "pay_ms": [], "unblind_verify_ms": []}
        for _ in range(a.order_reps):
            i = pid()
            q = desk.quote(i, count, "buyer")
            serials = [secrets.token_hex(16) for _ in range(count)]
            t0 = time.perf_counter()
            pairs = [blind(public, s) for s in serials]
            buyer["blind_ms"].append((time.perf_counter() - t0) * 1e3)
            payment, t_pay = pay(q)
            buyer["pay_ms"].append(t_pay * 1e3)
            blinded_hex = [format(b_, "x") for b_, _r in pairs]
            body = json.dumps({"purchase_id": i, "payment": payment, "blinded": blinded_hex})
            rows["purchase_bytes"].append(len(body))
            ph.reset()
            cpu0, w0 = time.process_time(), time.perf_counter()
            reply = desk.purchase(i, payment, blinded_hex)
            rows["cpu_ms"].append((time.process_time() - cpu0) * 1e3)
            rows["wall_ms"].append((time.perf_counter() - w0) * 1e3)
            for k, v in ph.t.items():
                rows["phases_ms"].setdefault(k, []).append(v * 1e3)
            rows["phases_ms"].setdefault("home_status_calls", []).append(ph.calls.get("home_status", 0))
            rows["reply_bytes"].append(len(json.dumps({"ok": reply})))
            t0 = time.perf_counter()
            for (b_, r_), s, sg in zip(pairs, serials, reply["signatures"]):
                assert verify_stamp(public, {"serial": s, "sig": format(unblind(public, int(sg, 16), r_), "x")})
            buyer["unblind_verify_ms"].append((time.perf_counter() - t0) * 1e3)
        orders[str(count)] = {
            "desk_process_cpu_ms": stats(rows["cpu_ms"]), "desk_wall_ms": stats(rows["wall_ms"]),
            "phases_ms": {k: stats(v) for k, v in rows["phases_ms"].items()},
            "buyer_ms": {k: stats(v) for k, v in buyer.items()},
            "purchase_request_bytes": statistics.median(rows["purchase_bytes"]),
            "purchase_reply_bytes": statistics.median(rows["reply_bytes"]),
        }
    out["orders"] = orders

    # ---- starter
    st_t = []
    for i in range(a.reps):
        bl = [format(blind(public, secrets.token_hex(16))[0], "x") for _ in range(3)]
        t0 = time.perf_counter()
        desk.starter(bl, f"starter-{i}")
        st_t.append((time.perf_counter() - t0) * 1e3)
    out["starter_3_ms"] = stats(st_t)

    # ---- desk storage per stamp
    db_before = _db_bytes(db_path)
    wal_before = _file_bytes(wallet_dir)
    n_before = len(desk.store.by_state("delivered"))
    desk.store.db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    out["desk_storage"] = {"delivered_rows": n_before, "desk_db_bytes": _db_bytes(db_path), "wallet_dir_bytes": _file_bytes(wallet_dir),
                           "db_bytes_before": db_before, "wallet_bytes_before": wal_before}
    out["desk_storage"]["stamps_sold"] = sum(a.counts) * a.order_reps
    out["stamp_bytes"] = {"serial_hex": 32, "sig_hex": public["n"].bit_length() // 4,
                          "json": len(json.dumps({"serial": "0" * 32, "sig": "0" * (public["n"].bit_length() // 4)}, separators=(",", ":")))}

    # ---- payment depth: what a long history costs the desk (accepted, and rejected after verifying)
    depth_rows = []
    for depth in a.depths:
        row = {"depth": depth}
        carol, dave = Wallet(f"carol{depth}", sim, H, clock=clock), Wallet(f"dave{depth}", sim, H, clock=clock)
        alice.pay(carol, usd, 1000)
        holder = _build_deep_coin(carol, dave, usd, sim, depth)
        for attempt in ("wrong_amount", "wrong_amount_second_attempt_same_history", "accepted"):
            q = desk.quote(pid(), 1, "buyer")
            amount = q["amount"] if attempt == "accepted" else q["amount"] - 1
            refs, outputs = holder.payment_outputs(q["asset"], amount, q["address"])
            tid = holder.transact(refs, outputs)
            payment = {"dossier": json.loads(holder.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}
            if attempt == "wrong_amount":
                row["payment_bytes"] = len(json.dumps(payment))
                row["transitions"] = len(payment["dossier"]["transitions"])
            if attempt == "accepted":
                bl = [format(blind(public, secrets.token_hex(16))[0], "x")]
                ph.reset()
                cpu0, w0 = time.process_time(), time.perf_counter()
                desk.purchase(q["purchase_id"], payment, bl)
                row[attempt] = {"desk_process_cpu_ms": (time.process_time() - cpu0) * 1e3,
                                "wall_ms": (time.perf_counter() - w0) * 1e3,
                                "phases_ms": {k: v * 1e3 for k, v in ph.t.items()},
                                "home_status_calls": ph.calls.get("home_status", 0)}
            else:
                row[attempt] = _reject_timing(desk, ph, q, payment, price)
                row[attempt]["home_status_calls"] = ph.calls.get("home_status", 0)
        depth_rows.append(row)
    out["by_payment_depth"] = depth_rows
    ph.restore()
    desk.store.close()
    shutil.rmtree(tmp, ignore_errors=True)
    return out


def _expect(exc, fn):
    try:
        fn()
    except exc:
        return
    raise AssertionError("expected a refusal")


def _reject_timing(desk, ph, quote, payment, price) -> dict:
    from sigil.desk import Refused
    ph.reset()
    cpu0, w0 = time.process_time(), time.perf_counter()
    blinded = [format(secrets.randbelow(desk.witness.stamps.public["n"] - 2) + 1, "x")]
    try:
        desk.purchase(quote["purchase_id"], payment, blinded)
        raise AssertionError("the desk accepted a short payment")
    except Refused as e:
        msg = str(e)
    return {"desk_process_cpu_ms": (time.process_time() - cpu0) * 1e3, "wall_ms": (time.perf_counter() - w0) * 1e3,
            "phases_ms": {k: v * 1e3 for k, v in ph.t.items()}, "refusal": msg}


def _file_bytes(path: str) -> int:
    total = 0
    for root, _d, files in os.walk(path):
        for f in files:
            total += os.path.getsize(os.path.join(root, f))
    return total


def _db_bytes(path: str) -> int:
    return sum(os.path.getsize(p) for p in (path, path + "-wal", path + "-shm") if os.path.exists(p))


# ------------------------------------------------------------------ the store

def _constellation(n: int, tag: str):
    keys = [KeyPair.from_seed(f"{tag}-{i}".encode()) for i in range(n)]
    body = charter_body(tag, 0, [k.pk for k in keys], None)
    cid = constellation_id(body)
    reg = Registry()
    reg.add_chain(cid, [{"body": body, "sigs": {}}])
    return keys, cid, reg


def _mint():
    nu = _rsa_with_crt(2048)
    return StampMint.from_numbers(nu.public_numbers.n, nu.public_numbers.e, nu.d), _crt_signer(nu)


def cmd_storegrowth(a) -> dict:
    """Bytes the Python (SQLite) store grows per sealed input, with and without a stamp row."""
    rows = []
    for stamps in (False, True):
        pts = []
        for n in a.sizes:
            tmp = tempfile.mkdtemp(prefix="sigil-storegrowth-")
            keys, cid, reg = _constellation(4, "growth")
            st = WitnessStore(os.path.join(tmp, "w.db"))
            mint, crt = _mint() if stamps else (None, None)
            w = Witness(keys[0], reg, lambda: int(time.time()), stamp_mint=mint, store=st)
            w.join(cid, 0)
            owner = KeyPair.from_seed(b"growth-owner")
            exp = int(time.time()) + 86400
            base = _db_total(st, tmp)
            for i in range(n):
                r = _spend_request(cid, owner, f"g{int(stamps)}", i, exp)
                if stamps:
                    sr = secrets.token_hex(16)
                    r["stamp"] = {"serial": sr, "sig": format(crt(full_domain_hash(mint.n, sr)), "x")}
                w.spend(r)
            end = _db_total(st, tmp)
            kinds = dict((k, (c, b)) for k, c, b in st.db.execute(
                "SELECT kind, COUNT(*), SUM(LENGTH(CAST(key AS BLOB)) + LENGTH(CAST(value AS BLOB))) FROM log GROUP BY kind"))
            st.close()
            shutil.rmtree(tmp, ignore_errors=True)
            pts.append({"inputs": n, "db_bytes": end, "db_bytes_empty": base, "payload_by_kind": kinds})
        slope = (pts[-1]["db_bytes"] - pts[0]["db_bytes"]) / (pts[-1]["inputs"] - pts[0]["inputs"])
        rows.append({"stamps": stamps, "points": pts, "bytes_per_input": slope})
    return {"bench": "python_storegrowth", "rows": rows}


def _db_total(st: WitnessStore, tmp: str) -> int:
    st.db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    return sum(os.path.getsize(os.path.join(tmp, f)) for f in os.listdir(tmp))


def cmd_fillstore(a) -> dict:
    """Append ``--records`` realistic records to an initialised Python store, for cold-start timing."""
    keys, cid, reg = _constellation(4, "fill")
    tmp = tempfile.mkdtemp(prefix="sigil-fill-")
    st = WitnessStore(os.path.join(tmp, "t.db"))
    w = Witness(keys[0], reg, lambda: int(time.time()), store=st)
    w.join(cid, 0)
    r = _spend_request(cid, KeyPair.from_seed(b"fill-owner"), "tpl", 0, int(time.time()) + 86400)
    w.spend(r)
    key, value = st.db.execute("SELECT key, value FROM log WHERE kind = 'record'").fetchone()
    st.close()
    shutil.rmtree(tmp, ignore_errors=True)
    store = WitnessStore(a.store)
    t0 = time.perf_counter()
    batch = []
    for i in range(a.records):
        sg = secrets.token_hex(32)
        batch.append(("record", sg, json.loads(re.sub(key, sg, value))))
        if len(batch) == 2000:
            store.append(batch)
            batch = []
    if batch:
        store.append(batch)
    store.db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    store.close()
    return {"bench": "fillstore", "records": a.records, "seconds": time.perf_counter() - t0,
            "store_bytes": os.path.getsize(a.store), "record_bytes": len(value)}


# ------------------------------------------------------------------ the auditor

def cmd_auditor(a) -> dict:
    """What an auditor does for one bond claim: ``Auditor.sign`` on a claim of a real (in-process) double spend."""
    from sigil.auditor import Auditor
    from sigil.witness import Witness as W
    from tests.bond_world import BondWorld

    w = BondWorld()
    try:
        w.publish()
        bob, carol, proof = w.double_spend()
        hunter = w.holder("hunter")
        req, *_ = w.claim_request(hunter, proof)
        calls = {"status": 0}
        orig = W.status

        def counted(self, sigil):
            calls["status"] += 1
            return orig(self, sigil)

        W.status = counted
        times, counts = [], []
        try:
            for i in range(a.reps):
                aud = Auditor(w.auditor_keys[0], w.net, w.policy(), os.path.join(w.dir, f"aud{i}.db"))
                calls["status"] = 0
                cpu0, t0 = time.process_time(), time.perf_counter()
                aud.sign(req)
                times.append({"wall_ms": (time.perf_counter() - t0) * 1e3, "cpu_ms": (time.process_time() - cpu0) * 1e3})
                counts.append(calls["status"])
                aud.close()
        finally:
            W.status = orig
        # the claimer's side: build the proof, the claim request and verify the bond
        claim_bytes = len(json.dumps(req))
        return {"bench": "python_auditor", "reps": a.reps, "claim_request_bytes": claim_bytes,
                "bond_dossier_transitions": len(req["bond"]["dossier"]["transitions"]),
                "sign_wall_ms": stats([t["wall_ms"] for t in times]), "sign_cpu_ms": stats([t["cpu_ms"] for t in times]),
                "witness_status_calls_per_claim": stats(counts),
                "note": "in-process network: the STATUS calls are counted, not waited for"}
    finally:
        w.close()


# ------------------------------------------------------------------ main

def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("stampkey")
    p.add_argument("--out", required=True)
    p.add_argument("--pool-size", type=int, default=4000)
    p.add_argument("--bits", type=int, default=2048)
    p = sub.add_parser("corpus")
    p.add_argument("--dir", required=True)
    p.add_argument("--cid", required=True)
    p.add_argument("--n", type=int, default=2000)
    p.add_argument("--pool", required=True)
    p = sub.add_parser("stampmicro")
    p.add_argument("--iters", type=int, default=200)
    p = sub.add_parser("desk")
    p.add_argument("--witness-url", required=True)
    p.add_argument("--stamp-token", required=True)
    p.add_argument("--home-witnesses", type=int, default=4)
    p.add_argument("--reps", type=int, default=20)
    p.add_argument("--order-reps", type=int, default=5)
    p.add_argument("--counts", type=lambda s: [int(x) for x in s.split(",")], default=[1, 8, 64])
    p.add_argument("--depths", type=lambda s: [int(x) for x in s.split(",")], default=[1, 10, 100])
    p.add_argument("--open-quotes", type=lambda s: [int(x) for x in s.split(",")], default=[1, 100, 500, 1000, 2000])
    p = sub.add_parser("storegrowth")
    p.add_argument("--sizes", type=lambda s: [int(x) for x in s.split(",")], default=[500, 2500])
    p = sub.add_parser("fillstore")
    p.add_argument("--store", required=True)
    p.add_argument("--records", type=int, required=True)
    p = sub.add_parser("auditor")
    p.add_argument("--reps", type=int, default=20)
    a = ap.parse_args()
    out = {"stampkey": cmd_stampkey, "corpus": cmd_corpus, "stampmicro": cmd_stampmicro, "desk": cmd_desk,
           "storegrowth": cmd_storegrowth, "fillstore": cmd_fillstore, "auditor": cmd_auditor}[a.cmd](a)
    print(json.dumps(out))


if __name__ == "__main__":
    main()
