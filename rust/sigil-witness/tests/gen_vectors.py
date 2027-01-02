"""Generate golden test vectors for the Rust witness from the Python reference.

    PYTHONPATH=. python3 rust/sigil-witness/tests/gen_vectors.py > rust/sigil-witness/tests/vectors.json

Everything is deterministic (fixed seeds, a fixed clock, Ed25519's deterministic
signatures, and a seeded RNG), so re-running produces the same file as long as the
reference behaves the same. The Rust tests (tests/vectors.rs) check that the Rust
implementation produces byte-identical encodings, hashes, signatures and votes, and the
same accept/reject verdicts.

Where the Rust witness is deliberately stricter than the reference, a vector carries
``"rust": <expected>`` next to the reference's ``"python": <verdict>``.
"""

import json
import math
import random
import struct
import sys
from dataclasses import asdict

from sigil import locks, model, paging
from sigil.charter import (MAX_CHARTER_BYTES, Registry, charter_body, charter_hash, checkpoint_hash, constellation_id, sign_charter,
                           successor_clause)
from sigil.gossip import GossipStore
from sigil.crypto import KeyPair
from sigil.encoding import canonical, digest, hash_preimage
from sigil.locks import evaluate, well_formed
from sigil.proofs import proves_dead, verify_equivocation, verify_seal
from sigil.succession import MAX_MIRROR_TIDS, Standby
from sigil.witness import MAX_AUTH_BYTES, MAX_GEN, MAX_PROOF_BYTES, Conflict, Rejected, Witness

rng = random.Random(20261023)


def kp(i: int) -> KeyPair:
    return KeyPair.from_seed(f"sigil-vector-{i}".encode())


# ------------------------------------------------------------- canonical JSON

def canonical_cases() -> list:
    texts = [
        '{"b":[1,2.5,null,true,false],"a":"x"}', '"\\u00e9\\ud83d\\ude00 tab\\t nl\\n cr\\r bs\\b ff\\f \\u0001 \\u007f"',
        '"\\"quoted\\" back\\\\slash /slash \\/"', '"日本語 Ελληνικά ☃ 𝄞"', '-0', '0', '-1', '123456789012345678901234567890',
        '-170141183460469231731687303715884105728', '170141183460469231731687303715884105727',
        '1E5', '1e16', '1e15', '1e-5', '1e-4', '0.1', '0.30000000000000004', '1e22', '1e21', '100.0', '-0.0',
        '1234567890123456.7', '12345678901234567.0', '5e-324', '2.5e-320', '1.7976931348623157e308', '1.5e300',
        '123.456e7', '9007199254740993', '9007199254740993.0', '1e-7', '0.000123', '[]', '{}', '[[[]]]',
        '{"a":1,"a":2}', '{"z":{"y":{"x":[{"b":1,"a":2}]}}}', '{"\\u00e9":1,"e":2,"f":3,"\\ud83d\\ude00":4,"~":5}',
        ' \t\n\r{ "k" : [ 1 , 2 ] } ', '"\\u0000"', '"\\u2028\\u2029"', 'true', 'null',
    ]
    for _ in range(1500):
        bits = rng.getrandbits(64)
        x = struct.unpack("<d", struct.pack("<Q", bits))[0]
        if math.isfinite(x):
            texts.append(repr(x))
    for _ in range(250):
        texts.append(f"{rng.randint(-10**6, 10**6)}.{rng.randint(0, 10**9):09d}e{rng.randint(-30, 30)}")
        texts.append(repr(rng.uniform(-1e3, 1e3)))
        texts.append(str(rng.randint(-2**100, 2**100)))
    alphabet = [chr(c) for c in list(range(0, 0x80)) + [0xe9, 0x2028, 0xfeff, 0xffff, 0x10000, 0x1f600, 0x10ffff]]
    for _ in range(300):
        s = "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 12)))
        texts.append(json.dumps({s: [s, rng.randint(-5, 5)]}, ensure_ascii=bool(rng.getrandbits(1))))
    out = []
    for t in texts:
        v = json.loads(t)
        out.append({"json": t, "canonical": canonical(v).decode(), "digest": digest("test", v)})
    return out


# ---------------------------------------------------------- keys & signatures

def key_cases() -> list:
    out = []
    for i in range(8):
        k = kp(i)
        obj = {"i": i, "msg": "vote me", "u": "é\U0001f600"}
        out.append({"py_seed": f"sigil-vector-{i}".encode().hex(), "pk": k.pk,
                    "obj": obj, "sig": k.sign("vote", obj), "unlock_sig": locks.sign_unlock(k, "s" * 64, "t" * 64, 1700000000 + i)})
    return out


# ------------------------------------------------- Ed25519 edge-case verification

_P = 2 ** 255 - 19
_L = 2 ** 252 + 27742317777372353535851937790883648493
_D = -121665 * pow(121666, -1, _P) % _P
_I = pow(2, (_P - 1) // 4, _P)


def _add(a, b):
    (x1, y1), (x2, y2) = a, b
    t = _D * x1 * x2 * y1 * y2 % _P
    return ((x1 * y2 + x2 * y1) * pow(1 + t, -1, _P) % _P, (y1 * y2 + x1 * x2) * pow(1 - t, -1, _P) % _P)


def _mul(k, a):
    r = (0, 1)
    while k:
        if k & 1:
            r = _add(r, a)
        a = _add(a, a)
        k >>= 1
    return r


def _xrecover(y, sign):
    """The point with this y (possibly >= p) and x parity ``sign``, or None."""
    y %= _P
    x2 = (y * y - 1) * pow(_D * y * y + 1, -1, _P) % _P
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P:
        x = x * _I % _P
    if (x * x - x2) % _P:
        return None
    if x == 0 and sign:
        return None
    return (x, y) if x & 1 == sign else (_P - x, y)


def _enc(pt):
    x, y = pt
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


_B = _xrecover(4 * pow(5, -1, _P) % _P, 0)


def _torsion():
    """The eight torsion points as multiples of one point of order 8 (index 0 is the identity)."""
    for y in range(2, 5000):
        pt = _xrecover(y, 0)
        if pt is None:
            continue
        q = _mul(_L, pt)               # lands in the torsion subgroup
        if _mul(4, q) != (0, 1):       # of order 8
            return [_mul(k, q) for k in range(8)]
    raise AssertionError("no point of order 8")


def ed25519_edge_cases() -> list:
    """Raw Ed25519 verdicts of the reference (OpenSSL) on edge-case inputs: non-canonical S,
    small-order and mixed-order points, non-canonical encodings and wrong lengths."""
    import hashlib
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    from cryptography.exceptions import InvalidSignature

    def H(*a):
        return int.from_bytes(hashlib.sha512(b"".join(a)).digest(), "little")

    def py(pk, msg, sig):
        try:
            Ed25519PublicKey.from_public_bytes(pk).verify(sig, msg)
            return True
        except (InvalidSignature, ValueError):
            return False

    out = []

    def add(name, pk, msg, sig):
        out.append({"name": name, "pk": pk.hex(), "msg": msg.hex(), "sig": sig.hex(), "python": py(pk, msg, sig)})

    seed = hashlib.sha512(b"sigil-edge-seed").digest()
    a = int.from_bytes(seed[:32], "little") & ((1 << 254) - 8) | (1 << 254)
    prefix = seed[32:]
    A = _mul(a, _B)
    pkb = _enc(A)

    def sig_for(msg, key_bytes, a_scalar, noise=b"", torsion=None):
        r = H(prefix, msg, noise) % _L
        R = _mul(r, _B)
        if torsion is not None:
            R = _add(R, torsion)
        Rb = _enc(R)
        k = H(Rb, key_bytes, msg)
        return Rb + ((r + (k % _L) * a_scalar) % _L).to_bytes(32, "little"), Rb, r, k

    msg = b"edge vector message"
    good, Rb, r, k = sig_for(msg, pkb, a)
    S = (r + (k % _L) * a) % _L
    add("valid", pkb, msg, good)
    add("wrong message", pkb, b"another message", good)
    add("empty message", pkb, b"", sig_for(b"", pkb, a)[0])
    # Non-canonical S.
    add("S + L (non-canonical s)", pkb, msg, Rb + (S + _L).to_bytes(32, "little"))
    add("S = L", pkb, msg, Rb + _L.to_bytes(32, "little"))
    add("S = 2^256 - 1", pkb, msg, Rb + b"\xff" * 32)
    add("S with bit 253 set", pkb, msg, Rb + (S | (1 << 253)).to_bytes(32, "little"))
    add("S = 0", pkb, msg, Rb + bytes(32))
    # Wrong lengths (the hex carries other sizes): rejected before any curve arithmetic.
    add("signature 63 bytes", pkb, msg, good[:-1])
    add("signature 65 bytes", pkb, msg, good + b"\x00")
    add("empty signature", pkb, msg, b"")
    add("public key 31 bytes", pkb[:-1], msg, good)
    add("public key 33 bytes", pkb + b"\x00", msg, good)
    add("empty public key", b"", msg, good)
    # Points that do not decode.
    bad_pt = next(y for y in range(2, 100) if _xrecover(y, 0) is None).to_bytes(32, "little")
    add("public key not on the curve", bad_pt, msg, good)
    add("R not on the curve", pkb, msg, bad_pt + S.to_bytes(32, "little"))
    add("public key y = p (non-canonical identity)", _P.to_bytes(32, "little"), msg, good)
    add("public key all ones", b"\xff" * 32, msg, good)

    tors = _torsion()
    assert len(tors) == 8, tors
    # Small-order public keys (canonical encodings, and y + p for the ones with y < 19).
    keys = []
    for i, (x, y) in enumerate(tors):
        keys.append((f"torsion #{i}", _enc((x, y))))
        if y < 19:
            keys.append((f"torsion #{i} non-canonical y+p", (y + _P | ((x & 1) << 255)).to_bytes(32, "little")))
    for label, e in keys:
        add(f"small-order key ({label}), R=identity S=0", e, msg, _enc((0, 1)) + bytes(32))
        add(f"small-order key ({label}), R=B S=1", e, msg, _enc(_B) + (1).to_bytes(32, "little"))
        add(f"small-order key ({label}), R=key S=0", e, msg, e + bytes(32))
    # Small-order R with a real key: S = k*a makes the cofactored equation hold up to R.
    for i, t in enumerate(tors):
        Rt = _enc(t)
        kk = H(Rt, pkb, msg) % _L
        add(f"small-order R (torsion #{i}), S = k*a", pkb, msg, Rt + (kk * a % _L).to_bytes(32, "little"))
    # Mixed-order public key A + T: the cofactorless equation holds only when k = 0 mod 8.
    for ti in (1, 4, 7):
        Amb = _enc(_add(A, tors[ti]))
        for want in (True, False):
            for n in range(1, 400):
                m = b"mixed-key-%d" % n
                s_, Rb_, r_, k_ = sig_for(m, Amb, a)
                if (k_ % _L % 8 == 0) == want:
                    break
            add(f"mixed-order key (A + torsion #{ti}), k {'=' if want else '!='} 0 mod 8", Amb, m, s_)
    # Mixed-order R + T: [S]B = R + [k]A fails by T (cofactored checks accept it).
    for ti in (1, 2, 4):
        add(f"mixed-order R (R + torsion #{ti})", pkb, msg, sig_for(msg, pkb, a, b"mixedR", tors[ti])[0])
    add("torsion key and torsion R, S=0", _enc(tors[4]), msg, _enc(tors[5]) + bytes(32))
    add("non-canonical R (identity as y = p + 1), S=0", pkb, msg, (_P + 1).to_bytes(32, "little") + bytes(32))
    return out


def model_cases() -> list:
    out = []
    for i in range(5):
        k = kp(i)
        lock = locks.sig(k.pk) if i % 2 == 0 else locks.multi(1, [k.pk, kp(i + 10).pk])
        p = {"home": "c" * 64, "lock": lock, "salt": f"{i:032x}"}
        b = model.body([model.ref("a" * 64, i)], [model.parcel("c" * 64, "asset", 5 + i, lock, "ff" * 16)], memo="mé")
        h = model.header([[model.sigil_of(p), i]], b)
        out.append({"parcel": p, "sigil": model.sigil_of(p), "body": b, "body_hash": model.body_hash(b),
                    "header": h, "tid": model.transition_id(h)})
    return out


# ------------------------------------------------------------------ locks

def lock_cases() -> list:
    a, b, c = kp(1), kp(2), kp(3)
    S, T = "s" * 64, "t" * 64
    pre = "0123456789abcdef"
    h = __import__("sigil.encoding", fromlist=["hash_preimage"]).hash_preimage(pre)

    def u(*signers, expires=1700000100, pre_map=None, eq=None, msg_expires=None):
        x = locks.empty_unlock(expires)
        for k in signers:
            x["sigs"][k.pk] = locks.sign_unlock(k, S, T, expires if msg_expires is None else msg_expires)
        x["preimages"] = pre_map or {}
        x["equivocations"] = eq or []
        return x

    # an equivocation proof against witness c
    va = {"constellation": "C", "version": 0, "witness": c.pk, "sigil": "q", "gen": 0, "tid": "t1", "time": 1}
    vb = dict(va, tid="t2")
    va["sig"] = c.sign("vote", model.vote_payload(va))
    vb["sig"] = c.sign("vote", model.vote_payload(vb))
    eq = {"a": va, "b": vb}
    bad_eq = {"a": va, "b": dict(vb, sig=va["sig"])}

    deep = locks.sig(a.pk)
    for _ in range(9):
        deep = locks.all_of(deep)
    wide = locks.any_of(*[locks.sig(a.pk)] * 64)
    cases = [
        (locks.sig(a.pk), u(a)), (locks.sig(a.pk), u(b)), (locks.sig(a.pk), u(a, msg_expires=1)),
        (locks.multi(2, [a.pk, b.pk, c.pk]), u(a, c)), (locks.multi(2, [a.pk, b.pk, c.pk]), u(b)),
        (locks.multi(0, [a.pk]), u(a)), ({"op": "multi", "k": True, "pks": [a.pk]}, u(a)),
        (locks.multi(1, [a.pk, a.pk]), u(a)), (locks.after(1700000050), u()), (locks.before(1700000050), u()),
        (locks.all_of(locks.sig(a.pk), locks.after(1700000050)), u(a)),
        (locks.any_of(locks.sig(b.pk), locks.before(1700000050)), u()),
        (locks.hashlock(h), u(pre_map={h: pre})), (locks.hashlock(h), u(pre_map={h: "00"})),
        (locks.hashlock(h), u(pre_map={h: "zz"})), (locks.hashlock(h.upper()), u(pre_map={h.upper(): pre})),
        (locks.equivocation(c.pk), u(eq=[eq])), (locks.equivocation(c.pk), u(eq=[bad_eq])),
        (locks.equivocation(a.pk), u(eq=[eq])), (locks.never(), u(a)), ({"op": "never", "x": 1}, u()),
        ({"op": "sig", "pk": a.pk, "extra": 1}, u(a)), ({"op": "after", "t": True}, u()), ({"op": "all", "of": []}, u()),
        (deep, u(a)), (wide, u(a)), (locks.any_of(*[locks.sig(a.pk)] * 63), u(a)), ("not a lock", u()),
        (locks.sig(a.pk), "not an unlock"), (locks.sig(a.pk), {"sigs": [], "expires": 1700000100}),
        (locks.sig(a.pk), dict(u(a), expires=None)), (locks.sig(a.pk), {k: v for k, v in u(a).items() if k != "expires"}),
        (locks.all_of(locks.multi(1, [a.pk]), locks.any_of(locks.sig(b.pk), locks.sig(a.pk))), u(a)),
        # MAX_EQUIVOCATIONS: an unlock with more proofs than any lock could need satisfies nothing.
        (locks.equivocation(c.pk), u(eq=[eq] * locks.MAX_EQUIVOCATIONS)),
        (locks.equivocation(c.pk), u(eq=[eq] * (locks.MAX_EQUIVOCATIONS + 1))),
        (locks.any_of(locks.sig(a.pk), locks.equivocation(c.pk)), u(a, eq=[bad_eq] * (locks.MAX_EQUIVOCATIONS + 1))),
        # MAX_KEYS: a lock names at most 64 keys in all (sig and multi), bounding signature checks.
        (locks.multi(1, [a.pk] + [kp(100 + i).pk for i in range(locks.MAX_KEYS - 1)]), u(a)),
        (locks.multi(1, [a.pk] + [kp(100 + i).pk for i in range(locks.MAX_KEYS)]), u(a)),
        (locks.any_of(locks.sig(a.pk), locks.multi(1, [kp(100 + i).pk for i in range(locks.MAX_KEYS)])), u(a)),
    ]
    out = []
    for lock, unlock in cases:
        verdicts = {str(now): evaluate(lock, unlock, S, T, now) for now in (None, 1700000000, 1700000050, 1700000100)}
        out.append({"lock": lock, "unlock": unlock, "sigil": S, "tid": T, "well_formed": well_formed(lock),
                    "eval": verdicts})
    return out


# ----------------------------------------------------- charters, seals, proofs

def constellation(name: str, base: int, n: int):
    keys = [kp(base + i) for i in range(n)]
    body = charter_body(name, 0, [k.pk for k in keys], None)
    return keys, constellation_id(body), [{"body": body, "sigs": {}}]


def vote(k, cid, sigil, gen, tid, t=1700000000, version=0):
    v = {"constellation": cid, "version": version, "witness": k.pk, "sigil": sigil, "gen": gen, "tid": tid, "time": t}
    v["sig"] = k.sign("vote", model.vote_payload(v))
    return v


def proof_cases():
    keys, X, chainX = constellation("orion", 100, 4)
    ekeys, E, chainE = constellation("evil", 200, 4)
    reg = Registry()
    reg.add_chain(X, chainX)
    reg.add_chain(E, chainE)
    owner = kp(300)
    p = {"home": X, "lock": locks.sig(owner.pk), "salt": "ab" * 16}
    s = model.sigil_of(p)
    body = model.body([model.ref("0" * 64, 0)], [model.parcel(X, "a", 1, p["lock"], "cd" * 16)])
    hdr = model.header([[s, 0]], body)
    tid = model.transition_id(hdr)
    other = "e" * 64
    votes_other = [vote(k, X, s, 0, other) for k in keys]
    seal_other = model.seal_from_votes(votes_other[:3])
    votes_tid = [vote(k, X, s, 0, tid) for k in keys]
    real_seal = model.seal_from_votes(votes_tid)

    seals = [
        ("valid quorum", seal_other), ("all four", model.seal_from_votes(votes_other)),
        ("below quorum", model.seal_from_votes(votes_other[:2])),
        ("duplicate voter", model.seal_from_votes([votes_other[0], votes_other[0], votes_other[1]])),
        ("bad signature", dict(seal_other, votes=[dict(seal_other["votes"][0], sig=seal_other["votes"][1]["sig"])]
                               + seal_other["votes"][1:])),
        ("unknown version", dict(seal_other, version=1)), ("unknown constellation", dict(seal_other, constellation="x")),
        ("wrong tid", dict(seal_other, tid=tid)), ("non-dict entry", dict(seal_other, votes=seal_other["votes"] + [5])),
        ("empty", dict(seal_other, votes=[])),
        ("bad sig then good duplicate", dict(seal_other, votes=[dict(seal_other["votes"][0], sig="00" * 64)]
                                             + seal_other["votes"])),
        # The reference lets entry keys override the seal's fields (see proofs.rs): Rust refuses.
        ("entry overrides tid", dict(real_seal, tid=other, votes=[dict(e, tid=tid) for e in real_seal["votes"]]), False),
        ("entry overrides constellation", {"constellation": X, "version": 0, "sigil": s, "gen": 0, "tid": other, "votes": [
            {"witness": v["witness"], "time": v["time"], "sig": v["sig"], "constellation": E}
            for v in (vote(k, E, s, 0, other) for k in ekeys)]}, False),
    ]
    seal_out = []
    for case in seals:
        name, seal = case[0], case[1]
        py = verify_seal(seal, reg)
        entry = {"name": name, "seal": seal, "python": py}
        if len(case) > 2:
            entry["rust"] = case[2]
        seal_out.append(entry)
    conv = {"name": "convicted voter", "seal": seal_other, "convicted": [keys[0].pk],
            "python": verify_seal(seal_other, reg, {keys[0].pk})}
    seal_out.append(conv)

    eqs = [
        ("valid", {"a": votes_other[0], "b": votes_tid[0]}),
        ("same tid", {"a": votes_other[0], "b": votes_other[0]}),
        ("different witness", {"a": votes_other[0], "b": votes_tid[1]}),
        ("different gen", {"a": votes_other[0], "b": vote(keys[0], X, s, 1, tid)}),
        ("bad sig", {"a": votes_other[0], "b": dict(votes_tid[0], sig=votes_other[0]["sig"])}),
        ("missing b", {"a": votes_other[0]}),
    ]
    eq_out = [{"name": n, "proof": pr, "python": verify_equivocation(pr)} for n, pr in eqs]

    parcel = {"home": X, "lock": p["lock"], "salt": p["salt"]}
    deaths = [
        ("seal kind", {"kind": "seal", "sigil": s, "gen": 0, "parcel": parcel, "seal": seal_other}),
        ("votes kind", {"kind": "votes", "sigil": s, "gen": 0, "parcel": parcel, "votes": votes_other[1:]}),
        ("votes below quorum", {"kind": "votes", "sigil": s, "gen": 0, "parcel": parcel, "votes": votes_other[2:]}),
        ("own seal", {"kind": "seal", "sigil": s, "gen": 0, "parcel": parcel, "seal": real_seal}),
        ("wrong gen", {"kind": "seal", "sigil": s, "gen": 1, "parcel": parcel, "seal": dict(seal_other, gen=1)}),
        ("wrong parcel", {"kind": "seal", "sigil": s, "gen": 0, "parcel": dict(parcel, salt="00"), "seal": seal_other}),
        ("foreign home", {"kind": "seal", "sigil": s, "gen": 0, "parcel": parcel,
                          "seal": model.seal_from_votes([vote(k, E, s, 0, other) for k in ekeys])}),
        ("votes include target tid", {"kind": "votes", "sigil": s, "gen": 0, "parcel": parcel,
                                      "votes": votes_other[1:] + [votes_tid[0]]}),
        ("unknown kind", {"kind": "maybe", "sigil": s, "gen": 0, "parcel": parcel, "seal": seal_other}),
        ("override attack", {"kind": "seal", "sigil": s, "gen": 0, "parcel": parcel,
                             "seal": dict(real_seal, tid=other, votes=[dict(e, tid=tid) for e in real_seal["votes"]])},
         False),
    ]
    death_out = []
    for case in deaths:
        entry = {"name": case[0], "proof": case[1], "python": proves_dead(hdr, tid, case[1], reg)}
        if len(case) > 2:
            entry["rust"] = case[2]
        death_out.append(entry)
    return {"registry": {X: chainX, E: chainE}, "header": hdr, "tid": tid,
            "seals": seal_out, "equivocations": eq_out, "deaths": death_out}


# ------------------------------------------------------ a scripted witness run

def witness_script():
    """Drive a reference witness through spends and releases; record every answer."""
    keys, X, chainX = constellation("lyra", 400, 4)
    _, Y, chainY = constellation("vega", 500, 4)
    reg = Registry()
    reg.add_chain(X, chainX)
    reg.add_chain(Y, chainY)
    clock = [1700000000]
    w = Witness(keys[0], reg, lambda: clock[0])
    w.join(X, 0)
    owner, owner2, ow3 = kp(600), kp(601), kp(602)
    steps = []

    def run(op, now, *args):
        clock[0] = now
        try:
            res = getattr(w, op)(*args)
            out = {"ok": res}
        except Conflict as e:
            out = {"error": "conflict", "vote": e.vote}
        except Rejected as e:
            out = {"error": "rejected", "message": str(e)}
        except (ValueError, KeyError, TypeError, AttributeError):
            out = {"error": "bad_request"}
        steps.append({"op": op, "now": now, "args": list(args), "expect": out})
        return out

    def spend_req(parcel, inputs, signers, expires=1700000600, memo="", extra=None, sigil=None, hx=None):
        b = model.body([model.ref("1" * 64, i) for i in range(len(inputs))], [model.parcel(X, "a", 1, locks.sig(owner.pk), "ee" * 16)], memo=memo)
        h = model.header(inputs, b)
        h.update(hx or {})
        t = model.transition_id(h)
        s = sigil or model.sigil_of(parcel)
        u = locks.empty_unlock(expires)
        for k in signers:
            u["sigs"][k.pk] = locks.sign_unlock(k, s, t, expires)
        u.update(extra or {})
        req = {"sigil": s, "header": h, "home": parcel["home"], "lock": parcel["lock"], "salt": parcel["salt"], "unlock": u}
        return req, h, t

    p1 = {"home": X, "lock": locks.sig(owner.pk), "salt": "01" * 16}
    s1 = model.sigil_of(p1)
    r1, h1, t1 = spend_req(p1, [[s1, 0]], [owner])
    r1b, h1b, t1b = spend_req(p1, [[s1, 0]], [owner], memo="other")
    run("spend", 1700000001, r1)                       # vote
    run("spend", 1700000005, r1)                       # same vote again (time unchanged)
    run("spend", 1700000006, r1b)                      # conflict, carries the first vote
    run("status", 1700000007, s1)
    run("status", 1700000007, s1, 0)                   # SPEC 5.3: with evidence, the stored authorisation of r1
    run("status", 1700000007, s1, 1)                   # nothing reported at gen 1
    # A two-input transition whose other input (in Y) is sealed elsewhere: dead, so releasable.
    p2 = {"home": X, "lock": locks.sig(owner.pk), "salt": "02" * 16}
    s2 = model.sigil_of(p2)
    q = {"home": Y, "lock": locks.sig(owner2.pk), "salt": "03" * 16}
    sq = model.sigil_of(q)
    r2, h2, t2 = spend_req(p2, [[s2, 0], [sq, 0]], [owner])
    run("spend", 1700000010, r2)
    ykeys = [kp(500 + i) for i in range(4)]
    dead_seal = model.seal_from_votes([vote(k, Y, sq, 0, "9" * 64) for k in ykeys[:3]])
    death = {"kind": "seal", "sigil": sq, "gen": 0, "parcel": q, "seal": dead_seal}
    forged = {"kind": "seal", "sigil": s2, "gen": 0, "parcel": p2, "seal": model.seal_from_votes([vote(k, Y, s2, 0, "9" * 64) for k in ykeys[:3]])}
    run("release", 1700000011, s2, forged)             # evidence not from the target's home: rejected
    run("release", 1700000012, s2, death)              # -> gen 1
    run("release", 1700000013, s2, death)              # nothing bound any more
    r3, _, _ = spend_req(p2, [[s2, 0]], [owner], memo="again")
    run("spend", 1700000014, r3)                       # stale generation
    r4, _, _ = spend_req(p2, [[s2, 1]], [owner], memo="gen1")
    run("spend", 1700000015, r4)                       # vote at gen 1
    run("status", 1700000016, s2)
    run("status", 1700000016, s2, 0)                   # the released binding's vote keeps its evidence
    run("status", 1700000016, s2, 1)                   # the current binding at gen 1
    # gen skipping, expiry, time locks, hash locks, multisig, equivocation locks
    p5 = {"home": X, "lock": locks.sig(owner.pk), "salt": "05" * 16}
    s5 = model.sigil_of(p5)
    run("spend", 1700000020, spend_req(p5, [[s5, 3]], [owner])[0])
    p6 = {"home": X, "lock": locks.sig(owner.pk), "salt": "06" * 16}
    s6 = model.sigil_of(p6)
    run("spend", 1700000700, spend_req(p6, [[s6, 0]], [owner], expires=1700000600)[0])   # expired
    run("spend", 1700000600, spend_req(p6, [[s6, 0]], [owner], expires=1700000600)[0])   # exactly at expiry: ok
    p7 = {"home": X, "lock": locks.all_of(locks.sig(owner.pk), locks.after(1700000100)), "salt": "07" * 16}
    s7 = model.sigil_of(p7)
    r7 = spend_req(p7, [[s7, 0]], [owner])[0]
    run("spend", 1700000050, r7)                       # not yet
    run("spend", 1700000100, r7)                       # now
    from sigil.encoding import hash_preimage
    pre = "c0ffee"
    p8 = {"home": X, "lock": locks.any_of(locks.hashlock(hash_preimage(pre)), locks.multi(2, [owner.pk, owner2.pk, ow3.pk])), "salt": "08" * 16}
    s8 = model.sigil_of(p8)
    run("spend", 1700000030, spend_req(p8, [[s8, 0]], [owner])[0])                         # 1 of 2: no
    run("spend", 1700000031, spend_req(p8, [[s8, 0]], [owner, ow3])[0])                    # 2 of 3
    p9 = {"home": X, "lock": locks.hashlock(hash_preimage(pre)), "salt": "09" * 16}
    s9 = model.sigil_of(p9)
    run("spend", 1700000032, spend_req(p9, [[s9, 0]], [], extra={"preimages": {hash_preimage(pre): pre}})[0])
    bond_w = kp(700)
    pa = {"home": X, "lock": locks.equivocation(bond_w.pk), "salt": "0a" * 16}
    sa = model.sigil_of(pa)
    eq = {"a": vote(bond_w, Y, "z", 0, "t1"), "b": vote(bond_w, Y, "z", 0, "t2")}
    run("spend", 1700000033, spend_req(pa, [[sa, 0]], [], extra={"equivocations": [{"a": eq["a"], "b": eq["a"]}]})[0])
    run("spend", 1700000034, spend_req(pa, [[sa, 0]], [], extra={"equivocations": [eq]})[0])
    # malformed requests
    pb = {"home": X, "lock": locks.sig(owner.pk), "salt": "0b" * 16}
    sb = model.sigil_of(pb)
    good, hb, tb = spend_req(pb, [[sb, 0]], [owner])
    run("spend", 1700000040, dict(good, home=Y))                                           # wrong home
    run("spend", 1700000040, dict(good, salt="00"))                                        # sigil mismatch
    run("spend", 1700000040, dict(good, unlock=None))                                      # AttributeError: 400
    run("spend", 1700000040, dict(good, unlock=dict(good["unlock"], expires=True)))        # bool expires
    run("spend", 1700000040, dict(good, unlock=dict(good["unlock"], expires=1700000601)))  # signed other expiry
    run("spend", 1700000040, dict(good, header=dict(hb, inputs=[[sb, 0], [sb, 0]])))       # duplicate sigil
    run("spend", 1700000040, dict(good, header=dict(hb, inputs=[[sb, -1]])))               # negative gen
    run("spend", 1700000040, dict(good, header=dict(hb, inputs=[[sb, 0], ["x", 0]], extra=[1.5, "é"])))  # extra header keys: hashed as given
    run("spend", 1700000040, "not a request")
    pc = {"home": X, "lock": locks.sig(owner.pk), "salt": "0c" * 16}
    sc = model.sigil_of(pc)
    run("spend", 1700000043, spend_req(pc, [[sc, 0]], [owner], hx={"x": [1.5, 1e16, -0.0, 5e-324, "\u00e9\U0001f600", {"b": 1, "a": None}]})[0])
    run("spend", 1700000041, good)
    run("status", 1700000042, "unknown")
    run("status", 1700000042, "unknown", 0)
    for bad_gen in (-1, 1 << 62, "0", True, 1.5, [0], {"g": 0}, None):   # null counts as no gen; the rest are bad requests
        run("status", 1700000042, s1, bad_gen)
    run("status", 1700000042, [s1], 0)                 # unhashable sigil
    run("status", 1700000042, p7["salt"], 0)           # a sigil with no record
    # SPEC 5.1 step 4a, late bind: past the expiry an unbound member binds only on the evidence of a valid
    # seal of exactly this transition from its own charter version.
    pl = {"home": X, "lock": locks.sig(owner.pk), "salt": "0d" * 16}
    sl = model.sigil_of(pl)
    rl, hl, tl = spend_req(pl, [[sl, 0]], [owner])
    _, _, tl2 = spend_req(pl, [[sl, 0]], [owner], memo="late-other")
    late = 1700000900
    run("spend", late, rl)                                                                  # expired, no evidence
    good_votes = [vote(k, X, sl, 0, tl) for k in keys[1:4]]
    run("spend", late, dict(rl, seal=model.seal_from_votes(good_votes[:2])))                # two of three
    run("spend", late, dict(rl, seal=model.seal_from_votes([good_votes[0]] * 3)))           # one member three times
    run("spend", late, dict(rl, seal=model.seal_from_votes([vote(k, X, sl, 0, tl2) for k in keys[1:4]])))   # another tid
    run("spend", late, dict(rl, seal=model.seal_from_votes([vote(k, X, sl, 1, tl) for k in keys[1:4]])))    # another generation
    run("spend", late, dict(rl, seal=model.seal_from_votes([vote(k, Y, sl, 0, tl) for k in [kp(500 + i) for i in range(3)]])))  # another home
    run("spend", late, dict(rl, seal=dict(model.seal_from_votes(good_votes), version=1)))   # another version
    for junk in (7, "x", [], None, {}, dict(model.seal_from_votes(good_votes), votes=3)):
        run("spend", late, dict(rl, seal=junk))
    run("spend", late, dict(rl, seal=dict(model.seal_from_votes(good_votes), votes=model.seal_from_votes(good_votes)["votes"] + [{"witness": "00" * 32, "time": 0, "sig": "00" * 64}] * 600)))   # oversized
    run("status", late, sl)                                                                 # nothing was stored
    run("spend", late, dict(rl, seal=model.seal_from_votes(good_votes)))                    # the late bind: a vote
    run("spend", late, dict(rl, seal=model.seal_from_votes(good_votes)))                    # again: the same vote
    run("spend", late + 1, rl)                                                              # without the seal: the same vote
    run("status", late, sl)
    run("status", late, sl, 0)
    r_other, _, _ = spend_req(pl, [[sl, 0]], [owner], memo="late-other", expires=1700000800)
    run("spend", late, dict(r_other, seal=model.seal_from_votes(good_votes)))               # bound elsewhere: conflict
    return {"registry": {X: chainX, Y: chainY}, "cid": X, "key_py_seed": "sigil-vector-400".encode().hex(), "steps": steps}


# --------------------------------------------- multi-witness scripts (rotation, stamps, gossip)

class Script:
    """Scripted calls on several named reference witnesses; every answer is recorded.

    ``witnesses`` describes how the Rust side builds each one: its key seed, which registry it
    starts from, whether it waits for ADOPT, and whether it sells stamps.
    """

    def __init__(self, clock: list):
        self.clock = clock
        self.ws: dict = {}
        self.gossip: dict = {}
        self.spec: dict = {}
        self.steps: list = []
        self.cut: dict = {}

    def add(self, who: str, w: Witness, seed: int, registry: str, adopt: bool = False, stamps: bool = False):
        self.ws[who] = w
        self.spec[who] = {"py_seed": f"sigil-vector-{seed}".encode().hex(), "registry": registry,
                          "adopt": adopt, "stamps": stamps}
        return w

    def add_standby(self, who: str, m: Standby, seed: int, registry: str, wait: bool = False):
        """A standby member (SPEC §5.5). Without ``wait`` it stood by for version 0 when it
        was built, at ``now``: the Rust side builds it at that time, so their windows agree."""
        self.ws[who] = m
        self.spec[who] = {"py_seed": f"sigil-vector-{seed}".encode().hex(), "registry": registry,
                          "standby": True, "wait": wait, "now": self.clock[0]}
        return m

    def run(self, who: str, op: str, now: int, *args):
        self.clock[0] = now
        w = self.ws[who]
        try:
            if op == "freeze":
                sig, snap = w.freeze(*args)
                res = {"sig": sig, "snapshot": snap}
            elif op == "adopt":
                w.adopt(*args)
                res = {"constellation": w.cid, "version": w.version}  # what /v0/adopt answers
            elif op in ("freeze_paged", "succeed_paged"):
                # What /v0/freeze and /v0/succeed answer a caller that takes pages of ``page`` bytes.
                page, args_ = args[-1], args[:-1]
                sig, snap = w.freeze(*args_) if op == "freeze_paged" else w.succeed(*args_)
                got = paging.capture(charter_hash(args_[0]), snap, page)
                if got is None:
                    res = {"sig": sig, "snapshot": snap}
                else:
                    self.cut[who] = got
                    res = {"sig": sig, "capture": got[0], "pages": len(got[1])}
            elif op == "snapshot_page":
                name, pages = self.cut[who]
                assert args[0]["capture"] == name
                res = dict(args[0], page=json.loads(pages[args[0]["index"]]))
            elif op in ("adopt_pages", "enter_pages"):
                cid, version, pages = args[:3]
                staged = paging.Pages([canonical(p) for p in pages])
                (w.adopt if op == "adopt_pages" else w.enter)(cid, version, staged, *args[3:])
                res = {"constellation": w.cid, "version": w.version}  # what /v0/handover_commit answers
            elif op == "record":
                r = w.records.get(args[0])
                res = asdict(r) if r is not None else None
            elif op == "sell_stamp":
                res = format(w.sell_stamp(int(args[0], 16)), "x")
            elif op == "gossip":
                g = self.gossip.setdefault(who, GossipStore(w.registry))
                res = g.merge(args[0])
            elif op == "proofs":
                g = self.gossip.setdefault(who, GossipStore(w.registry))
                res = {"proofs": list(g.proofs.values()), "forks": list(g.forks.values())}
            elif op == "charters":
                res = {cid: w.registry.chain(cid) for cid in w.registry.ids()}
            elif op == "enter":
                w.enter(*args)
                res = {"constellation": w.cid, "version": w.version}  # what /v0/standby answers
            elif op == "mirror":
                res = w.mirror_bind(*args)
            elif op == "succeed":
                sig, snap = w.succeed(*args)
                res = {"sig": sig, "snapshot": snap}
            else:
                res = getattr(w, op)(*args)
            out = {"ok": res}
        except Conflict as e:
            out = {"error": "conflict", "vote": e.vote}
        except Rejected as e:
            out = {"error": "rejected", "message": str(e)}
        except (ValueError, KeyError, TypeError, AttributeError):
            out = {"error": "bad_request"}
        # A deep copy: later calls must not change what this step recorded.
        self.steps.append(json.loads(json.dumps({"who": who, "op": op, "now": now, "args": list(args), "expect": out})))
        return out

    def done(self, **extra) -> dict:
        return dict(extra, witnesses=self.spec, steps=self.steps)


def rotation_script():
    """FREEZE on an old member, ADOPT on a new and a re-used key, then RELEASE of CONTESTED records.

    Old charter X v0 = o0..o3; v1 = n1, n2, n3 and the re-used key of o3. The owner equivocates
    on two sigils, and one sigil replays the two rotation regressions of
    tests/test_conformance.py (RotationRegressionTests). Only o0, n1 and r3 (o3's key in v1)
    are replayed by the Rust test; o1..o3 provide seals and snapshots.
    """
    old = [kp(800 + i) for i in range(4)]
    new = [kp(810), kp(811), kp(812), old[3]]
    body0 = charter_body("rot", 0, [k.pk for k in old], None)
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    o = [Witness(k, reg0, lambda: clock[0]) for k in old]
    for w in o:
        w.join(X, 0)
    sc.add("o0", o[0], 800, "v0")
    owner = kp(850)
    exp = 1700000000 + 10 ** 6

    def mk(salt):
        p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def hdr(inputs, tag):
        return {"inputs": [list(i) for i in inputs], "body": tag * 32}

    def req(h, sigil, p):
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def tgt(p):
        return {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}

    t = [1700000100]

    def spend(i, h, sigil, p):
        """o[i] votes; o0's calls are recorded steps."""
        t[0] += 1
        if i == 0:
            return sc.run("o0", "spend", t[0], req(h, sigil, p)).get("ok")
        clock[0] = t[0]
        return o[i].spend(req(h, sigil, p))

    def release(i, sigil, proof):
        t[0] += 1
        if i == 0:
            return sc.run("o0", "release", t[0], sigil, proof)
        clock[0] = t[0]
        return o[i].release(sigil, proof)

    pA, sA = mk("aa")
    pB, sB = mk("bb")
    pC, sC = mk("cc")
    pxC, xC = mk("cx")
    pD, sD = mk("dd")
    pxD, xD = mk("dx")
    pF, sF = mk("ff")
    pG, sG = mk("99")
    TA = hdr([(sA, 0)], "a1")
    TB1, TB2 = hdr([(sB, 0)], "b1"), hdr([(sB, 0)], "b2")
    TC, TyC, TC1 = hdr([(sC, 0), (xC, 0)], "c1"), hdr([(xC, 0)], "c2"), hdr([(sC, 1)], "c3")
    Ty, Tb, Ta, Tg = hdr([(xD, 0)], "d1"), hdr([(sD, 0), (xD, 0)], "d2"), hdr([(sD, 0)], "d3"), hdr([(sD, 1)], "d4")
    TF, TG = hdr([(sF, 2)], "f1"), hdr([(sG, 0)], "e1")

    for i in range(4):
        spend(i, TA, sA, pA)                                   # A: a lone binding everywhere
    for i in range(3):
        spend(i, TB1, sB, pB)                                  # B: the owner equivocates at gen 0
    spend(3, TB2, sB, pB)
    spend(0, TB2, sB, pB)                                      # o0: conflict carrying its vote
    seal_yC = model.seal_from_votes([spend(i, TyC, xC, pxC) for i in range(4)])
    for i in range(4):                                         # C: bound, released, re-bound at gen 1
        spend(i, TC, sC, pC)
    dpC = {"kind": "seal", "sigil": xC, "gen": 0, "parcel": tgt(pxC), "seal": seal_yC}
    for i in range(4):
        release(i, sC, dpC)
    for i in range(2):
        spend(i, TC1, sC, pC)
    seal_y = model.seal_from_votes([spend(i, Ty, xD, pxD) for i in range(4)])   # D: the regression
    seal_b = model.seal_from_votes([spend(i, Tb, sD, pD) for i in range(3)])    # Tb sealed by a quorum
    spend(3, Ta, sD, pD)                                                        # Ta bound by one
    dp_b = {"kind": "seal", "sigil": xD, "gen": 0, "parcel": tgt(pxD), "seal": seal_y}
    for i in range(3):
        release(i, sD, dp_b)                                   # Tb is dead: x is consumed by Ty
    pH, sH = mk("hh")                                          # H: the regression's dual
    pxH, xH = mk("hx")
    TyH, TbH, TaH, TgH = hdr([(xH, 0)], "e2"), hdr([(sH, 0), (xH, 0)], "e3"), hdr([(sH, 0)], "e4"), hdr([(sH, 1)], "e5")
    seal_yH = model.seal_from_votes([spend(i, TyH, xH, pxH) for i in range(4)])
    seal_aH = model.seal_from_votes([spend(i, TaH, sH, pH) for i in range(3)])  # Ta sealed by a quorum
    spend(3, TbH, sH, pH)                                                       # Tb bound by one
    release(3, sH, {"kind": "seal", "sigil": xH, "gen": 0, "parcel": tgt(pxH), "seal": seal_yH})
    # L: a release that never reached the evidence. The handover shows the owner's authorisation
    # of TL0 at gen 0 and of TL1 at gen 1 but not the release between them (as a successor reading
    # a standby committee's log that never saw it), so the adopter finds both alive: contested.
    pL, sL = mk("ll")
    pxL, xL = mk("lx")
    TL0, TyL, TL1 = hdr([(sL, 0), (xL, 0)], "l1"), hdr([(xL, 0)], "l2"), hdr([(sL, 1)], "l3")
    seal_yL = model.seal_from_votes([spend(i, TyL, xL, pxL) for i in range(4)])   # x is consumed by Ty: TL0 is dead
    dpL = {"kind": "seal", "sigil": xL, "gen": 0, "parcel": tgt(pxL), "seal": seal_yL}
    # M: the same, but both authorisations are at ONE generation. When TM0 is proven dead, TM1 is the
    # only live binding, yet its sibling was bound at its generation and nothing shows TM1 sealed:
    # a quorum may have sealed the dead sibling's part of it, so the record stays contested.
    pM, sM = mk("mm")
    pxM, xM = mk("mx")
    TM0, TyM, TM1 = hdr([(sM, 0), (xM, 0)], "m1"), hdr([(xM, 0)], "m2"), hdr([(sM, 0)], "m3")
    seal_yM = model.seal_from_votes([spend(i, TyM, xM, pxM) for i in range(4)])
    dpM = {"kind": "seal", "sigil": xM, "gen": 0, "parcel": tgt(pxM), "seal": seal_yM}
    spend(0, TF, sF, pF)                                       # F: gen skipping (bound at gen 2)
    spend(3, TG, sG, pG)                                       # G: bound by o3 alone

    nxt = charter_body("rot", 1, [k.pk for k in new], charter_hash(body0))
    other = charter_body("rot", 1, [kp(813).pk], charter_hash(body0))
    sc.run("o0", "status", 1700000200, sD)
    sc.run("o0", "freeze", 1700000201, dict(nxt, prev="00" * 32))   # does not extend ours: not frozen
    sc.run("o0", "spend", 1700000202, req(hdr([(sF, 3)], "f2"), sF, pF))  # still active: bound at gen 2
    snap0 = sc.run("o0", "freeze", 1700000203, nxt)["ok"]["snapshot"]
    sc.run("o0", "freeze", 1700000204, nxt)                    # the same successor: signed again
    sc.run("o0", "freeze", 1700000205, other)                  # a different successor: refused
    sc.run("o0", "spend", 1700000206, req(TA, sA, pA))         # frozen: no more votes
    sc.run("o0", "release", 1700000207, sC, dpC)               # nor releases
    sc.run("o0", "status", 1700000208, sA)
    sigs, snaps = {old[0].pk: sign_charter(old[0], nxt)}, [snap0]
    for w in o[1:]:
        sig, snap = w.freeze(nxt)
        sigs[w.pk] = sig
        snaps.append(snap)
    reg1 = Registry()
    reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": sigs}])

    # n1: a new key adopting every snapshot, plus junk a lying predecessor could send.
    authA = {"home": X, "lock": pA["lock"], "salt": pA["salt"], "header": TA, "unlock": 5}
    stranger = vote(kp(813), X, sA, 0, "7" * 64)
    unmirrored = {sL: [{"kind": "bind", "gen": 0, "auth": dict(
                           {k: req(TL0, sL, pL)[k] for k in ("home", "lock", "salt", "unlock")}, header=TL0)},
                       {"kind": "bind", "gen": 1, "auth": dict(
                           {k: req(TL1, sL, pL)[k] for k in ("home", "lock", "salt", "unlock")}, header=TL1)}],
                  sM: [{"kind": "bind", "gen": 0, "auth": dict(
                           {k: req(TM0, sM, pM)[k] for k in ("home", "lock", "salt", "unlock")}, header=TM0)},
                       {"kind": "bind", "gen": 0, "auth": dict(
                           {k: req(TM1, sM, pM)[k] for k in ("home", "lock", "salt", "unlock")}, header=TM1)}]}
    junk = [5, "x", unmirrored, {"zz": "notalist", sA: [7, "e", {"kind": "bind", "auth": authA},
                                            {"kind": "bind", "auth": None},
                                            {"kind": "release", "tid": model.transition_id(TA), "header": TA, "proof": {}},
                                            {"kind": "vote", "vote": stranger},
                                            {"kind": "vote", "vote": vote(new[0], "other", sA, 0, "7" * 64)},
                                            {"kind": "vote"}, {"kind": "mystery"}]}]
    sc.add("n1", Witness(new[0], reg1, lambda: clock[0]), 810, "v1", adopt=True)
    sc.run("n1", "spend", 1700000300, req(TA, sA, pA))          # not adopted yet: inactive
    sc.run("n1", "adopt", 1700000301, X, 0, snaps)              # not a member of version 0
    sc.run("n1", "adopt", 1700000302, X, 1, snaps + junk)
    for s in (sA, sB, sC, xC, sD, xD, sF, sG, "unknown"):
        sc.run("n1", "record", 1700000303, s)
    sc.run("n1", "spend", 1700000310, req(TA, sA, pA))          # inherited binding: votes under v1
    sc.run("n1", "status", 1700000310, sA, 0)                   # the evidence travelled with the binding (ADOPT)
    sc.run("n1", "status", 1700000310, sC, 0)
    sc.run("n1", "spend", 1700000311, req(TB1, sB, pB))         # contested: conflict
    sc.run("n1", "spend", 1700000312, req(hdr([(sB, 1)], "b3"), sB, pB))  # contested: release first
    sc.run("n1", "spend", 1700000313, req(Ta, sD, pD))          # regression 1: Ta is never sealed at (sD,0)
    sc.run("n1", "spend", 1700000314, req(Tg, sD, pD))          # contested at gen 1
    sc.run("n1", "release", 1700000315, sD, {"kind": "seal", "sigil": sD, "gen": 0, "parcel": tgt(pD),
                                              "seal": dict(seal_b, votes=seal_b["votes"][:2])})  # below quorum
    sc.run("n1", "release", 1700000316, sD, {"kind": "seal", "sigil": sD, "gen": 0, "parcel": tgt(pD), "seal": seal_b})
    sc.run("n1", "record", 1700000317, sD)
    sc.run("n1", "spend", 1700000318, req(Tg, sD, pD))          # recovered at gen 1
    sc.run("n1", "spend", 1700000319, req(Ta, sD, pD))          # still never Ta
    sc.run("n1", "release", 1700000320, sB, {"kind": "seal", "sigil": sB, "gen": 0, "parcel": tgt(pB), "seal": seal_b})
    sc.run("n1", "spend", 1700000321, req(TF, sF, pF))
    sc.run("n1", "spend", 1700000322, req(TC1, sC, pC))
    sc.run("n1", "status", 1700000323, sB)
    sc.run("n1", "record", 1700000324, sH)                     # regression 2: contested, Ta the candidate
    sc.run("n1", "spend", 1700000325, req(TgH, sH, pH))        # s is consumed by Ta: never Tg
    sc.run("n1", "release", 1700000326, sH, {"kind": "seal", "sigil": sH, "gen": 0, "parcel": tgt(pH), "seal": seal_aH})
    sc.run("n1", "spend", 1700000327, req(TgH, sH, pH))
    sc.run("n1", "spend", 1700000328, req(TaH, sH, pH))
    sc.run("n1", "record", 1700000329, sL)                     # L: contested, TL0 and TL1 the candidates
    sc.run("n1", "status", 1700000329, sL, 0)                  # evidence per candidate, whatever its generation
    sc.run("n1", "status", 1700000329, sL, 1)
    sc.run("n1", "status", 1700000329, sL)                     # no gen: the plain reply, no evidence
    sc.run("n1", "spend", 1700000330, req(TL1, sL, pL))         # contested: no vote
    sc.run("n1", "release", 1700000331, sL, {"kind": "votes", "sigil": xL, "gen": 0, "parcel": tgt(pxL),
                                              "votes": seal_yL["votes"][:1]})   # below quorum: refused
    sc.run("n1", "release", 1700000332, sL, dpL)                # TL0 dead: the lone live binding is TL1, the top
    sc.run("n1", "record", 1700000333, sL)                     # bound to TL1 at gen 1, as ADOPT would have it
    sc.run("n1", "spend", 1700000334, req(TL0, sL, pL))         # never TL0
    sc.run("n1", "spend", 1700000335, req(TL1, sL, pL))         # votes TL1
    sc.run("n1", "release", 1700000336, sL, dpL)                # nothing left to release
    sc.run("n1", "record", 1700000337, sM)                     # M: contested, TM0 and TM1 the candidates
    sc.run("n1", "status", 1700000337, sM, 0)                  # two candidates at one generation
    sc.run("n1", "release", 1700000338, sM, dpM)                # TM0 dead; TM1 alone, but not the top of the evidence
    sc.run("n1", "record", 1700000339, sM)                     # still contested, TM1 the candidate
    sc.run("n1", "spend", 1700000340, req(TM1, sM, pM))         # no vote
    sc.run("n1", "spend", 1700000341, req(TM0, sM, pM))         # no vote

    # r3: o3's key re-used in v1. It adopts o0..o2's snapshots and brings its own votes
    # (Network.rotate's re-used-key path), so it abstains where o3 already voted.
    own = [{s: [{"kind": "vote", "vote": v} for v in r.votes] for s, r in o[3].records.items()}]
    sc.add("r3", Witness(old[3], reg1, lambda: clock[0]), 803, "v1", adopt=True)
    sc.run("r3", "adopt", 1700000400, X, 1, snaps[:3] + own)
    for s in (sA, sB, sC, sD, sG, sH):
        sc.run("r3", "record", 1700000401, s)
    sc.run("r3", "spend", 1700000402, req(TgH, sH, pH))        # bound to Ta at gen 0 (abstaining there)
    sc.run("r3", "spend", 1700000403, req(TaH, sH, pH))
    sc.run("r3", "spend", 1700000410, req(TB1, sB, pB))         # abstains: o3 voted TB2 at (sB,0)
    sc.run("r3", "spend", 1700000411, req(TA, sA, pA))          # the same tid it voted: fine
    sc.run("r3", "spend", 1700000412, req(Tg, sD, pD))          # regression 2's dual: past its own vote
    sc.run("r3", "spend", 1700000413, req(TG, sG, pG))          # stale: it voted TG at gen 0
    sc.run("r3", "release", 1700000414, sB, {"kind": "seal", "sigil": sB, "gen": 0, "parcel": tgt(pB),
                                              "seal": model.seal_from_votes([o[i].status(sB)["votes"][0] for i in range(3)])})
    sc.run("r3", "record", 1700000415, sB)
    return sc.done(registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}}, cid=X)


def paged_script():
    """A hand-over in pages (docs/WIRE.md): FREEZE and SUCCEED answered in pages by p0 and q0, adopted by
    n0 (ADOPT) and k0 (STANDBY). The pages are byte for byte the reference's, and the records the same."""
    old, ko = [kp(900 + i) for i in range(4)], [kp(910 + i) for i in range(4)]
    new, kn = [kp(920 + i) for i in range(4)], [kp(930 + i) for i in range(4)]
    body0 = charter_body("paged", 0, [k.pk for k in old], None, successor_clause([k.pk for k in ko], 100))
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    owner = kp(950)
    exp = 1700000000 + 10 ** 6
    clock = [1700000000]
    sc = Script(clock)
    p0 = sc.add("p0", Witness(old[0], reg0, lambda: clock[0]), 900, "v0")
    q0 = sc.add_standby("q0", Standby(ko[0], reg0, lambda: clock[0]), 910, "v0")
    olds = [p0] + [Witness(k, reg0, lambda: clock[0]) for k in old[1:]]
    heirs = [q0] + [Standby(k, reg0, lambda: clock[0]) for k in ko[1:]]
    for w in olds:
        w.join(X, 0)
    for m in heirs:
        m.enter(X, 0, [])       # the Rust side stands by for version 0 as it is built
    sigils = []
    for i in range(5):
        parcel = {"home": X, "lock": locks.sig(owner.pk), "salt": f"{i:02x}"}
        sigil = model.sigil_of(parcel)
        sigils.append(sigil)
        header = {"inputs": [[sigil, 0]], "body": f"{i:02x}" * 32}
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(header), exp)
        req = {"sigil": sigil, "header": header, "home": X, "lock": parcel["lock"], "salt": parcel["salt"], "unlock": u}
        clock[0] = 1700000100 + i
        got = sc.run("q0", "mirror", clock[0], dict(req, version=0))
        assert "ok" in got, got
        acks = [got["ok"]]
        acks += [m.mirror_bind(dict(req, version=0)) for m in heirs[1:]]
        sc.run("p0", "spend", clock[0], dict(req, mirror=acks))
        for w in olds[1:]:
            w.spend(dict(req, mirror=acks))
    nxt = charter_body("paged", 1, [k.pk for k in new], charter_hash(body0),
                       successor_clause([k.pk for k in kn], 100))
    t = 1700000200
    first = sc.run("p0", "freeze_paged", t, nxt, 900)["ok"]
    for i in range(first["pages"]):
        sc.run("p0", "snapshot_page", t, {"capture": first["capture"], "index": i})
    sc.run("p0", "freeze_paged", t + 1, nxt, 1 << 20)           # fits one page: whole
    sigs, snaps = {}, []
    for w in olds:
        sig, snap = w.freeze(nxt)
        sigs[w.pk] = sig
        snaps.append(snap)
    # Evidence of a quorum of the committee makes the joint charter; q0's snapshot comes in pages.
    second = sc.run("q0", "succeed_paged", t + 2, nxt, dict(sigs), 700)["ok"]
    for i in range(second["pages"]):
        sc.run("q0", "snapshot_page", t + 2, {"capture": second["capture"], "index": i})
    for m in heirs:
        sig, snap = m.succeed(nxt, dict(sigs))
        sigs[m.pk] = sig
        snaps.append(snap)
    reg1 = Registry()
    reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": sigs}])
    merged = paging.Merged()
    for snap in snaps:
        merged.add(snap)
    pages = [json.loads(p) for p in merged.pages(600)]           # every sigil spans pages
    sc.add("n0", Witness(new[0], reg1, lambda: clock[0]), 920, "v1", adopt=True)
    sc.add_standby("k0", Standby(kn[0], reg1, lambda: clock[0]), 930, "v1", wait=True)
    sc.run("n0", "adopt_pages", t + 3, X, 1, pages[1:] + pages[:1])     # out of sigil order
    sc.run("n0", "adopt_pages", t + 4, X, 1, pages)
    sc.run("n0", "adopt_pages", t + 5, X, 1, pages)              # a retry
    sc.run("k0", "enter_pages", t + 6, X, 1, pages)
    for s in sigils:
        sc.run("n0", "record", t + 7, s)
        sc.run("n0", "status", t + 7, s, 0)
    sc.run("k0", "snapshot", t + 8)
    return sc.done(registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}}, cid=X)


def rotation_top_scripts():
    """The two ADOPT bugs found by the unbounded rotation proof (formal/SigilRotProofs.tla,
    tests/test_conformance.py RotationOpenBugTests), one script per constellation.

    "top": a lone live binding (Tb at gen 0) below a dead binding that was SEALED (Tu at
    gen 1) must not be inherited at gen 0. "reuse": a re-used key whose own vote is at
    gen 1 must not inherit a lone binding at gen 0. Only the new members are replayed.
    """
    out = {}
    for name, base in (("top", 900), ("reuse", 920)):
        old = [kp(base + i) for i in range(4)]
        body0 = charter_body(name, 0, [k.pk for k in old], None)
        X = constellation_id(body0)
        chain0 = [{"body": body0, "sigs": {}}]
        reg0 = Registry()
        reg0.add_chain(X, chain0)
        clock = [1700000000]
        sc = Script(clock)
        o = [Witness(k, reg0, lambda: clock[0]) for k in old]
        for w in o:
            w.join(X, 0)
        owner = kp(base + 50)
        exp = 1700000000 + 10 ** 6

        def mk(salt):
            p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
            return p, model.sigil_of(p)

        def hdr(inputs, tag):
            return {"inputs": [list(i) for i in inputs], "body": tag * 32}

        def req(h, sigil, p):
            u = locks.empty_unlock(exp)
            u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
            return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u}

        ps, s_ = mk("aa")
        px, x = mk("bb")
        tgt = {"home": X, "lock": px["lock"], "salt": px["salt"]}
        tgs = {"home": X, "lock": ps["lock"], "salt": ps["salt"]}
        Ty, Tb = hdr([(x, 0)], "11"), hdr([(s_, 0), (x, 0)], "22")
        seal_y = model.seal_from_votes([w.spend(req(Ty, x, px)) for w in o])
        dp_y = {"kind": "seal", "sigil": x, "gen": 0, "parcel": tgt, "seal": seal_y}
        if name == "top":
            Tu, Tg, Th = hdr([(s_, 1), (x, 0)], "33"), hdr([(s_, 1)], "44"), hdr([(s_, 2)], "55")
            o[3].spend(req(Tb, s_, ps))
            seal_u = model.seal_from_votes([w.spend(req(Tu, s_, ps)) for w in o[:3]])
            for w in o[:3]:
                w.release(s_, dp_y)
            freezing, own, new_key, who = o, [], kp(base + 10), "n0"
        else:
            Tu, Tg = hdr([(s_, 1)], "33"), hdr([(s_, 1), (x, 1)], "44")
            o[1].spend(req(Tb, s_, ps))
            o[0].spend(req(Tu, s_, ps))                 # o0's key votes at gen 1, then misses FREEZE
            freezing = o[1:]
            own = [{k: [{"kind": "vote", "vote": v} for v in r.votes] for k, r in o[0].records.items()}]
            new_key, who = old[0], "r0"
        new = [new_key] + [kp(base + 11 + i) for i in range(3)]
        nxt = charter_body(name, 1, [k.pk for k in new], charter_hash(body0))
        sigs, snaps = {}, []
        for w in freezing:
            sig, snap = w.freeze(nxt)
            sigs[w.pk] = sig
            snaps.append(snap)
        reg1 = Registry()
        reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": sigs}])
        seed = base + 10 if name == "top" else base
        sc.add(who, Witness(new_key, reg1, lambda: clock[0]), seed, "v1", adopt=True)
        sc.run(who, "adopt", 1700000100, X, 1, snaps + own)
        sc.run(who, "record", 1700000101, s_)          # contested, not bound to Tb at gen 0
        sc.run(who, "release", 1700000102, s_, dp_y)    # Tb is dead
        sc.run(who, "record", 1700000103, s_)
        sc.run(who, "spend", 1700000104, req(Tg, s_, ps))  # never at gen 1, which is already used
        if name == "top":
            sc.run(who, "release", 1700000105, s_, {"kind": "seal", "sigil": s_, "gen": 1, "parcel": tgs, "seal": seal_u})
            sc.run(who, "spend", 1700000106, req(Th, s_, ps))
        out[name] = sc.done(registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}}, cid=X)
    return out


def rotation_late_release_script():
    """RELEASE of a contested record whose last candidate is the top of the evidence binds to
    it (SPEC §5.2, issue #85); a dead sibling at its generation, a dead binding above it or
    the key's own later vote leaves the record contested. (tests/test_contested_recovery.py)
    """
    old = [kp(960 + i) for i in range(4)]
    body0 = charter_body("late", 0, [k.pk for k in old], None)
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    new = [kp(970), old[0]] + [kp(971 + i) for i in range(2)]     # n0, and o0's key re-used
    nxt = charter_body("late", 1, [k.pk for k in new], charter_hash(body0))
    reg0, reg1 = Registry(), Registry()
    reg0.add_chain(X, chain0)
    reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": {k.pk: sign_charter(k, nxt) for k in old}}])
    clock = [1700000000]
    sc = Script(clock)
    o = [Witness(k, reg0, lambda: clock[0]) for k in old]
    for w in o:
        w.join(X, 0)
    owner = kp(980)
    exp = 1700000000 + 10 ** 6

    def mk(salt):
        p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def hdr(inputs, tag):
        return {"inputs": [list(i) for i in inputs], "body": tag * 32}

    def req(h, sigil, p):
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def bind(h, sigil, p):
        r = req(h, sigil, p)
        g = next(g for s, g in h["inputs"] if s == sigil)
        return {"kind": "bind", "gen": g, "auth": {k: r[k] for k in ("home", "lock", "salt", "unlock", "header")}}

    px, x = mk("cc")
    seal_y = model.seal_from_votes([w.spend(req(hdr([(x, 0)], "11"), x, px)) for w in o])
    dp_y = {"kind": "seal", "sigil": x, "gen": 0, "parcel": px, "seal": seal_y}
    # sigil -> (generation of the binding Y's seal kills, generation of the live one, o0's own vote)
    cases = {"top": (0, 1, None), "sibling": (1, 1, None), "above": (1, 0, None),
             "own_above": (0, 1, 2), "own_same": (0, 1, 1)}
    snap, coins = {}, {}
    for i, (name, (gd, gl, gv)) in enumerate(cases.items()):
        p, s = mk(f"d{i}")
        dead, live = hdr([(s, gd), (x, 0)], "22"), hdr([(s, gl)], "33")
        snap[s] = [bind(dead, s, p), bind(live, s, p)]
        if gv is not None:
            snap[s].append({"kind": "vote", "vote": o[0]._vote(s, gv, model.transition_id(hdr([(s, gv)], "44")))})
        coins[name] = (s, p, live)
    for who, k, seed in (("n0", new[0], 970), ("r0", old[0], 960)):
        sc.add(who, Witness(k, reg1, lambda: clock[0]), seed, "v1", adopt=True)
        sc.run(who, "adopt", 1700000100, X, 1, [snap])
        for s, p, live in coins.values():
            sc.run(who, "record", 1700000101, s)
            sc.run(who, "spend", 1700000102, req(live, s, p))
            sc.run(who, "release", 1700000103, s, dp_y)
            sc.run(who, "record", 1700000104, s)
            sc.run(who, "spend", 1700000105, req(live, s, p))
            sc.run(who, "record", 1700000106, s)
    return sc.done(registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}}, cid=X)


def stamp_key(bits: int = 1024):
    """A deterministic RSA key (seeded prime search), so the vectors never change."""
    r = random.Random(20261028)

    def probably_prime(n):
        if n < 2 or any(n % p == 0 for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)):
            return n in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
        d, s = n - 1, 0
        while d % 2 == 0:
            d, s = d // 2, s + 1
        for _ in range(40):
            x = pow(r.randrange(2, n - 1), d, n)
            if x in (1, n - 1):
                continue
            for _ in range(s - 1):
                x = pow(x, 2, n)
                if x == n - 1:
                    break
            else:
                return False
        return True

    def prime(b):
        while True:
            c = r.getrandbits(b) | (3 << (b - 2)) | 1
            if probably_prime(c):
                return c

    e = 65537
    while True:
        p, q = prime(bits // 2), prime(bits // 2)
        lam = math.lcm(p - 1, q - 1)
        if p != q and math.gcd(e, lam) == 1:
            return p * q, e, pow(e, -1, lam)


def stamp_cases():
    from sigil.stamps import StampMint, full_domain_hash, unblind, verify_stamp
    n, e, d = stamp_key()
    pub = {"n": n, "e": e}
    mint = StampMint.from_numbers(n, e, d)
    fdh = [{"serial": s, "fdh": format(full_domain_hash(n, s), "x")}
           for s in ("", "00", "0123456789abcdef0123456789abcdef", "é😀", "x" * 300)]
    blinds = []
    for i, serial in enumerate(["aa" * 16, "bb" * 16, "s"]):
        rr = (0x1234567 + 7919 * i) % n
        blinded = (full_domain_hash(n, serial) * pow(rr, e, n)) % n
        bsig = mint.sign_blinded(blinded)
        sig = unblind(pub, bsig, rr)
        blinds.append({"serial": serial, "r": format(rr, "x"), "blinded": format(blinded, "x"),
                       "blind_sig": format(bsig, "x"), "sig": format(sig, "x")})
    good = {"serial": blinds[0]["serial"], "sig": blinds[0]["sig"]}
    stamps = [
        ("valid", good), ("uppercase hex", dict(good, sig=good["sig"].upper())),
        ("other serial", dict(good, serial=blinds[1]["serial"])),
        ("sig = n", dict(good, sig=format(n, "x"))), ("sig = 0", dict(good, sig="0")),
        ("sig + n", dict(good, sig=format(int(good["sig"], 16) + n, "x"))),
        ("not hex", dict(good, sig="zz")), ("empty", dict(good, sig="")), ("missing sig", {"serial": good["serial"]}),
        ("sig not a string", dict(good, sig=5)),
        ("0x prefix", dict(good, sig="0x" + good["sig"])),
        ("plus sign", dict(good, sig="+" + good["sig"])),
        ("whitespace", dict(good, sig=" " + good["sig"])),
        ("underscore", dict(good, sig=good["sig"][:2] + "_" + good["sig"][2:])),
    ]
    verify_out = []
    for case in stamps:
        entry = {"name": case[0], "stamp": case[1], "python": verify_stamp(pub, case[1])}
        if len(case) > 2:
            entry["rust"] = case[2]
        verify_out.append(entry)

    # A stamp-selling witness: sell, redeem once, refuse spent, missing and forged stamps.
    _, X, chainX = constellation("stamped", 900, 4)
    reg = Registry()
    reg.add_chain(X, chainX)
    clock = [1700000000]
    sc = Script(clock)
    w = sc.add("s0", Witness(kp(900), reg, lambda: clock[0], stamp_mint=StampMint.from_numbers(n, e, d)), 900, "v0",
               stamps=True)
    w.join(X, 0)
    owner = kp(950)

    def req(salt, stamp=None, home=X):
        p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
        s = model.sigil_of(p)
        h = {"inputs": [[s, 0]], "body": "ab" * 32}
        tid = model.transition_id(h)
        u = locks.empty_unlock(1700000600)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, s, tid, 1700000600)
        r = {"sigil": s, "header": h, "home": home, "lock": p["lock"], "salt": salt, "unlock": u}
        if stamp is not None:
            r["stamp"] = stamp
        return r

    st = [{"serial": b["serial"], "sig": b["sig"]} for b in blinds]
    for b in blinds:
        sc.run("s0", "sell_stamp", 1700000001, b["blinded"])
    sc.run("s0", "sell_stamp", 1700000002, "0")                       # out of range
    sc.run("s0", "sell_stamp", 1700000002, format(n, "x"))            # out of range
    sc.run("s0", "sell_stamp", 1700000002, "zz")                      # not hex
    sc.run("s0", "spend", 1700000010, req("01"))                      # no stamp
    sc.run("s0", "spend", 1700000011, req("01", dict(st[0], sig="0")))  # forged stamp
    sc.run("s0", "spend", 1700000012, req("01", {"serial": 5, "sig": st[0]["sig"]}))
    sc.run("s0", "spend", 1700000013, req("01", "not a stamp"))
    sc.run("s0", "spend", 1700000014, req("01", st[0]))               # redeemed: votes
    sc.run("s0", "spend", 1700000015, req("01", st[0]))               # spent, even for the same request
    sc.run("s0", "spend", 1700000016, req("02", st[1], home="elsewhere"))  # refused, the stamp is used up
    sc.run("s0", "spend", 1700000017, req("02", st[1]))
    sc.run("s0", "spend", 1700000018, req("02", st[2]))
    sc.run("s0", "spend", 1700000019, "not a request")
    return {"key": {"n": format(n, "x"), "e": format(e, "x"), "d": format(d, "x")}, "fdh": fdh, "blind": blinds,
            "verify": verify_out, "script": sc.done(registries={"v0": {X: chainX}}, cid=X)}


def gossip_script():
    """Gossip admission on a witness: chains, forks, proofs, caps (sigil/gossip.py)."""
    from sigil import gossip as G
    from sigil.charter import charter_hash as ch
    keys = [kp(1000 + i) for i in range(4)]
    body0 = charter_body("gsp", 0, [k.pk for k in keys], None)
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg = Registry()
    reg.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    w = sc.add("g0", Witness(keys[0], reg, lambda: clock[0]), 1000, "v0")
    w.join(X, 0)
    newk = [kp(1010 + i) for i in range(4)]

    def charter(version, prev_body, members, signers, name="gsp"):
        b = charter_body(name, version, [k.pk for k in members], ch(prev_body))
        return {"body": b, "sigs": {k.pk: sign_charter(k, b) for k in signers}}

    v1 = charter(1, body0, newk, keys[:3])
    v1b = dict(v1, sigs={k.pk: sign_charter(k, v1["body"]) for k in keys[1:]})  # same body, other signers
    fork = charter(1, body0, [kp(1020)], keys[1:])
    weak = charter(1, body0, [kp(1021)], keys[:2])                              # 2 of 4: not a quorum
    v2 = charter(2, v1["body"], newk, newk[:3])

    def eqv(k, cid, version, sigil="11" * 32):
        return {"a": vote(k, cid, sigil, 0, "aa" * 32, version=version), "b": vote(k, cid, sigil, 0, "bb" * 32, version=version)}

    zk = [kp(1030 + i) for i in range(4)]
    zb = charter_body("z", 0, [k.pk for k in zk], None)
    Z = constellation_id(zb)
    za = {"constellation": Z, "prefix": [{"body": zb, "sigs": {}}],
          "a": charter(1, zb, [kp(1040)], zk[:3], "z"), "b": charter(1, zb, [kp(1041)], zk[1:], "z")}
    g = charter_body("lone", 0, ["aa" * 32], None)

    run = lambda now, op, *a: sc.run("g0", op, now, *a)  # noqa: E731
    run(1700000001, "proofs")
    run(1700000002, "gossip", {"proofs": [eqv(newk[0], X, 1)]})        # v1 not known yet: dropped
    run(1700000003, "gossip", {"charters": {X: chain0 + [weak]}})        # not a quorum
    run(1700000004, "gossip", {"charters": {X: chain0 + [v1]}, "proofs": [eqv(newk[0], X, 1)]})  # learned, then the proof
    run(1700000005, "gossip", {"charters": {X: chain0 + [v1]}})
    run(1700000006, "gossip", {"charters": {X: chain0 + [v1b, v2]}})     # other sigs on v1: extends, no fork
    run(1700000007, "gossip", {"charters": {X: chain0 + [fork]}})        # a fork: kept as evidence
    run(1700000008, "gossip", {"charters": {X: [{"body": charter_body("gsp", 0, ["bb" * 32], None), "sigs": {}}]}})
    run(1700000009, "gossip", {"charters": {constellation_id(g): [{"body": g, "sigs": {}}]}})
    run(1700000010, "gossip", {"proofs": [eqv(keys[1], X, 0), eqv(keys[1], X, 0), eqv(keys[2], X, 0),
                                           {"a": eqv(keys[3], X, 0)["a"], "b": eqv(keys[3], X, 0)["a"]},
                                           dict(eqv(keys[3], X, 0), b=dict(eqv(keys[3], X, 0)["b"], sig="00" * 64)),
                                           eqv(kp(1099), X, 0), eqv(keys[3], X, 7), {"a": "x"}, 5, None,
                                           dict(eqv(keys[3], X, 0), extra=1)]})
    run(1700000011, "gossip", {"forks": [za, za, dict(za, b=za["a"]), dict(za, constellation=X), {"constellation": 5}, 7]})
    run(1700000012, "gossip", {"proofs": [eqv(keys[1], X, 0)] * (G.MAX_PROOFS + 1)})
    run(1700000013, "gossip", {"forks": [{}] * (G.MAX_FORKS + 1)})
    run(1700000014, "gossip", {"charters": {str(i): [] for i in range(G.MAX_CHARTERS + 1)}})
    run(1700000015, "gossip", {"charters": {X: [{}] * (G.MAX_CHAIN + 1)}})
    run(1700000016, "gossip", {"proofs": "x"})
    run(1700000017, "gossip", {"charters": []})
    run(1700000018, "gossip", {"charters": None})
    run(1700000019, "gossip", {"charters": {X: [5, {}]}, "proofs": [], "forks": []})
    run(1700000020, "gossip", {})
    run(1700000021, "proofs")
    run(1700000022, "charters")
    return sc.done(registries={"v0": {X: chain0}}, cid=X)


def limits_script():
    """Resource bounds (docs/AI_THREAT_MODEL.md §2.6): the authorisation, death-proof and
    per-sigil generation cap of SPEND and RELEASE, ADOPT keeping each evidence entry once, and the
    charter caps in gossip. Every refusal is a clean rejection: the ``record`` steps show the
    state did not change. Old charter X v0 = l0..l3; l3 takes the size and binding steps, l0
    (with l1, l2, not replayed) freezes for v1 = m0, which adopts their snapshots twice over.
    """
    from sigil import witness as W
    from sigil.charter import MAX_CHARTER_BYTES, MAX_WITNESSES

    old = [kp(1100 + i) for i in range(4)]
    body0 = charter_body("lim", 0, [k.pk for k in old], None)
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    o = [Witness(k, reg0, lambda: clock[0]) for k in old]
    for w in o:
        w.join(X, 0)
    sc.add("l0", o[0], 1100, "v0")
    sc.add("l3", o[3], 1103, "v0")
    owner = kp(1150)
    exp = 1700000000 + 10 ** 6
    t = [1700000100]

    def mk(salt):
        p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def req(h, sigil, p):
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def auth_len(r):
        return len(canonical({k: r[k] for k in ("home", "lock", "salt", "unlock", "header")}))

    def step(op, *args, who="l3"):
        t[0] += 1
        return sc.run(who, op, t[0], *args)

    # SPEND: an authorisation of exactly MAX_AUTH_BYTES binds; one byte more is refused.
    p1, s1 = mk("e")
    n = W.MAX_AUTH_BYTES - auth_len(req({"inputs": [[s1, 0]], "body": "11" * 32}, s1, p1)) + 1
    p_fit, s_fit = mk("e" * n)
    p_big, s_big = mk("e" * (n + 1))
    r_fit = req({"inputs": [[s_fit, 0]], "body": "11" * 32}, s_fit, p_fit)
    assert auth_len(r_fit) == W.MAX_AUTH_BYTES
    step("spend", req({"inputs": [[s_big, 0]], "body": "11" * 32}, s_big, p_big))
    step("record", s_big)
    step("spend", r_fit)
    step("spend", dict(r_fit, unlock=dict(r_fit["unlock"], pad="0" * 64)))  # padding past the cap
    step("status", s_fit, 0)                                # an entry at the limit is sent as evidence

    # An authorisation whose signed parts are over the limit: refused by SPEND, and it arrives only by
    # a handover, which keeps it (it might be sealed) but never sends it in STATUS (SPEC 5.3).
    p5, s5 = mk("9a" * 16)
    r5 = req({"inputs": [[s5, 0]], "body": "77" * 32, "note": "n" * W.MAX_AUTH_BYTES}, s5, p5)
    step("spend", r5)
    signed_over = {s5: [{"kind": "bind", "gen": 0, "auth": {k_: v for k_, v in r5.items() if k_ != "sigil"}}]}

    # A kill switch k sealed once kills every header {[s, g], [k, 0]}.
    pk_, k = mk("ab" * 16)
    hk = {"inputs": [[k, 0]], "body": "22" * 32}
    votes = [step("spend", req(hk, k, pk_), who="l0")["ok"]]
    for w in o[1:3]:
        votes.append(w.spend(req(hk, k, pk_)))
    votes.append(step("spend", req(hk, k, pk_))["ok"])
    seal = model.seal_from_votes(votes)
    proof = {"kind": "seal", "sigil": k, "gen": 0, "seal": seal,
             "parcel": {"home": X, "lock": pk_["lock"], "salt": pk_["salt"]}}
    pad = len(canonical(dict(proof, junk="")))
    exact = dict(proof, junk="0" * (W.MAX_PROOF_BYTES - pad))
    over = dict(proof, junk="0" * (W.MAX_PROOF_BYTES - pad + 1))
    p, s = mk("cd" * 16)
    for g in range(W.MAX_GEN + 1):
        h = {"inputs": [[s, g], [k, 0]], "body": "%064x" % g}
        if step("spend", req(h, s, p)).get("error"):
            step("spend", req(h, s, p))                     # still refused (the record below is unchanged)
            break
        if g == 0:
            step("release", s, over)                        # one byte past the cap
            step("record", s)
            step("release", s, exact)                       # exactly the cap: released
        else:
            step("release", s, proof)
    step("record", s)
    step("status", s)

    # ADOPT: three signers hand over the same entries (twice over); each is kept once.
    p2, s2 = mk("ef" * 16)
    h2 = {"inputs": [[s2, 0]], "body": "33" * 32}
    step("spend", req(h2, s2, p2), who="l0")
    for w in o[1:]:
        w.spend(req(h2, s2, p2))
    newk = [kp(1120)]
    nxt = charter_body("lim", 1, [k_.pk for k_ in newk], charter_hash(body0))
    t[0] += 1
    snap0 = sc.run("l0", "freeze", t[0], nxt)["ok"]["snapshot"]
    sigs, snaps = {old[0].pk: sign_charter(old[0], nxt)}, [snap0]
    for w in o[1:3]:
        sig, snap = w.freeze(nxt)
        sigs[w.pk] = sig
        snaps.append(snap)
    reg1 = Registry()
    reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": sigs}])
    sc.add("m0", Witness(newk[0], reg1, lambda: clock[0]), 1120, "v1", adopt=True)
    # A Byzantine signer pads an honest owner's unbound sigil with junk bind entries: they
    # never count, and the generation cap reads the record, so the owner can still spend.
    p3, s3 = mk("fe" * 16)
    junk = [{s3: [{"kind": "bind", "gen": i, "auth": None} for i in range(2 * W.MAX_GEN)]}]
    # A padded handover is stored once per meaning and in bounded form; so is the minimal form of a lock that needs every kind of unlock part, each of them padded.
    pre, holders, accused = "ab" * 32, [kp(1160 + i) for i in range(3)], kp(1163)
    pre_hash = hash_preimage(pre)
    lock = locks.all_of(locks.multi(2, [k_.pk for k_ in holders]), locks.hashlock(pre_hash),
                        locks.equivocation(accused.pk))
    p4 = {"home": X, "lock": lock, "salt": "min"}
    s4 = model.sigil_of(p4)
    h4 = {"inputs": [[s4, 0]], "body": "55" * 32}
    u = locks.empty_unlock(exp)
    for k_ in holders:
        u["sigs"][k_.pk] = locks.sign_unlock(k_, s4, model.transition_id(h4), exp)
    u["sigs"][holders[2].pk] = "00" * 64
    u["preimages"] = {pre_hash: pre, "0" * 64: "00" * MAX_AUTH_BYTES}
    pa, pb = vote(accused, X, "66" * 32, 0, "7" * 64), vote(accused, X, "66" * 32, 0, "8" * 64)
    u["equivocations"] = [{"a": 5}, {"a": dict(pa, pad="p"), "b": pb, "pad": "p"}, {"a": pa, "b": pb}]
    a4 = {"home": X, "lock": lock, "salt": "min", "header": h4, "unlock": dict(u, pad="p"), "pad": "p"}
    padded = [padded_copies(snaps, s), padded_copies(snaps, s2), {s4: [{"kind": "bind", "auth": a4, "pad": 1}]}, signed_over]
    sc.run("m0", "adopt", 1700001000, X, 1, padded + snaps + snaps + junk)
    for x in (s2, k, s, s3, s4):
        sc.run("m0", "record", 1700001001, x)
    sc.run("m0", "status", 1700001001, s4, 0)
    sc.run("m0", "record", 1700001001, s5)
    st = sc.run("m0", "status", 1700001001, s5, 0)["ok"]
    assert st["tid"] == model.transition_id(r5["header"]) and st["auths"] == []
    sc.run("m0", "spend", 1700001002, req({"inputs": [[s3, 0]], "body": "44" * 32}, s3, p3))

    # Gossip: charters over MAX_WITNESSES or MAX_CHARTER_BYTES are dropped.
    def genesis_chain(witnesses, name="g", sigs=None):
        b = {"name": name, "version": 0, "witnesses": witnesses, "prev": None}
        return constellation_id(b), [{"body": b, "sigs": sigs or {}}]

    many = ["%064x" % i for i in range(MAX_WITNESSES + 1)]
    run = lambda op, *a: sc.run("l3", op, 1700002000 + len(sc.steps), *a)  # noqa: E731
    for chain in (genesis_chain(many), genesis_chain(many[:MAX_WITNESSES]),
                  genesis_chain(many[:4], name="n" * MAX_CHARTER_BYTES),
                  genesis_chain(many[:4], sigs={"%064x" % (10 ** 6 + i): "00" * 64 for i in range(400)})):
        run("gossip", {"charters": {chain[0]: chain[1]}})
    extra = MAX_CHARTER_BYTES - len(canonical(genesis_chain(many[:4], name="")[1][0]))  # the longest name that fits
    for name_len in (extra, extra + 1):
        c = genesis_chain(many[:4], name="n" * name_len)
        run("gossip", {"charters": {c[0]: c[1]}})
    return sc.done(registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}}, cid=X)


def padded_copies(snaps, sigil) -> dict:
    """A handover of ``sigil`` as a faulty predecessor can pad it (SPEC §5.4): copies of every entry
    under keys nobody reads, one authorisation past the SPEND cap, and votes with extra keys."""
    out = []
    for e in (e for snap in snaps for e in snap.get(sigil, [])):
        out.append(dict(e, pad=1))
        if e["kind"] == "bind":
            a = e["auth"]
            out.insert(0, dict(e, gen=9, auth=dict(a, unlock=dict(a["unlock"], pad="0" * MAX_AUTH_BYTES,
                                                                sigs=dict(a["unlock"]["sigs"], zz="00")))))
        elif e["kind"] == "vote":
            out.append(dict(e, vote=dict(e["vote"], pad="p")))
        elif e["kind"] == "release":
            out.append(dict(e, proof=dict(e["proof"], pad="p" * 9)))
    return {sigil: out}


def succession_script():
    """Constellation succession (SPEC §5.5) on a witness and standby members.

    X v0 = w0..w3 with committee k0..k3 (dead_man 100). Replayed by the Rust test: w0 (the
    mirror-ack gate, HEARTBEAT, an old member after the takeover), k0 (MIRROR and its bounds,
    observing heartbeats, release entries, cooperative SUCCEED, the fence), k1 (dead-man
    SUCCEED), c0 (a member of v1's committee: the STANDBY handover, kept as a set) and n0 (a
    member of v1: ADOPT from the committee's mirror logs, and the gate under v1's committee).
    """
    D = 100
    ws = [kp(1300 + i) for i in range(4)]
    ks = [kp(1310 + i) for i in range(4)]
    body0 = charter_body("succ", 0, [k.pk for k in ws], None, successor_clause([k.pk for k in ks], D))
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    w = [Witness(k, reg0, lambda: clock[0]) for k in ws]
    for x in w:
        x.join(X, 0)
    sc.add("w0", w[0], 1300, "v0")
    m = [Standby(k, reg0, lambda: clock[0]) for k in ks]
    for x in m:
        x.enter(X, 0, [])
    sc.add_standby("k0", m[0], 1310, "v0")
    sc.add_standby("k1", m[1], 1311, "v0")
    owner = kp(1350)
    exp = clock[0] + 10 ** 6
    t = [clock[0]]

    def mk(salt):
        p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def hdr(inputs, tag, **extra):
        return {"inputs": [list(i) for i in inputs], "body": tag * 32, **extra}

    def req(h, sigil, p):
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def tgt(p):
        return {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}

    def step(who, op, *args):
        t[0] += 1
        return sc.run(who, op, t[0], *args)

    def quiet(fn, *args):
        """A call on a helper the Rust side does not replay, at the script's time."""
        t[0] += 1
        clock[0] = t[0]
        return fn(*args)

    def acks(r, members, version=0):
        """Mirror acks; a member the Rust side replays answers in a recorded step."""
        out = []
        for x in members:
            who = next((n for n, y in sc.ws.items() if y is x), None)
            a = dict(r, version=version)
            out.append(step(who, "mirror", a)["ok"] if who else quiet(x.mirror_bind, a))
        return out

    # ---- the gate and MIRROR
    pA, sA = mk("a1")
    TA, TB = hdr([(sA, 0)], "a1"), hdr([(sA, 0)], "b1")
    rA, rB = req(TA, sA, pA), req(TB, sA, pA)
    step("w0", "spend", rA)                                         # no acks: refused, nothing stored
    step("w0", "record", sA)
    for bad in ("not a request", dict(rA), dict(rA, version=True), dict(rA, version=1),
                dict(rA, home="elsewhere", version=0), dict(rA, unlock=locks.empty_unlock(exp), version=0)):
        step("k0", "mirror", bad)
    ack0 = step("k0", "mirror", dict(rA, version=0))["ok"]
    step("k0", "mirror", dict(rA, version=0))                       # stored once, the same ack
    # An expired authorisation is never newly mirrored; a binding already stored is acked again
    # (issue #81: a late MIRROR must not revive a pledge released after expiry).
    pE, sE = mk("e1")

    def req_at(h, sigil, p, e):
        u = locks.empty_unlock(e)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), e)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u}

    rE = req_at(hdr([(sE, 0)], "e1"), sE, pE, t[0] + 3)
    rF = req_at(hdr([(sE, 0)], "e2"), sE, pE, t[0] + 3)
    step("k0", "mirror", dict(rE, version=0))                       # in time: stored
    t[0] += 5
    step("k0", "mirror", dict(rE, version=0))                       # expired, but held: acked again
    step("k0", "mirror", dict(rF, version=0))                       # expired and new: refused
    step("k0", "status", sE)
    a12 = acks(rA, m[1:3])
    forged = dict(ack0, member=ks[3].pk)                            # another member's key, k0's signature
    outsider = dict(ack0, member=kp(1399).pk)
    for bad in ([ack0], [ack0, ack0, ack0], [ack0, forged, outsider],
                [dict(a, tid=model.transition_id(TB)) for a in [ack0] + a12],
                [dict(a, version=1) for a in [ack0] + a12], "not a list",
                [dict(a, sig=ack0["sig"]) for a in a12] * 3 + [ack0] + a12):   # first acks forged
        step("w0", "spend", dict(rA, mirror=bad))
    step("w0", "spend", dict(rA, mirror=[5, {}, ack0] + a12))       # junk is skipped: a quorum of 3
    step("w0", "spend", rA)                                         # a vote it holds needs no acks
    step("w0", "spend", rB)                                         # conflict, carrying the vote
    pC, sC = mk("c1")
    step("k0", "mirror", dict(req(hdr([(sC, 0)], "c1", pad="x" * MAX_AUTH_BYTES), sC, pC), version=0))
    step("k0", "mirror", dict(req(hdr([(sC, MAX_GEN)], "c2"), sC, pC), version=0))
    step("k0", "mirror", dict(req(hdr([(sC, MAX_GEN - 1)], "c3"), sC, pC), version=0))
    for i in range(MAX_MIRROR_TIDS + 1):
        step("k0", "mirror", dict(req(hdr([(sC, 0)], "d%d" % i), sC, pC), version=0))
    step("k0", "mirror", dict(req(hdr([(sC, 0)], "d0"), sC, pC), version=0))   # stored: acked again
    # STATUS of a standby member (SPEC §5.3): the bindings, and with gen the authorisation behind each
    step("k0", "status", sA)
    step("k0", "status", sA, 0)                                     # the stored authorisation of TA
    step("k0", "status", sA, 1)                                     # nothing mirrored at gen 1
    step("k0", "status", sC, 0)                                     # the cap of transitions per generation
    step("k0", "status", "unknown", 0)
    for bad in (-1, 1 << 62, "0", True, 1.5):
        step("k0", "status", sA, bad)
    step("k0", "status", [sA], 0)                                   # unhashable sigil

    # ---- release entries (k0 holds the binding of T2 only after mirroring it)
    pS, sS = mk("e1")
    pY, sY = mk("e2")
    T2, T3, Ty = hdr([(sS, 0), (sY, 0)], "e3"), hdr([(sS, 0), (sY, 0)], "e4"), hdr([(sY, 0)], "e5")
    rY = req(Ty, sY, pY)
    seal_y = model.seal_from_votes([quiet(x.spend, dict(rY, mirror=acks(rY, m[1:]))) for x in w[1:]])
    dp = {"kind": "seal", "sigil": sY, "gen": 0, "parcel": tgt(pY), "seal": seal_y}

    def entry(h, **kw):
        return {"kind": "release", "gen": 0, "tid": model.transition_id(h), "header": h, "proof": dp} | kw

    step("k0", "note_release", sS, entry(T2))                        # not mirrored here
    step("k0", "mirror", dict(req(T2, sS, pS), version=0))
    for bad in (entry(T2, gen=False), entry(T2, kind="bind"), entry(T2, tid="00" * 32), entry(T3), "x",
                entry(T2, proof={"kind": "seal"}), {"kind": "release"}):
        step("k0", "note_release", sS, bad)
    step("k0", "note_release", 5, entry(T2))
    step("k0", "note_release", sS, entry(T2, proof=dict(dp, pad="x" * MAX_PROOF_BYTES)))
    step("k0", "note_release", sS, entry(T2))
    step("k0", "note_release", sS, entry(T2))                        # stored once

    # ---- heartbeats and the dead man
    hb = step("w0", "heartbeat", "c1")["ok"]
    for bad in ("", "x" * 129, 5, None):
        step("w0", "heartbeat", bad)
    step("w0", "heartbeat", "é" * 128)
    step("k0", "observe", hb, "c1")
    for bad, ch in ((hb, "c2"), (dict(hb, witness=ws[1].pk), "c1"), (dict(hb, version=True), "c1"),
                    (dict(hb, constellation="x"), "c1"), ("hb", "c1"), ({}, "c1"),
                    (dict(hb, sig="00" * 64), "c1")):
        step("k0", "observe", bad, ch)
    step("k0", "dead")                                              # just started standing by
    t[0] += D
    for x in w[1:3]:
        h = quiet(x.heartbeat, "c3")
        step("k0", "observe", h, "c3")
        step("k1", "observe", h, "c3")
    hb4 = step("w0", "heartbeat", "c4")["ok"]
    step("k0", "observe", hb4, "c4")
    step("k1", "observe", hb4, "c4")
    step("k0", "dead")                                              # three members answered: alive

    new = [kp(1320 + i) for i in range(4)]
    k1s = [kp(1330 + i) for i in range(4)]
    nxt = charter_body("succ", 1, [k.pk for k in new], charter_hash(body0), successor_clause([k.pk for k in k1s], D))
    other = charter_body("succ", 1, [kp(1340).pk], charter_hash(body0))
    step("k0", "succeed", nxt, {})                                  # alive, and not asked: refused
    step("k0", "succeed", nxt, {k.pk: sign_charter(k, nxt) for k in ws[:2]})   # 2 of 4: not a request
    for bad in (dict(nxt, extra=1), dict(nxt, witnesses=[]), dict(nxt, witnesses=[5]),
                dict(nxt, successor=None), "x", {k: v for k, v in nxt.items() if k != "prev"},
                dict(nxt, witnesses=[new[0].pk, new[0].pk])):
        step("k0", "succeed", bad, {})
    step("k0", "succeed", dict(nxt, prev="00" * 32), {k.pk: sign_charter(k, nxt) for k in ws})
    step("k0", "succeed", dict(nxt, version=2), {k.pk: sign_charter(k, dict(nxt, version=2)) for k in ws})
    step("k0", "succeed", dict(nxt, name="n" * MAX_CHARTER_BYTES), {})
    coop = {k.pk: sign_charter(k, nxt) for k in ws[:3]} | {"junk": 5, ks[0].pk: "00"}
    snap_k0 = step("k0", "succeed", nxt, coop)["ok"]["snapshot"]   # cooperative: signs and fences
    step("k0", "succeed", nxt, {})                                  # the same successor: answered again
    step("k0", "succeed", other, {k.pk: sign_charter(k, other) for k in ws})   # a different one: refused
    step("k0", "mirror", dict(req(hdr([(sC, 1)], "f1"), sC, pC), version=0))   # fenced
    step("k0", "status", sA)                                        # reports the fence
    step("k0", "note_release", sS, entry(T2))
    step("k0", "snapshot")
    step("k1", "succeed", nxt, {})                                  # k1 heard three members recently
    t[0] += D + 1                                                   # silence for longer than dead_man
    step("k1", "dead")
    snap_k1 = step("k1", "succeed", nxt, {})["ok"]["snapshot"]      # the dead man
    clock[0] = t[0]
    sig_k2, snap_k2 = m[2].succeed(nxt)
    sigs1 = {ks[0].pk: sign_charter(ks[0], nxt), ks[1].pk: sign_charter(ks[1], nxt), ks[2].pk: sig_k2}
    chain1 = chain0 + [{"body": nxt, "sigs": sigs1}]
    reg1 = Registry()
    reg1.add_chain(X, chain1)

    # ---- the handover: v1's committee stands by, v1's members adopt
    c = [Standby(k, reg1, lambda: clock[0]) for k in k1s]
    sc.add_standby("c0", c[0], 1330, "v1", wait=True)
    snaps = [snap_k0, snap_k1, snap_k2]
    step("c0", "mirror", dict(rA, version=1))                       # not standing by yet
    step("c0", "enter", X, 0, [])                                   # not in v0's committee
    step("c0", "enter", X, True, snaps)
    step("c0", "enter", X, 1, snaps + snaps + [5, {sA: "x"}])       # each distinct entry once
    step("c0", "enter", X, 1, [])                                   # a retry: unchanged
    step("c0", "snapshot")
    for x in c[1:]:
        quiet(x.enter, X, 1, snaps)
    sc.add("n0", Witness(new[0], reg1, lambda: clock[0]), 1320, "v1", adopt=True)
    step("n0", "adopt", X, 1, snaps)
    for x in (sA, sC, sS, sY):
        step("n0", "record", x)
    step("n0", "spend", dict(rB, mirror=acks(rB, c[1:], 1)))       # inherited TA: conflict
    step("n0", "spend", dict(rA, mirror=[ack0] + a12))               # v0's committee's acks: not ours any more
    c0_ack = step("c0", "mirror", dict(rA, version=1))["ok"]
    step("n0", "spend", dict(rA, mirror=[c0_ack] + acks(rA, c[1:2], 1)))     # 2 of 4: q = 3
    step("n0", "spend", dict(rA, mirror=[c0_ack] + acks(rA, c[1:3], 1)))     # votes TA under v1
    step("n0", "status", sA)
    pD, sD = mk("g1")
    rD = req(hdr([(sD, 0)], "g1"), sD, pD)
    step("w0", "spend", dict(rD, mirror=acks(rD, m[3:])))          # the old quorum is back: no ack quorum
    step("w0", "gossip", {"charters": {X: chain0 + [{"body": nxt, "sigs": {k.pk: sign_charter(k, nxt) for k in ws}}]}})
    step("w0", "gossip", {"charters": {X: chain1}})
    step("w0", "charters")

    # ---- MIRROR and expiry (SPEC 5.5): a new binding only while live, or on a seal of exactly it
    def dated(h, sigil, p, expires):
        u = locks.empty_unlock(expires)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), expires)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u,
                "version": 1}

    def seal_by(keys, h, sigil, gen=0, version=1, **kw):
        out = []
        for k in keys:
            v = {"constellation": X, "version": version, "witness": k.pk, "sigil": sigil, "gen": gen,
                 "tid": model.transition_id(h), "time": 5} | kw
            v["sig"] = k.sign("vote", model.vote_payload(v))
            out.append(v)
        return model.seal_from_votes(out)

    pE, sE = mk("h1")
    E1, E2 = hdr([(sE, 0)], "h1"), hdr([(sE, 0)], "h2")
    step("c0", "mirror", dated(E1, sE, pE, t[0] + 1))              # its last second
    old = dated(E2, sE, pE, t[0] - 100)
    step("c0", "mirror", old)
    good = seal_by(new[:3], E2, sE)
    for bad in (7, {}, seal_by(new[:2], E2, sE), seal_by(new[:1] * 3, E2, sE), seal_by(ws[:3], E2, sE),
                seal_by(new[:3], E1, sE), seal_by(new[:3], E2, sE, gen=1), seal_by(new[:3], E2, sE, version=0),
                dict(good, constellation="x"), dict(good, version=True), dict(good, pad="x" * (64 << 10))):
        step("c0", "mirror", dict(old, seal=bad))
    step("c0", "status", sE)
    step("c0", "mirror", dict(old, seal=good))
    step("c0", "mirror", old)                                       # stored: acked again, however late
    step("c0", "status", sE, 0)
    # A padded handover is stored once per meaning and in bounded form, by STANDBY and ADOPT alike.
    sc.add_standby("c3", Standby(k1s[3], reg1, lambda: clock[0]), 1333, "v1", wait=True)
    # An authorisation whose signed parts are over the limit: a handover keeps it, STATUS never sends it (SPEC 5.3).
    pO, sO = mk("o1")
    rO = req(hdr([(sO, 0)], "o1", note="n" * MAX_AUTH_BYTES), sO, pO)
    over = [{sO: [{"kind": "bind", "gen": 0, "auth": {k: v for k, v in rO.items() if k != "sigil"}}]}]
    step("c3", "enter", X, 1, [padded_copies(snaps, sA)] + over + snaps)
    step("c3", "snapshot")
    step("c3", "status", sA, 0)
    st = step("c3", "status", sO, 0)["ok"]
    assert len(st["bindings"]) == 1 and st["auths"] == []
    sc.add("n1", Witness(new[1], reg1, lambda: clock[0]), 1321, "v1", adopt=True)
    step("n1", "adopt", X, 1, [padded_copies(snaps, sA)] + over + snaps)
    step("n1", "record", sA)
    step("n1", "status", sA, 0)
    st = step("n1", "status", sO, 0)["ok"]
    assert st["tid"] is not None and st["auths"] == []
    return sc.done(registries={"v0": {X: chain0}, "v1": {X: chain1}}, cid=X)


def compaction_script():
    """Settlement and checkpoints (SPEC §5.7) on witnesses and a standby member.

    X v0 = x0..x3 (no committee). Replayed by the Rust test: x0 (SETTLE and its refusals,
    settled records refusing votes and releases, SETTLED, FREEZE with a checkpoint and its
    refusals), a0 (a member of v1: ADOPT with the checkpoint set, refusing wrong sets) and,
    for the standby side, k0 (a member of Y v1's committee: STANDBY with the checkpoint, the
    extension rule at SUCCEED, a dead-man successor carrying exactly the checkpoint).
    """
    old = [kp(1400 + i) for i in range(4)]
    body0 = charter_body("cmp", 0, [k.pk for k in old], None)
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    o = [Witness(k, reg0, lambda: clock[0]) for k in old]
    for w in o:
        w.join(X, 0)
    sc.add("x0", o[0], 1400, "v0")
    owner = kp(1450)
    exp = clock[0] + 10 ** 6
    t = [clock[0] + 100]

    def mk(salt, home=X):
        p = {"home": home, "lock": locks.sig(owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def hdr(inputs, tag):
        return {"inputs": [list(i) for i in inputs], "body": tag * 32}

    def req(h, sigil, p):
        u = locks.empty_unlock(exp)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "home": p["home"], "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def tgt(p):
        return {"home": p["home"], "lock": p["lock"], "salt": p["salt"]}

    def cert(h, parts):
        return {"header": h, "inputs": [{"parcel": tgt(p), "seal": s} for p, s in parts]}

    def spend(i, h, sigil, p):
        t[0] += 1
        if i == 0:
            return sc.run("x0", "spend", t[0], req(h, sigil, p)).get("ok")
        clock[0] = t[0]
        return o[i].spend(req(h, sigil, p))

    def call(i, op, *args):
        t[0] += 1
        if i == 0:
            return sc.run("x0", op, t[0], *args)
        clock[0] = t[0]
        return getattr(o[i], op)(*args)

    pA, sA = mk("a1")
    pB, sB = mk("b1")
    pX, xB = mk("b2")
    pY, sY = mk("y1")
    pL, sL = mk("l1")
    TA = hdr([(sA, 0)], "a1")
    TB, TyB = hdr([(sB, 0), (xB, 0)], "b1"), hdr([(xB, 0)], "b2")
    TY = hdr([(sY, 0)], "y1")
    TL = hdr([(sL, 0)], "l1")
    seal_A = model.seal_from_votes([spend(i, TA, sA, pA) for i in range(4)])
    seal_yB = model.seal_from_votes([spend(i, TyB, xB, pX) for i in range(4)])
    seal_bB = model.seal_from_votes([spend(i, TB, sB, pB) for i in range(1, 4)])   # x0 never votes TB
    seal_Y = model.seal_from_votes([spend(i, TY, sY, pY) for i in range(1, 4)])    # x0 never saw TY
    for i in range(4):
        spend(i, TL, sL, pL)                                    # L: bound, never settled
    tidA = model.transition_id(TA)
    good = cert(TA, [(pA, seal_A)])
    for c in ("junk", {"header": TA}, cert(TA, []), cert(TB, [(pB, seal_bB)]),     # malformed, partial
              cert(TB, [(pB, seal_bB), (pX, seal_yB)]),                                # x's seal is for TyB
              cert(TB, [(pX, seal_bB), (pB, seal_yB)]),                                # parcels swapped
              cert(TA, [(pA, dict(seal_A, votes=seal_A["votes"][:2]))]),               # below quorum
              cert(TA, [(pA, dict(seal_A, gen=True))]),                                # a bool generation
              cert(hdr([(sA, 0), (sA, 0)], "aa"), [(pA, seal_A), (pA, seal_A)])):      # duplicate sigil
        call(0, "settle", c)
    Z = constellation_id(charter_body("other", 0, [kp(1499).pk], None))
    pZ, sZ = mk("z1", Z)
    TZ = hdr([(sZ, 0)], "z1")
    call(0, "settle", cert(TZ, [(pZ, dict(seal_A, sigil=sZ, constellation=Z, tid=model.transition_id(TZ)))]))  # nothing lives here
    for i in range(4):
        call(i, "settle", good)
    call(0, "settle", good)                                     # again: nothing changes
    for i in range(4):
        call(i, "settle", cert(TY, [(pY, seal_Y)]))            # x0 settles a binding it never saw
    sc.run("x0", "record", t[0], sA)
    sc.run("x0", "record", t[0], sY)
    sc.run("x0", "status", t[0], sA, 0)                        # a settled record keeps its log: evidence
    sc.run("x0", "status", t[0], sY, 0)                        # settled without ever binding: evidence unavailable
    sc.run("x0", "spend", t[0] + 1, req(TA, sA, pA))           # the vote it holds
    sc.run("x0", "spend", t[0] + 2, req(hdr([(sA, 0)], "a2"), sA, pA))   # conflict
    sc.run("x0", "spend", t[0] + 3, req(hdr([(sA, 1)], "a3"), sA, pA))   # conflict (another tid)
    sc.run("x0", "spend", t[0] + 4, req(TY, sY, pY))           # consumed: no new vote even for TY
    sc.run("x0", "release", t[0] + 5, sA, {"kind": "seal", "sigil": sA, "gen": 0, "parcel": tgt(pA), "seal": seal_A})
    sc.run("x0", "settled_records", t[0] + 6)
    t[0] += 10

    ck = [[sA, 0, tidA]]                                        # x0 never saw TY: sY is not settled there
    other = [[sY, 0, model.transition_id(TY)]]
    keys1 = [kp(1410), kp(1411)]
    nxt = charter_body("cmp", 1, [k.pk for k in keys1], charter_hash(body0), None, checkpoint_hash(ck))
    plain = charter_body("cmp", 1, [k.pk for k in keys1], charter_hash(body0))
    live = sorted(ck + [[sL, 0, model.transition_id(TL)]])
    bad_live = charter_body("cmp", 1, [k.pk for k in keys1], charter_hash(body0), None, checkpoint_hash(live))
    sc.run("x0", "freeze", t[0], nxt)                          # no set given
    sc.run("x0", "freeze", t[0], nxt, other)                   # a set that does not match the hash
    sc.run("x0", "freeze", t[0], nxt, sorted(live, reverse=True))   # unsorted
    sc.run("x0", "freeze", t[0], plain, ck)                    # a set for a charter without one
    sc.run("x0", "freeze", t[0], bad_live, live)               # a live (unsettled) sigil
    sc.run("x0", "freeze", t[0], dict(nxt, checkpoint="AB" * 32), ck)   # not a lowercase hash
    snap0 = sc.run("x0", "freeze", t[0] + 1, nxt, ck)["ok"]["snapshot"]
    sc.run("x0", "freeze", t[0] + 2, nxt, ck)                  # the same successor again
    sigs, snaps = {old[0].pk: sign_charter(old[0], nxt)}, [snap0]
    for w in o[1:3]:
        sig, snap = w.freeze(nxt, ck)
        sigs[w.pk] = sig
        snaps.append(snap)
    reg1 = Registry()
    reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": sigs}])
    # A lying predecessor: evidence for a checkpointed sigil at a later generation.
    lie = {sA: [{"kind": "bind", "gen": 1, "auth": {k: v for k, v in req(hdr([(sA, 1)], "a3"), sA, pA).items() if k != "sigil"}}]}
    sc.add("a0", Witness(keys1[0], reg1, lambda: clock[0]), 1410, "v1", adopt=True)
    for bad in (None, [], other, [[sA, 0, "11" * 32]]):
        sc.run("a0", "adopt", t[0] + 3, X, 1, snaps, bad)
    sc.run("a0", "adopt", t[0] + 4, X, 1, snaps + [lie], ck)
    for s in (sA, sY, sL, sB, xB):
        sc.run("a0", "record", t[0] + 5, s)
    sc.run("a0", "spend", t[0] + 6, req(hdr([(sA, 1)], "a3"), sA, pA))   # the owner's re-spend: refused
    sc.run("a0", "spend", t[0] + 7, req(TL, sL, pL))           # inherited binding: votes
    seal_L = model.seal_from_votes([o[i].status(sL)["votes"][0] for i in range(1, 4)])
    sc.run("a0", "settle", t[0] + 7, cert(TL, [(pL, seal_L)]))   # a v0 seal: not X's current version
    sc.run("a0", "settle", t[0] + 7, cert(hdr([(sA, 0)], "a2"), [(pA, seal_A)]))  # never rebinds (a checkpointed sigil)
    sc.run("a0", "status", t[0] + 8, sA)
    sc.run("a0", "status", t[0] + 8, sA, 0)                    # checkpointed: no log, evidence unavailable
    sc.run("a0", "status", t[0] + 8, sL, 0)                    # the binding it inherited, with its evidence
    sc.run("a0", "settled_records", t[0] + 9)
    # The extension rule at the next FREEZE.
    nxt2 = charter_body("cmp", 2, [kp(1420).pk], charter_hash(nxt))
    sc.run("a0", "freeze", t[0] + 10, nxt2)                    # drops the checkpoint
    nxt2b = charter_body("cmp", 2, [kp(1420).pk], charter_hash(nxt), None, checkpoint_hash(other))
    sc.run("a0", "freeze", t[0] + 11, nxt2b, other)            # drops sA
    nxt2c = charter_body("cmp", 2, [kp(1420).pk], charter_hash(nxt), None, checkpoint_hash(ck))
    sc.run("a0", "freeze", t[0] + 12, nxt2c, ck)               # carried over: fine

    # The standby side: Y v1 carries a checkpoint and a committee.
    D = 100
    yw0, yk0 = [kp(1430 + i) for i in range(4)], [kp(1440 + i) for i in range(4)]
    yw1, yk1 = [kp(1460 + i) for i in range(4)], [kp(1470 + i) for i in range(4)]
    yb0 = charter_body("cmpy", 0, [k.pk for k in yw0], None, successor_clause([k.pk for k in yk0], D))
    Y = constellation_id(yb0)
    yck = sorted([["aa" * 32, 0, "bb" * 32], ["cc" * 32, 3, "dd" * 32]])
    yb1 = charter_body("cmpy", 1, [k.pk for k in yw1], charter_hash(yb0), successor_clause([k.pk for k in yk1], D),
                       checkpoint_hash(yck))
    ychain = [{"body": yb0, "sigs": {}}, {"body": yb1, "sigs": {k.pk: sign_charter(k, yb1) for k in yk0}}]
    regy = Registry()
    regy.add_chain(Y, ychain)
    clock[0] = t[0] + 20
    m = sc.add_standby("k0", Standby(yk1[0], regy, lambda: clock[0]), 1470, "y1", wait=True)
    sc.run("k0", "enter", clock[0], Y, 1, [])                  # no checkpoint set: refused
    sc.run("k0", "enter", clock[0], Y, 1, [], yck[:1])         # a wrong set: refused
    sc.run("k0", "enter", clock[0], Y, 1, [{"ee" * 32: [{"kind": "junk"}], yck[0][0]: [{"kind": "junk"}]}], yck)
    sc.run("k0", "settled_records", clock[0])
    more = sorted(yck + [["ee" * 32, 0, "ff" * 32]])
    y2a = charter_body("cmpy", 2, [kp(1480).pk], charter_hash(yb1))
    y2b = charter_body("cmpy", 2, [kp(1480).pk], charter_hash(yb1), None, checkpoint_hash(yck[1:]))
    y2c = charter_body("cmpy", 2, [kp(1480).pk], charter_hash(yb1), None, checkpoint_hash(more))
    y2d = charter_body("cmpy", 2, [kp(1480).pk], charter_hash(yb1), None, checkpoint_hash(yck))
    t2 = clock[0] + D + 1                                      # the dead-man period passed, no heartbeats
    sc.run("k0", "dead", t2)
    sc.run("k0", "succeed", t2, y2a, {})                       # drops the checkpoint
    sc.run("k0", "succeed", t2, y2b, {}, yck[1:])              # drops an entry
    sc.run("k0", "succeed", t2, y2c, {}, more)                 # dead man: more than the checkpoint
    coop = {k.pk: sign_charter(k, y2c) for k in yw1[:3]}
    sc.run("k0", "succeed", t2, y2c, coop, yck)                # set does not match the hash
    sc.run("k0", "succeed", t2, y2d, {}, yck)                  # dead man, exactly the checkpoint
    sc.run("k0", "succeed", t2 + 1, y2d, {}, yck)              # the same successor again
    sc.run("k0", "succeed", t2 + 2, y2c, coop, more)           # fenced for y2d already
    del m
    return sc.done(registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}, "y1": {X: chain0, Y: ychain}}, cid=X)


def ratelimit_cases():
    """``sigil.ratelimit``: token-bucket verdicts for a fixed clock script, client keys, loopback."""
    from sigil import ratelimit as RL
    out = {"defaults": {"rate": RL.DEFAULT_RATE, "burst": RL.DEFAULT_BURST, "max_clients": RL.MAX_CLIENTS,
                        "max_connections": RL.MAX_CONNECTIONS, "max_client_connections": RL.MAX_CLIENT_CONNECTIONS,
                        "idle_timeout": RL.IDLE_TIMEOUT}}
    scripts = []
    for rate, burst, max_clients in ((2.0, 3, 2), (RL.DEFAULT_RATE, RL.DEFAULT_BURST, 3), (0.3, 1, 4), (7.5, 5, 1)):
        lim = RL.RateLimiter(rate, burst, max_clients=max_clients)
        calls = []
        now = 0.0
        for i in range(400):
            key = "abcde"[rng.randrange(5 if max_clients > 1 else 2)]
            now += rng.choice([0.0, 0.0, 0.01, 0.05, 0.1, 0.333, 1.0, 2.5])
            calls.append([key, now, lim.admit(key, now)])
        scripts.append({"rate": rate, "burst": burst, "max_clients": max_clients, "calls": calls})
    out["buckets"] = scripts
    out["keys"] = [[h, RL.client_key(h)] for h in (
        "10.1.2.3", "127.0.0.1", "::ffff:10.1.2.3", "2001:db8:1:2:3:4:5:6", "2001:db8::1", "::1", "::",
        "fe80::1:2:3:4", "2001:db8:ffff:ffff:ffff:ffff:ffff:ffff", "example", "")]
    out["loopback"] = [[h, RL.is_loopback(h)] for h in (
        "127.0.0.1", "127.9.9.9", "::1", "localhost", "0.0.0.0", "::", "10.0.0.1", "192.168.1.1", "host", "")]
    return out


def desk_advert_cases() -> list:
    """The signed desk advertisement (``sigil.advert``): the Rust witness signs the same bytes."""
    from sigil.advert import ADVERT_TAG, FRESH_TAG, advert_payload, sign_fresh
    out = []
    for i in range(3):
        k = kp(100 + i)
        desk = {"url": f"http://127.0.0.1:{9000 + i}", "pk": kp(200 + i).pk, "asset": "DESKCOIN",
                "amount": 1 + i, "max_batch": 8 * (i + 1)}
        stamps = {"n": format(0xabcdef + i, "x"), "e": "10001"} if i != 1 else None
        payload = advert_payload(k.pk, "c" * 64, i, stamps, desk, 1700000000 + i, 1700000300 + i)
        out.append({"py_seed": f"sigil-vector-{100 + i}".encode().hex(), "pk": k.pk, "tag": ADVERT_TAG,
                    "payload": payload, "sig": k.sign(ADVERT_TAG, payload), "fresh_tag": FRESH_TAG,
                    "fresh": sign_fresh(k, "c" * 64, i, stamps, desk, payload, format(i + 1, "064x"))})
    return out


def evidence_script():
    """The charter's ``evidence`` flag (SPEC §3.7): FREEZE accepts a successor that carries ``true`` or
    none (the flag may be dropped), and refuses one whose flag is anything else. Old charter X v0 =
    e0..e3 (itself flagged); each member freezes for one successor, so each takes one case."""
    old = [kp(1500 + i) for i in range(4)]
    new = [kp(1510 + i) for i in range(4)]
    body0 = charter_body("evid", 0, [k.pk for k in old], None, evidence=True)
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    o = [Witness(k, reg0, lambda: clock[0]) for k in old]
    for w in o:
        w.join(X, 0)
    for i in range(4):
        sc.add("e%d" % i, o[i], 1500 + i, "v0")
    good = charter_body("evid", 1, [k.pk for k in new], charter_hash(body0), evidence=True)
    plain = charter_body("evid", 1, [k.pk for k in new], charter_hash(body0))
    sc.run("e0", "freeze", 1700000001, good)
    sc.run("e0", "freeze", 1700000002, good)                         # asked again: the same answer
    sc.run("e0", "freeze", 1700000003, plain)                        # another successor: refused
    sc.run("e1", "freeze", 1700000004, plain)                        # the flag dropped: allowed
    for bad in (False, "true", 1, None, [True]):
        sc.run("e2", "freeze", 1700000005, dict(good, evidence=bad))   # not a valid flag: refused, still unfrozen
    sc.run("e3", "freeze", 1700000006, dict(good, extra=True))       # any other key: refused
    sc.run("e2", "freeze", 1700000007, good)
    return sc.done(registries={"v0": {X: chain0}}, cid=X)


def release_script():
    """Release certificates (SPEC §5.8): UNHELD, EXPIRE and RECEIPT on a witness and a standby member, the
    final form made of the receipts, the veto, and the replay refused after the rotation.

    X v0 = w0..w3 with committee k0..k3; v1 is n0 alone. Replayed by the Rust test: w0, k0 and n0. Two
    authorisations expire at ``exp``: ``sA``'s reaches only w1, ``sH``'s is mirrored to k0 and voted by
    w0 (both hold it).
    """
    ws = [kp(1500 + i) for i in range(4)]
    ks = [kp(1510 + i) for i in range(4)]
    new = kp(1520)
    body0 = charter_body("rel", 0, [k.pk for k in ws], None, successor_clause([k.pk for k in ks], 10 ** 7))
    X = constellation_id(body0)
    chain0 = [{"body": body0, "sigs": {}}]
    reg0 = Registry()
    reg0.add_chain(X, chain0)
    clock = [1700000000]
    sc = Script(clock)
    w = [Witness(k, reg0, lambda: clock[0]) for k in ws]
    for x in w:
        x.join(X, 0)
    sc.add("w0", w[0], 1500, "v0")
    m = [Standby(k, reg0, lambda: clock[0]) for k in ks]
    for x in m:
        x.enter(X, 0, [])
    sc.add_standby("k0", m[0], 1510, "v0")
    owner = kp(1550)
    exp, late = 1700000100, 1700000200

    def mk(salt):
        p = {"home": X, "lock": locks.sig(owner.pk), "salt": salt}
        return p, model.sigil_of(p)

    def req(sigil, p, tag, expires=exp, gen=0, version=0, signer=owner):
        h = {"inputs": [[sigil, gen]], "body": tag * 32}
        u = locks.empty_unlock(expires)
        u["sigs"][signer.pk] = locks.sign_unlock(signer, sigil, model.transition_id(h), expires)
        return {"sigil": sigil, "header": h, "home": X, "lock": p["lock"], "salt": p["salt"], "unlock": u,
                "version": version}

    pA, sA = mk("a1")
    pH, sH = mk("b2")
    rA, rH = req(sA, pA, "a1"), req(sH, pH, "b2")
    tA = model.transition_id(rA["header"])
    acks = [m[0].mirror_bind(rH)] + [x.mirror_bind(rH) for x in m[1:3]]
    sc.run("w0", "spend", 1700000010, dict(rH, mirror=acks))
    sc.run("k0", "mirror", 1700000011, rH)
    sc.run("w0", "unheld", exp, rA)                                   # not expired: exactly at expiry
    sc.run("k0", "unheld", exp, rA)
    for who in ("w0", "k0"):
        for bad in ("not a request", dict(rA, version=1), dict(rA, home="x"), dict(rA, sigil=sH),
                    req(sA, pA, "a1", signer=kp(1599)), dict(rA, unlock=locks.empty_unlock(exp)),
                    req(sA, pA, "a1", expires=1 << 62)):
            sc.run(who, "unheld", late, bad)
        sc.run(who, "unheld", late, rH)                               # it holds this binding
        sc.run(who, "unheld", late, rA)

    def cert(sigil, tid, gen=0, expires=exp, version=0, members=ws, standby=ks):
        body = model.release_payload(X, version, sigil, gen, tid, expires)
        return {"kind": "expired", "version": version, "gen": gen, "tid": tid, "expires": expires,
                "sigs": {k.pk: k.sign("unheld", body) for k in members},
                "standby": {k.pk: k.sign("unmirrored", body) for k in standby}}

    good = cert(sA, tA)
    forged = dict(good, sigs=dict(good["sigs"], **{ws[0].pk: "00" * 64}))
    bad = [cert(sA, tA, members=ws[:3]), cert(sA, tA, standby=ks[:2]),
           cert(sA, tA, standby=ks[:3]),                                        # a quorum is not every member
           forged, dict(good, expires=exp + 1),
           dict(good, gen=1), dict(good, version=1), dict(good, gen=True), dict(good, sigs=[]),
           cert(sA, tA, members=ws + [new]), cert(sA, tA, standby=ks + [new]), "not a certificate",
           dict(good, pad="x" * (64 << 10))]
    for who in ("w0", "k0"):
        for c in bad:
            sc.run(who, "expire", late, sA, c)
        sc.run(who, "expire", late, sH, good)                         # another sigil's
        sc.run(who, "expire", late, 7, good)
        sc.run(who, "expire", late, sA, good)
        sc.run(who, "expire", late, sA, good)                         # idempotent
        sc.run(who, "expire", late, sA, cert(sA, tA, expires=exp - 1))  # covered
    sc.run("w0", "record", late, sA)
    # The veto: a certificate held refuses the authorisation it covers, even to a clock on which it is live.
    sc.run("w0", "spend", exp - 50, rA)
    sc.run("k0", "mirror", exp - 50, rA)

    def final(sigil, tid, gen=0, expires=exp, version=0):
        body = model.release_payload(X, version, sigil, gen, tid, expires)
        return dict(cert(sigil, tid, gen, expires, version), stored=True,
                    sigs={k.pk: k.sign("stored", body) for k in ws},
                    standby={k.pk: k.sign("stored_mirror", body) for k in ks})

    done = final(sA, tA)
    for who in ("w0", "k0"):
        for c in (done, forged, dict(good, stored=False), dict(good, stored=1), "not a certificate",
                  cert(sA, tA, members=ws[:3])):
            sc.run(who, "receipt", late, sA, c)
        sc.run(who, "receipt", late, sA, good)
        for c in (dict(done, sigs=good["sigs"]), dict(good, sigs=done["sigs"]), dict(done, stored=False),
                  dict(done, standby=good["standby"])):                   # statements are not receipts
            sc.run(who, "expire", late, sA, c)
        sc.run(who, "expire", late, sA, done)                             # replaces the bare one
        sc.run(who, "expire", late, sA, done)
        sc.run(who, "expire", late, sA, good)                             # covered by the final one
    sc.run("w0", "record", late, sA)
    # A seal of the certified transition outranks the certificate (it takes every member lying).
    votes = []
    for k in ws[:3]:
        v = {"constellation": X, "version": 0, "witness": k.pk, "sigil": sH, "gen": 0,
             "tid": model.transition_id(rH["header"]), "time": 5}
        v["sig"] = k.sign("vote", model.vote_payload(v))
        votes.append(v)

    nxt = charter_body("rel", 1, [new.pk], charter_hash(body0), None)
    sigs, snaps = {}, []
    for i, x in enumerate(w):
        if i == 0:
            out = sc.run("w0", "freeze", late + 1, nxt)["ok"]
            sig, snap = out["sig"], out["snapshot"]
        else:
            sig, snap = x.freeze(nxt)
        sigs[ws[i].pk] = sig
        snaps.append(snap)
    for who in ("w0",):
        sc.run(who, "unheld", late + 2, rA)                           # frozen: signs nothing, keeps nothing
        sc.run(who, "expire", late + 2, sA, good)
        sc.run(who, "receipt", late + 2, sA, good)
    out = sc.run("k0", "succeed", late + 3, nxt, sigs)["ok"]
    snaps.append(out["snapshot"])
    sigs[ks[0].pk] = out["sig"]
    for i in (1, 2):
        sigs[ks[i].pk] = m[i].succeed(nxt, sigs)[0]
    reg1 = Registry()
    reg1.add_chain(X, chain0 + [{"body": nxt, "sigs": sigs}])

    def bind(r):
        return {"kind": "bind", "gen": r["header"]["inputs"][0][1],
                "auth": {k: r[k] for k in ("home", "lock", "salt", "unlock", "header")}}

    pB, sB = mk("c3")
    rB = req(sB, pB, "c3")
    pC, sC = mk("d4")
    rC, rC_again = req(sC, pC, "d4"), req(sC, pC, "d4", expires=exp + 10 ** 6)
    pE, sE = mk("e5")
    rE, rE_again = req(sE, pE, "e5"), req(sE, pE, "e5", expires=exp + 10 ** 6)
    tE = model.transition_id(rE["header"])
    forged_bind = {sA: [bind(rA)], sB: [cert(sB, model.transition_id(rB["header"]), members=ws[:3]), bind(rB)],
                   sC: [bind(rC_again), final(sC, model.transition_id(rC["header"]))],
                   sE: [bind(rE), cert(sE, tE)],                          # bare: carried, drops nothing
                   sH: [final(sH, model.transition_id(rH["header"])),
                        {"kind": "seal", "seal": model.seal_from_votes(votes)}]}
    sc.add("n0", Witness(new, reg1, lambda: clock[0]), 1520, "v1", adopt=True)
    sc.run("n0", "adopt", late + 4, X, 1, snaps + [forged_bind])
    for x in (sA, sB, sC, sE, sH):
        sc.run("n0", "record", late + 5, x)
    sc.run("n0", "spend", late + 6, dict(rE, version=1))              # held, and vetoed
    sc.run("n0", "spend", late + 6, dict(rE_again, version=1))        # recorded, then voted
    sc.run("n0", "record", late + 6, sE)
    sc.run("n0", "spend", late + 6, dict(rA, version=1))              # voided, and expired
    sc.run("n0", "spend", late + 6, dict(rC_again, version=1))        # a later authorisation is not voided
    return sc.done(cid=X, registries={"v0": {X: chain0}, "v1": {X: reg1.chain(X)}})


def main():
    from sigil.advert import FRESH_ADVERT_TTL
    vectors = {
        "canonical": canonical_cases(), "keys": key_cases(), "model": model_cases(), "locks": lock_cases(),
        "proofs": proof_cases(), "witness": witness_script(), "rotation": rotation_script(), "rotation_top": rotation_top_scripts(),
        "rotation_late_release": rotation_late_release_script(),
        "stamps": stamp_cases(), "gossip": gossip_script(),
    }
    # Last, so the seeded RNG gives every earlier section the same values as before.
    vectors["limits"] = limits_script()
    vectors["ratelimit"] = ratelimit_cases()
    vectors["succession"] = succession_script()
    vectors["compaction"] = compaction_script()
    vectors["evidence"] = evidence_script()
    vectors["release_certificate"] = release_script()
    vectors["paged"] = paged_script()
    vectors["ed25519_edge"] = ed25519_edge_cases()
    vectors["desk_advert"] = desk_advert_cases()
    vectors["desk_advert_ttl"] = FRESH_ADVERT_TTL   # the signed "I answer nonces" mark
    json.dump(vectors, sys.stdout, sort_keys=True, indent=None, separators=(",", ":"))
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
