"""Wire compatibility: every endpoint of docs/WIRE.md answers identically from Rust and Python.

Each comparison runs a *twin pair*: a Rust and a Python process holding the **same key**,
registry and constellation, on separate stores, so their answers must be identical JSON
(Ed25519 is deterministic; only a vote's ``time``, and so its ``sig``, may differ when the two
answers straddle a second, so votes are compared without them after their signatures are
checked). Every request is sent to both twins in the same order, and the HTTP status, the
error kind, the message and the result must match.

The requests are generated from WIRE.md: the endpoint tables are parsed, and every endpoint
listed there gets the generic cases (not JSON, not an object, missing fields, each field of
the wrong type, a body over the cap, admin calls without / with a wrong / with the token)
plus its specific cases (valid calls, conflicts, the size caps of SPEND, RELEASE and MIRROR,
the generation limit, the gossip and charter caps, rate limiting). A WIRE.md endpoint with no
generated case fails the test, so the document and this suite cannot drift apart.

Known, documented differences (docs/BENCHMARKS.md "Compatibility notes") are listed in
``KNOWN`` with the reason; anything else that differs is a failure.
"""

import json
import os
import re
import shutil
import time
import unittest

from sigil import locks, model, paging
from sigil.charter import MAX_WITNESSES, charter_body, charter_hash, constellation_id, sign_charter
from sigil.crypto import KeyPair, verify
from sigil.witnessd import load_key, load_mint, load_registry

from tests.integration.compat_harness import (ROOT, Daemon, http, make_tmpdir, new_constellation, requires_rust,
                                       wait_http, witnessd, write_token)

WIRE = os.path.join(ROOT, "docs", "WIRE.md")
MIB = 1 << 20
PAGING_CALLS = (("/v0/handover_begin", ["constellation", "version", "charter", "pages", "bytes"]),
                ("/v0/handover_page", ["handover", "index", "page"]), ("/v0/handover_commit", ["handover"]),
                ("/v0/snapshot_page", ["capture", "index"]))
TYPE_FUZZ = [None, 5, "x", [], {}, True, -1]

# Texts at the edges of JSON, each with whether the two witnesses must accept it as a value
# inside a request. The two parsers are separate code (Python's ``json`` plus ``portable``; the
# Rust witness's own), so this is what holds them to one language (WIRE.md "Portable JSON").
NEST = lambda n, leaf=b"": b"[" * n + leaf + b"]" * n  # noqa: E731
I128_MAX = 2**127 - 1
JSON_ACCEPTED = [
    b"null", b"true", b"false", b"0", b"-0", b"-0.0", b"1.5", b"1e5", b"1E+5", b"1e-400", b'""', b"[]", b"{}",
    b" \t\r\n[ 1 , 2 ] \n", b'{"a":1,"a":2}', b'{"":{"":[]}}',
    b'"\\" \\\\ \\/ \\b \\f \\n \\r \\t"', b'"\\u0000"', b'"\\u00E9\\uABCD"', b'"\\ud83d\\ude00"',
    '"\u00e9\U0001f600\u2028"'.encode(), b'"\x7f"',
    str(I128_MAX).encode(), str(-I128_MAX - 1).encode(), NEST(255), NEST(256), NEST(255, b"1"),
]
JSON_REFUSED = [
    b"", b" ", b"nul", b"nulll", b"True", b"NaN", b"Infinity", b"-Infinity", b"1e400", b"-1e400",
    b"01", b"-01", b"+1", b".5", b"1.", b"1.e5", b"1e", b"1e+", b"-", b"0x10", b"1_000", b"1 2",
    str(I128_MAX + 1).encode(), str(-I128_MAX - 2).encode(),
    b"[1,]", b"[,1]", b"[1", b"[1}", b"]", b"{,}", b'{"a":1,}', b'{"a"}', b'{"a" 1}', b'{"a":}', b"{a:1}", b"{1:2}",
    b"'a'", b"[1] // c", b"/* c */1", b"{}x",
    b'"', b'"a', b'"\\', b'"\\x41"', b'"\\U00e9"', b'"\\u"', b'"\\u12"', b'"\\u12g4"', b'"\\u 123"', b'"\\u+123"',
    '"\\u111\u00e9"'.encode(), '"\\u\U0001f600"'.encode(),
    b'"\\ud800"', b'"\\udc00"', b'"\\ud800x"', b'"\\ud800\\u0041"', b'"\\ud800\\ud800"', b'"\\ude00\\ud83d"',
    b'"\x00"', b'"\x1f"', b'"\n"', b'"\t"',
    b'"\xff"', b'"\x80"', b'"\xc0\xaf"', b'"\xed\xa0\x80"', b'"\xf4\x90\x80\x80"', b'"\xe2\x82"',
    b"\x0b1", b"\x0c1", b"\xc2\xa01", b"\x001", b"1\x00",
    NEST(257), NEST(256, b"1"), NEST(5000), b"[" * 5000,
]


def wire_endpoints() -> dict:
    """``{(role, method, path): admin}`` for every endpoint row of the WIRE.md tables."""
    out, role = {}, "witness"
    with open(WIRE, encoding="utf-8") as wire:
        for line in wire:
            if line.startswith("## "):
                role = "standby" if line.strip() == "## Succession" else "witness"
            if not line.startswith("| GET") and not line.startswith("| POST"):
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            method = cells[0]
            # e.g. "`/v0/charters`, `/v0/proofs`; POST `/v0/gossip`": a later verb applies onwards
            for part in re.split(r";\s*", cells[1]):
                m = re.match(r"(GET|POST)\s+(.*)", part)
                if m:
                    method, part = m.group(1), m.group(2)
                for path in re.findall(r"`(/v0/[a-z_]+)`", part):
                    out[(role, method, path)] = "(admin)" in part
    return out


def load_json(path: str):
    with open(path) as f:
        return json.load(f)


def is_vote(x) -> bool:
    return isinstance(x, dict) and {"witness", "sig", "time", "tid", "sigil"} <= set(x)


def normalise(x, bad_sigs: list):
    """Strip ``time`` and ``sig`` from votes (after checking the signature), recursively."""
    if isinstance(x, dict):
        if is_vote(x):
            try:
                ok = verify(x["witness"], "vote", model.vote_payload(x), x["sig"])
            except Exception:  # noqa: BLE001 - a malformed vote is a bad signature
                ok = False
            if not ok:
                bad_sigs.append(x)
            x = {k: v for k, v in x.items() if k not in ("time", "sig")}
        return {k: normalise(v, bad_sigs) for k, v in x.items()}
    if isinstance(x, list):
        return [normalise(v, bad_sigs) for v in x]
    return x


# Differences the project documents as deliberate (docs/BENCHMARKS.md "Compatibility notes":
# "the Rust witness may refuse what the reference accepts, never the reverse"), and minor known
# wire differences. Keyed by case name; the value says why. A listed case must still answer an
# error on the Rust side.
KNOWN: dict = {
    "witness POST v1": "minor: a path outside /v0/ is 404 in Rust, 400 in Python; both bad_request",
    "standby POST v1": "minor: a path outside /v0/ is 404 in Rust, 400 in Python; both bad_request",
}


def comparable(code: int, body, retry: bool):
    """What must match: status, kind, result and vote always; the message unless the status is
    400 (``bad_request`` messages are implementation text: Python exception strings, parser
    errors; WIRE.md defines only the kind)."""
    if isinstance(body, dict) and "error" in body and code == 400:
        body = {k: v for k, v in body.items() if k != "message"}
    return code, body, retry


class Recorder:
    """Sends each case to both twins and collects the differences."""

    def __init__(self):
        self.diffs: list = []
        self.covered: set = set()
        self.cases = 0
        self.soft: list = []
        self.messages: list = []   # bad_request message differences (reported, not failures)

    def send(self, name: str, twins: tuple, role: str, path: str, body=None, *, raw: bytes | None = None,
             method: str | None = None, headers: dict | None = None, expect: int | None = None):
        rust, py = twins
        method = method or ("GET" if body is None and raw is None else "POST")
        self.covered.add((role, method, path))
        self.cases += 1
        a = http(rust.url, path, body, raw=raw, method=method, headers=headers)
        b = http(py.url, path, body, raw=raw, method=method, headers=headers)
        bad: list = []
        ra = (a[0], normalise(a[1], bad), "retry-after" in a[2])
        rb = (b[0], normalise(b[1], bad), "retry-after" in b[2])
        if bad:
            self.diffs.append((name, "invalid vote signature", bad))
        if comparable(*ra) != comparable(*rb):
            if name in KNOWN and a[0] >= 400:
                self.soft.append((name, KNOWN[name], ra, rb))
            else:
                self.diffs.append((name, {"rust": ra, "python": rb}))
        elif ra != rb:
            self.messages.append((name, ra[1].get("message"), rb[1].get("message")))
        if expect is not None and b[0] != expect:
            self.diffs.append((name, f"python answered {b[0]}, expected {expect}", rb))
        return b[1]

    def generic(self, twins, role: str, path: str, fields: list, token: str | None = None, admin: bool = False):
        """The generic cases of one POST endpoint."""
        auth = {"Authorization": f"Bearer {token}"} if admin and token else None
        n = f"{role}{path}"
        if admin:
            self.send(f"{n} no token", twins, role, path, {})
            self.send(f"{n} wrong token", twins, role, path, {}, headers={"Authorization": "Bearer nope"})
            self.send(f"{n} not bearer", twins, role, path, {}, headers={"Authorization": token or "x"})
        self.send(f"{n} not json", twins, role, path, raw=b"not json", headers=auth)
        self.send(f"{n} array body", twins, role, path, raw=b"[]", headers=auth)
        self.send(f"{n} empty body", twins, role, path, raw=b"", headers=auth)
        self.send(f"{n} missing fields", twins, role, path, {}, headers=auth)
        if not admin:
            pad = b'{"pad": "' + b"x" * MIB + b'"}'
            self.send(f"{n} over 1 MiB", twins, role, path, raw=pad, headers=auth, expect=400)
        for f in fields:
            for v in TYPE_FUZZ:
                body = {g: (v if g == f else None) for g in fields}
                body[f] = v
                self.send(f"{n} {f}={json.dumps(v)}", twins, role, path, body, headers=auth)


@requires_rust
class WireCompatTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = cls.dir = make_tmpdir(cls, "wire")
        cls.token, cls.token_file = write_token(d)
        c = cls.c = new_constellation(d, "twin", 4)
        cls.cid, cls.reg = c["cid"], c["registry"]
        cls.wkeys = [load_key(k) for k in c["keys"]]
        cls.k4 = os.path.join(d, "keys", "new-member.json")   # a member of version 1 only
        witnessd("keygen", "--out", cls.k4)
        logs = os.path.join(d, "logs")
        os.makedirs(logs)

        def twin(name, key, extra=(), role="witness", cid=None, registry=None):
            ds = []
            for kind, ext in (("rust", "redb"), ("python", "db")):
                ds.append(Daemon(kind, key, registry or cls.reg, cid or cls.cid, os.path.join(d, f"{name}-{kind}.{ext}"),
                                 os.path.join(logs, f"{name}-{kind}.log"), role=role,
                                 args=["--admin-token", cls.token_file, *extra]))
            return tuple(ds)

        cls.twin = staticmethod(twin)
        # The stamped twins share one stamp key, so their blind signatures are identical.
        mint = load_mint(os.path.join(d, "stamped-python.db.stamps.json"))
        shutil.copy(os.path.join(d, "stamped-python.db.stamps.json"), os.path.join(d, "stamped-rust.redb.stamps.json"))
        cls.mint_pub = mint.public
        cls.plain = twin("plain", c["keys"][0])
        # The scoped stamp token (the desk's) authorises sell_stamp and nothing else.
        cls.stamp_token, stamp_token_file = write_token(os.path.join(d, "keys"))
        cls.stamped = twin("stamped", c["keys"][1], ["--stamps", "--stamp-token", stamp_token_file])
        cls.limited = twin("limited", c["keys"][2], ["--rate-limit", "1", "--rate-burst", "3"])
        # A constellation with a successor committee, for the standby calls (no probing).
        s = cls.s = new_constellation(d, "heir", 4, committee=4, dead_man=1)
        cls.skeys = [load_key(k) for k in s["keys"]]
        cls.ckeys = [load_key(k) for k in s["committee"]]
        cls.standby = twin("standby", s["committee"][0], role="standby", cid=s["cid"], registry=s["registry"])
        cls.heirw = twin("heirw", s["keys"][0], cid=s["cid"], registry=s["registry"])
        for t in (cls.plain, cls.stamped, cls.limited, cls.standby, cls.heirw):
            for dmn in t:
                dmn.start(wait=False)
                cls.addClassCleanup(dmn.stop)
        for t in (cls.plain, cls.stamped, cls.limited, cls.standby, cls.heirw):
            for dmn in t:
                wait_http(dmn.url, proc=dmn.proc, log=dmn.log)
        # The standby twins report `dead` once dead_man (1 s) has passed with no member heard;
        # compare their info only once both are past that point, not on either side of it.
        time.sleep(2)
        cls.owner = KeyPair.from_seed(b"\x07" * 32)
        cls.rec = Recorder()

    # ------------------------------------------------------------ builders

    def parcel(self, salt: str, cid=None, lock=None):
        p = model.parcel(cid or self.cid, "x", 1, lock or locks.sig(self.owner.pk), salt)
        return p, model.sigil_of(p)

    @staticmethod
    def hdr(inputs, tag: str) -> dict:
        return {"inputs": [list(i) for i in inputs], "body": tag * 64}

    def req(self, h, sigil, p, exp=None, signer=None):
        exp = int(time.time()) + 600 if exp is None else exp
        u = locks.empty_unlock(exp)
        u["sigs"][(signer or self.owner).pk] = locks.sign_unlock(signer or self.owner, sigil, model.transition_id(h), exp)
        return {"sigil": sigil, "header": h, "home": p["home"], "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def vote(self, kp, cid, sigil, gen, tid, version=0):
        v = {"constellation": cid, "version": version, "witness": kp.pk, "sigil": sigil, "gen": gen, "tid": tid,
             "time": 1_700_000_000}
        v["sig"] = kp.sign("vote", model.vote_payload(v))
        return v

    def seal(self, keys, cid, sigil, gen, tid):
        return model.seal_from_votes([self.vote(k, cid, sigil, gen, tid) for k in keys])

    def certificate(self, keys, cid, sigil, gen, tid, expires, committee=(), version=0):
        """A release certificate (SPEC 5.8) of charter ``version``."""
        body = model.release_payload(cid, version, sigil, gen, tid, expires)
        return {"kind": "expired", "version": version, "gen": gen, "tid": tid, "expires": expires,
                "sigs": {k.pk: k.sign("unheld", body) for k in keys},
                "standby": {k.pk: k.sign("unmirrored", body) for k in committee}}

    def release_cases(self, twins, role: str, cid: str, keys, committee, held_sigil, held, p, sigil):
        """UNHELD and EXPIRE (SPEC 5.8). ``held`` is a request whose binding the pair holds."""
        r, past = self.rec, int(time.time()) - 60
        gone = self.req(self.hdr([(sigil, 0)], "d"), sigil, p, exp=past)
        gone = dict(gone, version=0)
        tid = model.transition_id(gone["header"])
        r.send(f"{role} unheld valid", twins, role, "/v0/unheld", {"request": gone}, expect=200)
        r.send(f"{role} unheld held", twins, role, "/v0/unheld", {"request": held}, expect=403)
        r.send(f"{role} unheld unexpired", twins, role, "/v0/unheld",
               {"request": dict(self.req(gone["header"], sigil, p), version=0)}, expect=403)
        r.send(f"{role} unheld other version", twins, role, "/v0/unheld", {"request": dict(gone, version=1)}, expect=403)
        r.send(f"{role} unheld unsigned", twins, role, "/v0/unheld",
               {"request": dict(gone, unlock=locks.empty_unlock(past))}, expect=403)
        for f in ("version", "sigil", "header", "home", "lock", "salt", "unlock"):
            r.send(f"{role} unheld without {f}", twins, role, "/v0/unheld",
                   {"request": {k: v for k, v in gone.items() if k != f}})
        cert = self.certificate(keys, cid, sigil, 0, tid, past, committee)
        r.send(f"{role} expire junk", twins, role, "/v0/expire", {"sigil": sigil, "certificate": {"kind": "expired"}},
               expect=403)
        r.send(f"{role} expire one signature short", twins, role, "/v0/expire",
               {"sigil": sigil, "certificate": dict(cert, sigs=dict(list(cert["sigs"].items())[1:]))}, expect=403)
        if committee:   # a quorum of the committee is not every member of it
            r.send(f"{role} expire one standby signature short", twins, role, "/v0/expire",
                   {"sigil": sigil, "certificate": dict(cert, standby=dict(list(cert["standby"].items())[1:]))},
                   expect=403)
        r.send(f"{role} expire of another sigil", twins, role, "/v0/expire",
               {"sigil": held_sigil, "certificate": cert}, expect=403)
        r.send(f"{role} expire too large", twins, role, "/v0/expire",
               {"sigil": sigil, "certificate": dict(cert, pad="x" * (65 << 10))}, expect=403)
        r.send(f"{role} expire valid", twins, role, "/v0/expire", {"sigil": sigil, "certificate": cert}, expect=200)
        r.send(f"{role} expire again", twins, role, "/v0/expire", {"sigil": sigil, "certificate": cert}, expect=200)
        body = model.release_payload(cid, 0, sigil, 0, tid, past)
        final = dict(cert, stored=True, sigs={k.pk: k.sign("stored", body) for k in keys},
                     standby={k.pk: k.sign("stored_mirror", body) for k in committee})
        for name, bad in (("junk", {"kind": "expired"}), ("final", final), ("not an object", 7),
                          ("one signature short", dict(cert, sigs=dict(list(cert["sigs"].items())[1:])))):
            r.send(f"{role} receipt {name}", twins, role, "/v0/receipt", {"sigil": sigil, "certificate": bad},
                   expect=403)
        r.send(f"{role} receipt valid", twins, role, "/v0/receipt", {"sigil": sigil, "certificate": cert}, expect=200)
        for name, bad in (("statements as receipts", dict(cert, stored=True)),
                          ("receipts as statements", dict(cert, sigs=final["sigs"], standby=final["standby"])),
                          ("stored false", dict(final, stored=False)), ("stored one", dict(final, stored=1))):
            r.send(f"{role} expire {name}", twins, role, "/v0/expire", {"sigil": sigil, "certificate": bad},
                   expect=403)
        for name, ok in (("final", final), ("final again", final), ("bare after final", cert)):
            r.send(f"{role} expire {name}", twins, role, "/v0/expire", {"sigil": sigil, "certificate": ok}, expect=200)
        # The veto: held, the certificate refuses the authorisation it covers.
        path = "/v0/spend" if role == "witness" else "/v0/mirror"
        r.send(f"{role} released", twins, role, path, {"request": gone}, expect=403)

    def paging_cases(self, r, tok: dict, members, snap: dict, v1: dict, s0: str):
        """A hand-over in pages (docs/WIRE.md) to a second fresh member of version 1; ``members`` are the
        frozen twins it comes from."""
        cid, W = self.cid, "witness"
        AD = self.twin("paged", self.k4, ["--adopt"])
        for dmn in AD:
            dmn.start()
            self.addCleanup(dmn.stop)
        merged = paging.Merged()
        merged.add(snap)
        merged.add({"ab" * 32: [{"kind": "junk", "pad": "é" * 40, "n": 2 ** 80, "f": 0.1}]})
        pages = merged.pages(300)
        self.assertGreater(len(pages), 2)
        body = {"constellation": cid, "version": 1, "charter": charter_hash(v1),
                "pages": [paging.page_digest(x) for x in pages], "bytes": sum(map(len, pages))}

        def send(name, path, body, expect=None):
            return r.send(f"paged {name}", AD, W, path, body, headers=tok, expect=expect)

        send("begin unknown version", "/v0/handover_begin", body, 400)    # the chain is not known yet
        send("gossip", "/v0/gossip", {"charters": {cid: load_registry(self.reg).chain(cid) + [{"body": v1, "sigs": {
            k.pk: sign_charter(k, v1) for k in self.wkeys[:3]}}]}})
        for name, over, code in (("version bool", {"version": True}, 400), ("version text", {"version": "1"}, 400),
                                 ("version zero", {"version": 0}, 400), ("charter upper", {"charter": "AB" * 32}, 403),
                                 ("another charter", {"charter": "ab" * 32}, 403), ("no pages", {"pages": []}, 400),
                                 ("page not a digest", {"pages": [1]}, 400), ("bytes float", {"bytes": 2.0}, 400),
                                 ("bytes zero", {"bytes": 0}, 400), ("bytes over", {"bytes": (1 << 30) + 1}, 400)):
            send(f"begin {name}", "/v0/handover_begin", dict(body, **over), code)
        for f in body:
            send(f"begin without {f}", "/v0/handover_begin", {k: v for k, v in body.items() if k != f})
        name = send("begin", "/v0/handover_begin", body, 200)["ok"]["handover"]
        page = [json.loads(x) for x in pages]
        send("commit early", "/v0/handover_commit", {"handover": name}, 403)
        send("page", "/v0/handover_page", {"handover": name, "index": 1, "page": page[1]}, 200)
        send("page again", "/v0/handover_page", {"handover": name, "index": 1, "page": page[1]}, 200)
        send("page at another index", "/v0/handover_page", {"handover": name, "index": 0, "page": page[1]}, 403)
        send("page of another name", "/v0/handover_page", {"handover": "ab" * 32, "index": 0, "page": page[0]}, 403)
        for bad in (True, 0.0, -1, len(pages), "0", None):
            send(f"page index {bad!r}", "/v0/handover_page", {"handover": name, "index": bad, "page": page[0]}, 400)
        send("page not an object", "/v0/handover_page", {"handover": name, "index": 0, "page": [page[0]]}, 400)
        send("commit incomplete", "/v0/handover_commit", {"handover": name}, 403)
        send("begin resumes", "/v0/handover_begin", body, 200)
        for i, x in enumerate(page):
            send(f"page {i}", "/v0/handover_page", {"handover": name, "index": i, "page": x}, 200)
        send("commit", "/v0/handover_commit", {"handover": name}, 200)
        send("commit again", "/v0/handover_commit", {"handover": name}, 403)
        send("begin when adopted", "/v0/handover_begin", body, 200)
        send("begin for another version", "/v0/handover_begin", dict(body, version=2), 403)
        send("status", "/v0/status", {"sigil": s0, "gen": 0}, 200)
        send("size", "/v0/handover_size", {}, 200)
        for rust_py in members:         # the pages of a frozen member's own snapshot
            got = http(rust_py.url, "/v0/freeze", {"charter": v1, "page_bytes": 200}, headers=tok)[1]["ok"]
            self.assertEqual(sorted(got), ["capture", "pages", "sig"], rust_py.kind)
            first = http(rust_py.url, "/v0/snapshot_page", {"capture": got["capture"], "index": 0}, headers=tok)
            self.assertEqual((first[0], sorted(first[1]["ok"])), (200, ["capture", "index", "page"]), rust_py.kind)
        for name, body_, code in (("unknown capture", {"capture": "ab" * 32, "index": 0}, 403),):
            r.send(f"paged snapshot_page {name}", members, W, "/v0/snapshot_page", body_, headers=tok, expect=code)
        for bad in (0, -1, True, 1.5, "7"):
            r.send(f"paged freeze page_bytes {bad!r}", members, W, "/v0/freeze",
                   {"charter": v1, "page_bytes": bad}, headers=tok, expect=400)

    # ------------------------------------------------------------ the run

    def test_every_endpoint_matches(self):
        try:
            self._every_endpoint()
        finally:
            self.report()

    def _every_endpoint(self):
        r, W, S = self.rec, "witness", "standby"
        P, ST, SB = self.plain, self.stamped, self.standby
        cid = self.cid
        tok = {"Authorization": f"Bearer {self.token}"}
        # --- GET endpoints and unknown paths
        for t, role in ((P, W), (ST, W), (SB, S)):
            for path in ("/v0/info", "/v0/charters", "/v0/proofs", "/v0/bonds", f"/v0/charters/{cid}",
                         f"/v0/charters/{'ab' * 32}", "/v0/charters/not-a-cid", "/v0/charters/",
                         "/v0/charters/a/b", f"/v0/charters/{cid}/", f"/v0/charters/{cid}?x=1"):
                r.send(f"{role} GET {path}", t, role, path)
            r.send(f"{role} GET unknown", t, role, "/v0/nope")
            r.send(f"{role} GET root", t, role, "/")
            r.send(f"{role} POST unknown", t, role, "/v0/nope", {})
            r.send(f"{role} POST v1", t, role, "/v1/spend", {})
            r.send(f"{role} GET a POST path", t, role, "/v0/status", method="GET")
        # --- generic cases of every POST endpoint
        for path, fields in (("/v0/spend", ["request"]), ("/v0/release", ["sigil", "proof"]),
                             ("/v0/status", ["sigil"]),
                             ("/v0/heartbeat", ["challenge"]), ("/v0/gossip", ["charters", "proofs", "forks"]),
                             ("/v0/settle", ["settlement"]), ("/v0/unheld", ["request"]),
                             ("/v0/expire", ["sigil", "certificate"]), ("/v0/receipt", ["sigil", "certificate"])):
            r.generic(P, W, path, fields)
        for path, fields in (("/v0/freeze", ["charter"]), ("/v0/adopt", ["constellation", "version", "snapshots"]),
                             ("/v0/settled", []), ("/v0/handover_size", ["checkpoint"]), *PAGING_CALLS):
            r.generic(P, W, path, fields, self.token, admin=True)
        # sell_stamp is an operator call: the generic cases, on a witness with stamps and without.
        r.generic(P, W, "/v0/sell_stamp", ["blinded"], self.token, admin=True)
        r.generic(ST, W, "/v0/sell_stamp", ["blinded"], self.token, admin=True)
        for path, fields in (("/v0/mirror", ["request"]), ("/v0/note_release", ["sigil", "entry"]),
                             ("/v0/status", ["sigil"]), ("/v0/gossip", ["charters", "proofs", "forks"]),
                             ("/v0/unheld", ["request"]), ("/v0/expire", ["sigil", "certificate"]),
                             ("/v0/receipt", ["sigil", "certificate"])):
            r.generic(SB, S, path, fields)
        for path, fields in (("/v0/standby", ["constellation", "version", "snapshots"]),
                             ("/v0/succeed", ["charter", "sigs"]), ("/v0/probe", ["urls"]), ("/v0/settled", []),
                             ("/v0/handover_size", ["checkpoint"]), *PAGING_CALLS):
            r.generic(SB, S, path, fields, self.token, admin=True)
        # --- SPEND: every field of a request missing or of the wrong type
        p0, s0 = self.parcel("aa" * 16)
        T1 = self.hdr([(s0, 0)], "1")
        good = self.req(T1, s0, p0)
        for f in list(good):
            r.send(f"spend request without {f}", P, W, "/v0/spend", {"request": {k: v for k, v in good.items() if k != f}})
            for v in TYPE_FUZZ:
                r.send(f"spend request {f}={json.dumps(v)}", P, W, "/v0/spend", {"request": dict(good, **{f: v})})
        for f in ("sigs", "expires", "preimages", "proofs"):
            r.send(f"spend unlock without {f}", P, W, "/v0/spend",
                   {"request": dict(good, unlock={k: v for k, v in good["unlock"].items() if k != f})})
        # Specific refusals, before anything is bound.
        r.send("spend expired", P, W, "/v0/spend", {"request": self.req(T1, s0, p0, exp=int(time.time()) - 5)})
        r.send("spend wrong signer", P, W, "/v0/spend", {"request": self.req(T1, s0, p0, signer=self.wkeys[0])})
        r.send("spend other home", P, W, "/v0/spend", {"request": dict(good, home="ab" * 32)})
        r.send("spend sigil not in header", P, W, "/v0/spend", {"request": self.req(self.hdr([("cd" * 32, 0)], "1"), s0, p0)})
        r.send("spend duplicate input", P, W, "/v0/spend", {"request": self.req(self.hdr([(s0, 0), (s0, 0)], "1"), s0, p0)})
        r.send("spend gen 16 (cap)", P, W, "/v0/spend", {"request": self.req(self.hdr([(s0, 16)], "1"), s0, p0)}, expect=403)
        r.send("spend negative gen", P, W, "/v0/spend", {"request": self.req(self.hdr([(s0, -1)], "1"), s0, p0)})
        big, sbig = self.parcel("e" * 33_000)
        r.send("spend authorisation over 32 KiB", P, W, "/v0/spend", {"request": self.req(self.hdr([(sbig, 0)], "1"), sbig, big)},
               expect=403)
        r.send("status of the oversized sigil", P, W, "/v0/status", {"sigil": sbig})
        r.send("spend with a stamp field on an unstamped witness", P, W, "/v0/spend", {"request": dict(good, stamp={"x": 1})})
        tl = locks.all_of(locks.sig(self.owner.pk), locks.after(int(time.time()) + 3600))
        ptl, stl = self.parcel("ab" * 16, lock=tl)
        r.send("spend time lock not yet", P, W, "/v0/spend", {"request": self.req(self.hdr([(stl, 0)], "1"), stl, ptl)})
        # Valid votes, a repeat, a conflict, STATUS.
        r.send("spend valid", P, W, "/v0/spend", {"request": good}, expect=200)
        r.send("spend repeat", P, W, "/v0/spend", {"request": good}, expect=200)
        T2 = self.hdr([(s0, 0)], "2")
        r.send("spend conflicting", P, W, "/v0/spend", {"request": self.req(T2, s0, p0)}, expect=409)
        r.send("status bound", P, W, "/v0/status", {"sigil": s0}, expect=200)
        r.send("status unknown", P, W, "/v0/status", {"sigil": "00" * 32}, expect=200)
        r.send("status non-hex", P, W, "/v0/status", {"sigil": "x"})
        r.send("status extra fields", P, W, "/v0/status", {"sigil": s0, "more": [1, 2]})
        # STATUS with evidence (SPEC 5.3): the stored authorisation, none at another generation, bad gens.
        r.send("status with gen, bound", P, W, "/v0/status", {"sigil": s0, "gen": 0}, expect=200)
        r.send("status with gen, other generation", P, W, "/v0/status", {"sigil": s0, "gen": 1}, expect=200)
        r.send("status with gen, unknown", P, W, "/v0/status", {"sigil": "00" * 32, "gen": 0}, expect=200)
        r.send("status with null gen", P, W, "/v0/status", {"sigil": s0, "gen": None}, expect=200)
        for bad in (-1, 1 << 62, "0", True, 1.5, [0], {"g": 0}, 2 ** 70):
            r.send(f"status with gen {bad!r:.12}", P, W, "/v0/status", {"sigil": s0, "gen": bad}, expect=400)
        r.send("status with gen, non-hex sigil", P, W, "/v0/status", {"sigil": "x", "gen": 0})
        # --- RELEASE: a swap whose other input was sealed elsewhere (a valid death proof).
        pa, sa = self.parcel("01" * 16)
        px, sx = self.parcel("02" * 16)
        Tb = self.hdr([(sa, 0), (sx, 0)], "3")       # the dead swap, voted for by this witness
        Ty = self.hdr([(sx, 0)], "4")                # x sealed by Ty instead
        r.send("spend swap input", P, W, "/v0/spend", {"request": self.req(Tb, sa, pa)}, expect=200)
        seal_y = self.seal(self.wkeys[:3], cid, sx, 0, model.transition_id(Ty))
        tgt = {"home": px["home"], "lock": px["lock"], "salt": px["salt"]}
        dp = {"kind": "seal", "sigil": sx, "gen": 0, "parcel": tgt, "seal": seal_y}
        r.send("release bogus proof", P, W, "/v0/release", {"sigil": sa, "proof": {}})
        r.send("release proof of wrong kind", P, W, "/v0/release", {"sigil": sa, "proof": dict(dp, kind="nope")})
        r.send("release proof with a short seal", P, W, "/v0/release",
               {"sigil": sa, "proof": dict(dp, seal=self.seal(self.wkeys[:2], cid, sx, 0, model.transition_id(Ty)))})
        r.send("release proof over 128 KiB", P, W, "/v0/release",
               {"sigil": sa, "proof": dict(dp, pad="x" * (130 * 1024))}, expect=403)
        r.send("release unbound sigil", P, W, "/v0/release", {"sigil": "00" * 32, "proof": dp})
        r.send("release valid", P, W, "/v0/release", {"sigil": sa, "proof": dp}, expect=200)
        r.send("release again", P, W, "/v0/release", {"sigil": sa, "proof": dp})
        r.send("status after release", P, W, "/v0/status", {"sigil": sa}, expect=200)
        r.send("status with gen after release (the released vote keeps its evidence)", P, W, "/v0/status",
               {"sigil": sa, "gen": 0}, expect=200)
        r.send("status with gen after release, current binding", P, W, "/v0/status", {"sigil": sa, "gen": 1}, expect=200)
        r.send("spend at gen 1 after release", P, W, "/v0/spend",
               {"request": self.req(self.hdr([(sa, 1)], "5"), sa, pa)}, expect=200)
        # --- SETTLE (SPEC 5.7): a binding sealed by three members, then settled.
        pz, sz = self.parcel("05" * 16)
        Tz = self.hdr([(sz, 0)], "8")
        tz = model.transition_id(Tz)
        r.send("spend to be settled", P, W, "/v0/spend", {"request": self.req(Tz, sz, pz)}, expect=200)
        tgz = {"home": pz["home"], "lock": pz["lock"], "salt": pz["salt"]}
        seal_z = self.seal(self.wkeys[:3], cid, sz, 0, tz)
        cert = {"header": Tz, "inputs": [{"parcel": tgz, "seal": seal_z}]}
        for name, bad in (("short seal", dict(cert, inputs=[{"parcel": tgz, "seal": self.seal(self.wkeys[:2], cid, sz, 0, tz)}])),
                          ("seal of another tid", dict(cert, inputs=[{"parcel": tgz, "seal": seal_y}])),
                          ("wrong parcel", dict(cert, inputs=[{"parcel": tgt, "seal": seal_z}])),
                          ("no inputs", dict(cert, inputs=[])), ("inputs not a list", dict(cert, inputs=5)),
                          ("header without inputs", dict(cert, header={"body": "x"})),
                          ("partial (one of two inputs)", {"header": Tb, "inputs": [{"parcel": tgt, "seal": seal_y}]}),
                          ("bool generation", dict(cert, inputs=[{"parcel": tgz, "seal": dict(seal_z, gen=False)}])),
                          ("over 512 KiB", dict(cert, pad="x" * (520 * 1024)))):
            r.send(f"settle {name}", P, W, "/v0/settle", {"settlement": bad})
        r.send("settle valid", P, W, "/v0/settle", {"settlement": cert}, expect=200)
        r.send("settle again", P, W, "/v0/settle", {"settlement": cert}, expect=200)
        r.send("spend settled: the vote it holds", P, W, "/v0/spend", {"request": self.req(Tz, sz, pz)}, expect=200)
        r.send("spend settled: another tid", P, W, "/v0/spend", {"request": self.req(self.hdr([(sz, 1)], "9"), sz, pz)},
               expect=409)
        r.send("release settled", P, W, "/v0/release", {"sigil": sz, "proof": dp}, expect=403)
        r.send("status settled", P, W, "/v0/status", {"sigil": sz}, expect=200)
        r.send("status settled with gen", P, W, "/v0/status", {"sigil": sz, "gen": 0}, expect=200)
        r.send("settled list", P, W, "/v0/settled", {}, headers=tok, expect=200)
        r.send("standby settled list", SB, S, "/v0/settled", {}, headers=tok, expect=200)
        # --- HANDOVER_SIZE: the size of what FREEZE or SUCCEED would hand over, byte for byte alike.
        for t, role in ((P, W), (SB, S)):
            for name, body in (("no checkpoint", {}), ("empty checkpoint", {"checkpoint": []}),
                               ("a checkpoint", {"checkpoint": [[sz, 0, tz], [5], [], 7]}),
                               ("checkpoint not a list", {"checkpoint": {"a": 1}})):
                r.send(f"{role} handover_size {name}", t, role, "/v0/handover_size", body, headers=tok)
        # --- HEARTBEAT
        for ch, name in (("hello", "valid"), ("", "empty"), ("c" * 128, "128 chars"), ("c" * 129, "129 chars"),
                         ("é", "non-ascii")):
            r.send(f"heartbeat {name}", P, W, "/v0/heartbeat", {"challenge": ch})
        # --- STAMPS
        r.send("sell_stamp unstamped", P, W, "/v0/sell_stamp", {"blinded": "abcd"}, headers=tok)
        # No token, a wrong one and the scoped one: 403 before the body is read, except the scoped token
        # which signs; and the scoped token opens no other operator call.
        stok = {"Authorization": f"Bearer {self.stamp_token}"}
        r.send("sell_stamp no token", ST, W, "/v0/sell_stamp", {"blinded": "abcd"}, expect=403)
        r.send("sell_stamp wrong token", ST, W, "/v0/sell_stamp", {"blinded": "abcd"},
               headers={"Authorization": "Bearer nope"}, expect=403)
        r.send("sell_stamp stamp token", ST, W, "/v0/sell_stamp", {"blinded": "abcd"}, headers=stok, expect=200)
        r.send("sell_stamp huge body", ST, W, "/v0/sell_stamp", raw=b'{"pad": "' + b"x" * (2 * MIB) + b'"}',
               headers=tok, expect=400)
        for path in ("/v0/freeze", "/v0/adopt", "/v0/settled"):
            r.send(f"stamp token on {path}", ST, W, path, {}, headers=stok, expect=403)
        for b, name in (("abcd", "valid"), ("0", "zero"), (format(self.mint_pub["n"] + 1, "x"), "over n"),
                        ("zz", "not hex"), ("-1", "negative"), ("0x10", "0x prefix"),
                        ("+10", "plus sign"), (" 10", "whitespace"), ("1_0", "underscore")):
            r.send(f"sell_stamp {name}", ST, W, "/v0/sell_stamp", {"blinded": b}, headers=tok)
        p1, s1 = self.parcel("03" * 16)
        r.send("stamped spend without stamp", ST, W, "/v0/spend", {"request": self.req(self.hdr([(s1, 0)], "6"), s1, p1)})
        r.send("stamped spend junk stamp", ST, W, "/v0/spend",
               {"request": dict(self.req(self.hdr([(s1, 0)], "6"), s1, p1), stamp={"serial": "00", "sig": "01"})})
        from sigil.stamps import buy_stamp
        st = buy_stamp(self.mint_pub, lambda blinded: int(http(ST[1].url, "/v0/sell_stamp",
                                                               {"blinded": format(blinded, "x")}, headers=tok)[1]["ok"], 16))
        stamped_req = dict(self.req(self.hdr([(s1, 0)], "6"), s1, p1), stamp=st)
        r.send("stamped spend valid", ST, W, "/v0/spend", {"request": stamped_req}, expect=200)
        r.send("stamped spend stamp reused", ST, W, "/v0/spend", {"request": stamped_req}, expect=403)
        # --- GOSSIP: proofs, chains, forks, caps
        kp0 = self.wkeys[0]
        proof = {"a": self.vote(kp0, cid, "11" * 32, 0, "aa" * 32), "b": self.vote(kp0, cid, "11" * 32, 0, "bb" * 32)}
        forged = {"a": proof["a"], "b": dict(proof["b"], sig=proof["a"]["sig"])}
        r.send("gossip forged proof and junk", P, W, "/v0/gossip", {"proofs": [forged, proof["a"], 5]})
        r.send("gossip proof by an unknown key", P, W, "/v0/gossip",
               {"proofs": [{"a": self.vote(self.owner, cid, "11" * 32, 0, "aa" * 32),
                            "b": self.vote(self.owner, cid, "11" * 32, 0, "bb" * 32)}]})
        r.send("gossip valid proof", P, W, "/v0/gossip", {"proofs": [proof]}, expect=200)
        r.send("gossip same proof again", P, W, "/v0/gossip", {"proofs": [proof]}, expect=200)
        r.send("gossip 65 proofs (cap)", P, W, "/v0/gossip", {"proofs": [proof] * 65}, expect=400)
        r.send("gossip 17 forks (cap)", P, W, "/v0/gossip", {"forks": [{}] * 17}, expect=400)
        r.send("gossip 16 junk forks", P, W, "/v0/gossip", {"forks": [{}] * 16})
        many = {constellation_id(b): [{"body": b, "sigs": {}}]
                for b in ({"name": f"c{i}", "version": 0, "witnesses": ["ab" * 32], "prev": None} for i in range(65))}
        r.send("gossip 65 chains (cap)", P, W, "/v0/gossip", {"charters": many}, expect=400)
        r.send("gossip 64 chains", P, W, "/v0/gossip", {"charters": dict(list(many.items())[:64])}, expect=200)
        for n in (MAX_WITNESSES + 1, MAX_WITNESSES):
            b = {"name": f"big{n}", "version": 0, "witnesses": [f"{i:064x}" for i in range(n)], "prev": None}
            r.send(f"gossip charter of {n} witnesses", P, W, "/v0/gossip",
                   {"charters": {constellation_id(b): [{"body": b, "sigs": {}}]}}, expect=200)
        long_chain = [{"body": {"name": "l", "version": 0, "witnesses": ["ab" * 32], "prev": None}, "sigs": {}}] * 1025
        r.send("gossip chain of 1025 versions (cap)", P, W, "/v0/gossip", {"charters": {"ab" * 32: long_chain}}, expect=400)
        cur = load_json(self.reg)[cid][0]["body"]
        v1 = charter_body(cur["name"], 1, [k.pk for k in self.wkeys[:3]] + [load_key(self.k4).pk], charter_hash(cur))
        v1b = charter_body(cur["name"], 1, [KeyPair.from_seed(bytes([i]) * 32).pk for i in range(4)], charter_hash(cur))
        chain0 = load_json(self.reg)[cid]
        a = {"body": v1, "sigs": {k.pk: sign_charter(k, v1) for k in self.wkeys[:3]}}
        b = {"body": v1b, "sigs": {k.pk: sign_charter(k, v1b) for k in self.wkeys[1:]}}
        r.send("gossip rotation v1", P, W, "/v0/gossip", {"charters": {cid: chain0 + [a]}}, expect=200)
        r.send("gossip conflicting v1 (fork)", P, W, "/v0/gossip", {"charters": {cid: chain0 + [b]}}, expect=200)
        r.send("gossip unsigned v1", P, W, "/v0/gossip", {"charters": {cid: chain0 + [{"body": v1, "sigs": {}}]}})
        r.send("charters after gossip", P, W, "/v0/charters")
        r.send("proofs after gossip", P, W, "/v0/proofs")
        # --- release certificates
        pc, sc = self.parcel("06" * 16)
        self.release_cases(P, W, cid, self.wkeys, (), s0, dict(good, version=0), pc, sc)
        # --- FREEZE (last for the plain twins: irreversible)
        bad_prev = charter_body(cur["name"], 1, ["aa" * 32], "00" * 32)
        r.send("freeze wrong predecessor", P, W, "/v0/freeze", {"charter": bad_prev}, headers=tok)
        r.send("freeze valid", P, W, "/v0/freeze", {"charter": v1}, headers=tok, expect=200)
        r.send("freeze same again", P, W, "/v0/freeze", {"charter": v1}, headers=tok, expect=200)
        r.send("freeze other successor", P, W, "/v0/freeze", {"charter": v1b}, headers=tok, expect=403)
        r.send("info frozen", P, W, "/v0/info")
        r.send("spend when frozen", P, W, "/v0/spend", {"request": good})
        r.send("release when frozen", P, W, "/v0/release", {"sigil": sa, "proof": dp})
        r.send("heartbeat when frozen", P, W, "/v0/heartbeat", {"challenge": "x"})
        r.send("adopt on a joined witness", P, W, "/v0/adopt", {"constellation": cid, "version": 1, "snapshots": []},
               headers=tok)
        # --- ADOPT on a pair of fresh twins started with --adopt (key of v1's member 3)
        AD = self.twin("adopt", self.k4, ["--adopt"])
        for dmn in AD:
            dmn.start()
            self.addCleanup(dmn.stop)
        r.send("adopt info", AD, W, "/v0/info")
        r.send("adopt unknown version", AD, W, "/v0/adopt", {"constellation": cid, "version": 1, "snapshots": []}, headers=tok)
        r.send("adopt spend before adopt", AD, W, "/v0/spend", {"request": good})
        # A witness that has not joined answers no STATUS (it would read as "unbound" from a member).
        r.send("adopt status before adopt", AD, W, "/v0/status", {"sigil": good["sigil"]}, expect=403)
        r.send("adopt learns v1", AD, W, "/v0/gossip", {"charters": {cid: chain0 + [a]}}, expect=200)
        r.send("adopt version 0", AD, W, "/v0/adopt", {"constellation": cid, "version": 0, "snapshots": []}, headers=tok)
        r.send("adopt snapshots not a list", AD, W, "/v0/adopt", {"constellation": cid, "version": 1, "snapshots": {}}, headers=tok)
        snap = (http(P[1].url, "/v0/freeze", {"charter": v1}, headers=tok)[1].get("ok") or {}).get("snapshot", {})
        r.send("adopt valid (with junk)", AD, W, "/v0/adopt",
               {"constellation": cid, "version": 1, "snapshots": [snap, 5, {"x": 3}, {s0: [7]}]}, headers=tok, expect=200)
        r.send("adopt retried", AD, W, "/v0/adopt", {"constellation": cid, "version": 1, "snapshots": []}, headers=tok, expect=200)
        r.send("adopt other version", AD, W, "/v0/adopt", {"constellation": cid, "version": 2, "snapshots": []}, headers=tok)
        self.paging_cases(r, tok, P, snap, v1, s0)
        r.send("adopt inherited status", AD, W, "/v0/status", {"sigil": s0})
        r.send("adopt inherited status with gen (the evidence travelled)", AD, W, "/v0/status", {"sigil": s0, "gen": 0})
        r.send("adopt conflicting spend", AD, W, "/v0/spend", {"request": self.req(T2, s0, p0)}, expect=409)
        # --- STANDBY calls
        hc = self.s["cid"]
        ph, sh = self.parcel("04" * 16, cid=hc)
        mreq = dict(self.req(self.hdr([(sh, 0)], "7"), sh, ph), version=0)
        r.send("mirror without version", SB, S, "/v0/mirror", {"request": {k: v for k, v in mreq.items() if k != "version"}})
        r.send("mirror wrong version", SB, S, "/v0/mirror", {"request": dict(mreq, version=1)})
        r.send("mirror version bool", SB, S, "/v0/mirror", {"request": dict(mreq, version=False)})
        for f in ("sigil", "header", "home", "lock", "salt", "unlock"):
            r.send(f"mirror without {f}", SB, S, "/v0/mirror", {"request": {k: v for k, v in mreq.items() if k != f}})
        r.send("mirror valid", SB, S, "/v0/mirror", {"request": mreq}, expect=200)
        r.send("mirror repeat", SB, S, "/v0/mirror", {"request": mreq}, expect=200)
        for i in range(2, 6):   # transitions 2..5 of (sh, 0): the fifth is refused
            r.send(f"mirror transition {i} at one generation", SB, S, "/v0/mirror",
                   {"request": dict(self.req(self.hdr([(sh, 0)], str(i + 7)), sh, ph), version=0)})
        r.send("mirror gen 16", SB, S, "/v0/mirror", {"request": dict(self.req(self.hdr([(sh, 16)], "7"), sh, ph), version=0)})
        hb, shb = self.parcel("e" * 33_000, cid=hc)
        r.send("mirror over 32 KiB", SB, S, "/v0/mirror", {"request": dict(self.req(self.hdr([(shb, 0)], "7"), shb, hb), version=0)})
        r.send("mirror expired", SB, S, "/v0/mirror",
               {"request": dict(self.req(self.hdr([(sh, 0)], "e"), sh, ph, exp=int(time.time()) - 5), version=0)})
        # note_release: a binding it holds, released by a seal of the sibling input.
        pq, sq = self.parcel("05" * 16, cid=hc)
        Tsw = self.hdr([(sh, 0), (sq, 0)], "7")
        r.send("mirror swap", SB, S, "/v0/mirror", {"request": dict(self.req(Tsw, sh, ph), version=0)})
        Tq = self.hdr([(sq, 0)], "f")
        dpq = {"kind": "seal", "sigil": sq, "gen": 0, "parcel": {"home": hc, "lock": pq["lock"], "salt": pq["salt"]},
               "seal": self.seal(self.skeys[:3], hc, sq, 0, model.transition_id(Tq))}
        entry = {"kind": "release", "gen": 0, "tid": model.transition_id(Tsw), "header": Tsw, "proof": dpq}
        r.send("note_release junk entry", SB, S, "/v0/note_release", {"sigil": sh, "entry": {"kind": "release"}})
        r.send("note_release proof over 128 KiB", SB, S, "/v0/note_release",
               {"sigil": sh, "entry": dict(entry, proof=dict(dpq, pad="x" * (130 * 1024)))})
        r.send("note_release unknown binding", SB, S, "/v0/note_release", {"sigil": "00" * 32, "entry": entry})
        r.send("note_release valid", SB, S, "/v0/note_release", {"sigil": sh, "entry": entry})
        r.send("note_release again", SB, S, "/v0/note_release", {"sigil": sh, "entry": entry})
        # status: the bindings of a sigil in the mirror log (several transitions at gen 0), none, junk.
        r.send("standby status mirrored", SB, S, "/v0/status", {"sigil": sh}, expect=200)
        r.send("standby status unknown", SB, S, "/v0/status", {"sigil": "00" * 32}, expect=200)
        # SPEC §5.3: with gen the member also returns the authorisation behind each binding at that generation.
        r.send("standby status with gen, mirrored", SB, S, "/v0/status", {"sigil": sh, "gen": 0}, expect=200)
        r.send("standby status with gen, other generation", SB, S, "/v0/status", {"sigil": sh, "gen": 1}, expect=200)
        r.send("standby status with gen, unknown", SB, S, "/v0/status", {"sigil": "00" * 32, "gen": 0}, expect=200)
        r.send("standby status with null gen", SB, S, "/v0/status", {"sigil": sh, "gen": None}, expect=200)
        for bad in (-1, 1 << 62, "0", True, 1.5, [0]):
            r.send(f"standby status with gen {bad!r:.12}", SB, S, "/v0/status", {"sigil": sh, "gen": bad}, expect=400)
        for v in TYPE_FUZZ:
            r.send(f"standby status sigil {v!r:.20}", SB, S, "/v0/status", {"sigil": v})
        pc, sc = self.parcel("07" * 16, cid=hc)
        self.release_cases(SB, S, hc, self.skeys, self.ckeys, sh, mreq, pc, sc)
        # probe: no URLs, a dead URL, the heir witnesses (alive).
        r.send("probe no urls", SB, S, "/v0/probe", {"urls": []}, headers=tok, expect=200)
        r.send("probe urls not strings", SB, S, "/v0/probe", {"urls": [5]}, headers=tok)
        r.send("probe dead url", SB, S, "/v0/probe", {"urls": ["http://127.0.0.1:9"]}, headers=tok, expect=200)
        r.send("probe default members", SB, S, "/v0/probe", {}, headers=tok, expect=200)
        # succeed: a malformed charter, a non-successor, a live version (refused), cooperative (signed).
        hcur = load_json(self.s["registry"])[hc][0]["body"]
        nxt = charter_body(hcur["name"], 1, [k.pk for k in self.skeys], charter_hash(hcur))
        r.send("succeed malformed charter", SB, S, "/v0/succeed", {"charter": {"x": 1}}, headers=tok)
        r.send("succeed wrong predecessor", SB, S, "/v0/succeed", {"charter": dict(nxt, prev="00" * 32)}, headers=tok)
        r.send("succeed alive without sigs", SB, S, "/v0/succeed", {"charter": nxt}, headers=tok)
        r.send("succeed sigs not an object", SB, S, "/v0/succeed", {"charter": nxt, "sigs": [1]}, headers=tok)
        r.send("succeed too few sigs", SB, S, "/v0/succeed",
               {"charter": nxt, "sigs": {k.pk: sign_charter(k, nxt) for k in self.skeys[:2]}}, headers=tok)
        sigs = {k.pk: sign_charter(k, nxt) for k in self.skeys[:3]}
        r.send("succeed cooperative", SB, S, "/v0/succeed", {"charter": nxt, "sigs": sigs}, headers=tok, expect=200)
        r.send("succeed same again", SB, S, "/v0/succeed", {"charter": nxt, "sigs": sigs}, headers=tok, expect=200)
        other = charter_body(hcur["name"], 1, [k.pk for k in self.ckeys], charter_hash(hcur))
        r.send("succeed other successor", SB, S, "/v0/succeed",
               {"charter": other, "sigs": {k.pk: sign_charter(k, other) for k in self.skeys[:3]}}, headers=tok, expect=403)
        r.send("standby info fenced", SB, S, "/v0/info")
        r.send("mirror when fenced", SB, S, "/v0/mirror", {"request": mreq}, expect=403)
        r.send("standby entry when standing by", SB, S, "/v0/standby",
               {"constellation": hc, "version": 1, "snapshots": []}, headers=tok)
        # --- the heir witnesses: a vote needs mirror acks
        r.send("heir spend without acks", self.heirw, W, "/v0/spend", {"request": self.req(self.hdr([(sh, 0)], "7"), sh, ph)})
        r.send("heir spend junk acks", self.heirw, W, "/v0/spend",
               {"request": dict(self.req(self.hdr([(sh, 0)], "7"), sh, ph), mirror=[{"x": 1}, 5])})
        r.send("heir spend acks not a list", self.heirw, W, "/v0/spend",
               {"request": dict(self.req(self.hdr([(sh, 0)], "7"), sh, ph), mirror={"x": 1})})
        # --- coverage: every WIRE.md endpoint got cases
        listed = wire_endpoints()
        self.assertGreaterEqual(len(listed), 17, listed)
        missing = sorted(set(listed) - r.covered)
        self.assertEqual(missing, [], f"WIRE.md endpoints without a generated case: {missing}")

    def test_rate_limit_matches(self):
        """429 with the same body and a Retry-After header, after the same burst, on both twins."""
        L = self.limited
        for d in L:
            codes, last = [], None
            for _ in range(6):
                code, body, hdrs = http(d.url, "/v0/status", {"sigil": "00" * 32})
                codes.append(code)
                if code == 429:
                    last = (body, int(hdrs.get("retry-after", "0")) >= 1)
            self.assertEqual(codes[:3], [200, 200, 200], (d.kind, codes))
            self.assertGreaterEqual(codes.count(429), 2, (d.kind, codes))
            self.assertEqual(last, ({"error": "rejected", "message": "rate limited", "vote": None}, True), d.kind)
            # Operator calls are never limited: the token decides.
            code, body, _ = http(d.url, "/v0/freeze", {})
            self.assertEqual((code, body["message"]), (403, "bad admin token"), d.kind)
            # GET endpoints are charged too.
            self.assertEqual(http(d.url, "/v0/info")[0], 429, d.kind)

    def test_json_parsers_agree_on_malformed_and_edge_texts(self):
        d = self.plain
        sigil = b'"' + b"0" * 64 + b'"'

        def both(raw):
            answers = [http(x.url, "/v0/status", raw=raw, method="POST")[:2] for x in d]
            return [(code, (body or {}).get("error")) for code, body in answers]

        wrong = []
        for text, accepted in [(t, True) for t in JSON_ACCEPTED] + [(t, False) for t in JSON_REFUSED]:
            # As a field the endpoint ignores: 200 exactly when the whole body was accepted.
            rust, py = both(b'{"sigil":' + sigil + b',"pad":' + text + b"}")
            if rust != py or (rust[0] == 200) != accepted or rust[0] not in (200, 400):
                wrong.append((text[:60], "field", {"rust": rust, "python": py, "accept": accepted}))
            # As the whole body, which is rarely a valid request: the same refusal.
            rust, py = both(text)
            if rust != py:
                wrong.append((text[:60], "body", {"rust": rust, "python": py}))
        self.assertEqual(wrong, [])

        # A byte-order mark, or UTF-16: json.loads alone would read these; both daemons want plain
        # UTF-8 (docs/WIRE.md "Canonical forms").
        request = '{"sigil":"' + "0" * 64 + '"}'
        for raw in (b"\xef\xbb\xbf" + request.encode(), request.encode("utf-16"), request.encode("utf-16-le")):
            rust, py = both(raw)
            self.assertEqual((rust, py), ((400, "bad_request"), (400, "bad_request")), raw[:12])

    def report(self):
        r = self.rec
        if getattr(self, "_reported", False):
            return
        self._reported = True
        lines = [f"{r.cases} cases sent to each twin; {len(r.diffs)} differences, {len(r.soft)} known, "
                 f"{len(r.messages)} bad_request messages worded differently"]
        for d in r.diffs:
            lines.append("  " + json.dumps(d, default=str)[:600])
        for s in r.soft:
            lines.append("  (known) " + json.dumps(s, default=str)[:300])
        out = os.environ.get("SIGIL_WIRE_OUT")
        if out:
            with open(out, "w") as f:
                json.dump({"cases": r.cases, "diffs": r.diffs, "known": r.soft, "bad_request_messages": r.messages}, f, indent=1, default=str)
        self.assertEqual(r.diffs, [], "\n".join(lines))


if __name__ == "__main__":
    unittest.main()
