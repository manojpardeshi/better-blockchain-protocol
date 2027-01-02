"""Canonical forms: both witnesses accept and refuse the same spellings (docs/WIRE.md "Canonical forms").

One corpus of edge inputs (hex with blanks, other case or a prefix; numbers as floats, booleans or
strings; identifiers spelled twice; JSON that one parser read more leniently) goes to a Rust and a
Python process holding the same key, in the same order (the twins of ``test_wire_compat``). Every case
states the status both must answer, and both must give the same error kind and result. A seeded random
run does the same with random respellings of one valid request.

A case's signatures are made over the value as it is sent, so that what is refused is the spelling and
not a signature that no longer matches.
"""

import copy
import json
import os
import random
import shutil
import socket
import time
import unittest

from sigil import locks, model
from sigil.charter import charter_body, constellation_id
from sigil.crypto import KeyPair
from sigil.encoding import hash_preimage
from sigil.stamps import blind, unblind
from sigil.witnessd import load_key, load_mint

from tests.integration.compat_harness import (Daemon, make_tmpdir, new_constellation, requires_rust, wait_http,
                                              write_token)
from tests.integration.test_wire_compat import Recorder

SEED = 20260727
FUZZ_CASES = 250


def spellings(hex_text: str) -> dict:
    """Other spellings of the lowercase hex string ``hex_text`` that some decoder might read as the same bytes."""
    h = hex_text
    out = {"leading blank": " " + h, "trailing blank": h + " ", "inner blank": h[:2] + " " + h[2:],
           "tab": h[:2] + "\t" + h[2:], "newline": h + "\n", "0x prefix": "0x" + h, "odd length": h[:-1],
           "one byte long": h + "00", "empty": "", "underscore": h[:2] + "_" + h[2:], "non-hex": "g" + h[1:],
           "fullwidth digit": "\uff11" + h[1:], "nul": h + "\x00"}
    if h.upper() != h:
        out["upper case"] = h.upper()
        out["one upper"] = h.replace(next(c for c in h if c in "abcdef"), next(c for c in h if c in "abcdef").upper(), 1)
    return out


@requires_rust
class WireStrictTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = cls.dir = make_tmpdir(cls, "strict")
        cls.token, cls.token_file = write_token(d)
        c = cls.c = new_constellation(d, "twin", 4)
        cls.cid, cls.reg = c["cid"], c["registry"]
        cls.wkeys = [load_key(k) for k in c["keys"]]
        logs = os.path.join(d, "logs")
        os.makedirs(logs)

        def twin(name, key, extra=(), role="witness", cid=None, registry=None):
            return tuple(Daemon(kind, key, registry or cls.reg, cid or cls.cid, os.path.join(d, f"{name}-{kind}.{ext}"),
                                os.path.join(logs, f"{name}-{kind}.log"), role=role,
                                args=["--admin-token", cls.token_file, *extra])
                         for kind, ext in (("rust", "redb"), ("python", "db")))

        mint = load_mint(os.path.join(d, "stamped-python.db.stamps.json"))
        shutil.copy(os.path.join(d, "stamped-python.db.stamps.json"), os.path.join(d, "stamped-rust.redb.stamps.json"))
        cls.mint = mint
        cls.plain = twin("plain", c["keys"][0])
        cls.stamped = twin("stamped", c["keys"][1], ["--stamps"])
        s = cls.s = new_constellation(d, "heir", 4, committee=4, dead_man=3600)
        cls.skeys = [load_key(k) for k in s["keys"]]
        cls.ckeys = [load_key(k) for k in s["committee"]]
        cls.standby = twin("standby", s["committee"][0], role="standby", cid=s["cid"], registry=s["registry"])
        for t in (cls.plain, cls.stamped, cls.standby):
            for dmn in t:
                dmn.start(wait=False)
                cls.addClassCleanup(dmn.stop)
        for t in (cls.plain, cls.stamped, cls.standby):
            for dmn in t:
                wait_http(dmn.url, proc=dmn.proc, log=dmn.log)
        cls.owner = KeyPair.from_seed(b"\x07" * 32)

    def setUp(self):
        self.rec = Recorder()
        self.salts = 0

    def tearDown(self):
        report = [f"{d[0]}: {d[1:]!r}"[:400] for d in self.rec.diffs]
        self.assertFalse(report, f"{len(report)} difference(s) in {self.rec.cases} cases:\n" + "\n".join(report))

    # ------------------------------------------------------------ builders

    def parcel(self, lock=None, cid=None):
        self.salts += 1
        p = model.parcel(cid or self.cid, "x", 1, lock or locks.sig(self.owner.pk), f"{self.id()}/{self.salts}")
        return p, model.sigil_of(p)

    def req(self, lock=None, *, exp=None, gen=0, header=None, preimages=None, signers=None, cid=None, extra=()):
        """A SPEND request on a fresh sigil; ``signers`` maps the key a signature is filed under to its signer."""
        p, s = self.parcel(lock, cid)
        exp = int(time.time()) + 600 if exp is None else exp
        h = header(s) if header else {"inputs": [[s, gen]], "body": "1" * 64}
        msg = model.unlock_message(s, model.transition_id(h), exp)
        signers = {self.owner.pk: self.owner} if signers is None else signers
        u = {"sigs": {pk: kp.sign("unlock", msg) for pk, kp in signers.items()}, "preimages": preimages or {},
             "equivocations": list(extra), "expires": exp}
        return {"sigil": s, "header": h, "home": p["home"], "lock": p["lock"], "salt": p["salt"], "unlock": u}

    def vote(self, kp, cid, sigil, gen, tid, version=0, at=1_700_000_000):
        v = {"constellation": cid, "version": version, "witness": kp.pk, "sigil": sigil, "gen": gen, "tid": tid,
             "time": at}
        v["sig"] = kp.sign("vote", model.vote_payload(v))
        return v

    def seal(self, keys, cid, sigil, gen, tid, **kw):
        return model.seal_from_votes([self.vote(k, cid, sigil, gen, tid, **kw) for k in keys])

    def both(self, name, twins, path, body=None, expect=None, role="witness", **kw):
        return self.rec.send(name, twins, role, path, body, expect=expect, **kw)

    def spend(self, name, req, expect, twins=None):
        return self.both(f"spend {name}", twins or self.plain, "/v0/spend", {"request": req}, expect)

    # ------------------------------------------------------------ hex

    def test_signature_key_and_preimage_spellings(self):
        good = self.req()
        self.spend("canonical", good, 200)
        sig = good["unlock"]["sigs"][self.owner.pk]
        for name in spellings(sig):
            r = self.req()
            r["unlock"]["sigs"][self.owner.pk] = spellings(r["unlock"]["sigs"][self.owner.pk])[name]
            self.spend(f"signature {name}", r, 403)
        for name, pk in spellings(self.owner.pk).items():
            # The lock names the key so spelled, and the signature is filed under that spelling.
            self.spend(f"lock key {name}", self.req(locks.sig(pk), signers={pk: self.owner}), 403)
        # One key spelled twice must not count as two signers.
        up = self.owner.pk.upper()
        self.spend("one key twice in multi", self.req(locks.multi(2, [self.owner.pk, up]),
                                                      signers={self.owner.pk: self.owner, up: self.owner}), 403)
        for pre in ("", "00", "ab" * 32):
            lock = locks.hashlock(hash_preimage(pre))
            self.spend(f"preimage {pre[:4]!r}", self.req(lock, preimages={lock["h"]: pre}, signers={}), 200)
        pre = "abcdef0123456789"
        lock = locks.hashlock(hash_preimage(pre))
        for name, p in {**spellings(pre), "number": 5, "null": None}.items():
            if name in ("odd length", "empty", "one byte long"):   # other bytes, not another spelling
                continue
            self.spend(f"preimage {name}", self.req(lock, preimages={lock["h"]: p}, signers={}), 403)
        self.spend("preimage canonical", self.req(lock, preimages={lock["h"]: pre}, signers={}), 200)

    def test_sigil_and_stamp_spellings(self):
        for name, s in spellings(self.req()["sigil"]).items():
            r = self.req()
            r["sigil"] = spellings(r["sigil"])[name]
            self.spend(f"sigil {name}", r, 403)
        ST = self.stamped
        pub = self.mint.public
        # Blinded values: plain lowercase hex with no leading zeros, in range.
        auth = {"Authorization": f"Bearer {self.token}"}
        for name, b, code in (("canonical", "abcd", 200), ("upper", "ABCD", 400), ("leading zero", "0abcd", 400),
                              ("zero", "0", 400), ("double zero", "00", 400), ("empty", "", 400), ("blank", " 10", 400),
                              ("prefix", "0x10", 400), ("plus", "+10", 400), ("minus", "-1", 400),
                              ("underscore", "1_0", 400), ("number", 10, 400), ("arabic-indic", "\u0661", 400),
                              ("null", None, 400), ("huge", "f" * 5000, 400)):
            self.both(f"sell_stamp {name}", ST, "/v0/sell_stamp", {"blinded": b}, code, headers=auth)

        def stamp(serial):
            blinded, r = blind(pub, serial)
            return format(unblind(pub, self.mint.sign_blinded(blinded), r), "x")

        for name, spell in (("upper", str.upper), ("leading zero", lambda x: "0" + x), ("blank", lambda x: x + " "),
                            ("prefix", lambda x: "0x" + x), ("number", lambda x: 5)):
            serial = f"serial-{name}"
            self.spend(f"stamp {name}", dict(self.req(), stamp={"serial": serial, "sig": spell(stamp(serial))}), 403, ST)
        for serial in ("5", "[1]", "None"):   # a serial is a string; the FDH of its text must not serve another type
            sig = stamp(serial)
            self.spend(f"stamp serial not a string {serial}",
                       dict(self.req(), stamp={"serial": json.loads(serial) if serial != "None" else None, "sig": sig}),
                       403, ST)
            self.spend(f"stamp serial {serial!r}", dict(self.req(), stamp={"serial": serial, "sig": sig}), 200, ST)

    # ------------------------------------------------------------ integers

    def test_integers(self):
        now = int(time.time())
        for name, exp, code in (("float", float(now + 600), 403), ("bool", True, 403), ("string", str(now + 600), 403),
                                ("null", None, 403), ("negative", -1, 403), ("beyond u64", 2**70, 200),
                                ("beyond i64", 2**63, 200)):
            r = self.req(exp=exp if exp is not None else 0)
            if exp is None:
                r["unlock"]["expires"] = None
            self.spend(f"expires {name}", r, code)
        for name, gen in (("float", 0.0), ("bool", False), ("string", "0"), ("null", None), ("negative", -1),
                          ("2**62", 2**62), ("list", [0])):
            self.spend(f"gen {name}", self.req(gen=gen), 403)
        # Every input of a header is a [string, generation] pair, not only the one consumed here.
        for name, other in (("float gen", ["cd" * 32, 0.0]), ("bool gen", ["cd" * 32, False]),
                            ("negative gen", ["cd" * 32, -1]), ("string gen", ["cd" * 32, "0"]),
                            ("two-character string", "ab"), ("two-key object", {"a": 1, "b": 2}),
                            ("three", ["cd" * 32, 0, 0]), ("number as sigil", [5, 0])):
            self.spend(f"other input {name}",
                       self.req(header=lambda s, o=other: {"inputs": [[s, 0], o], "body": "1" * 64}), 403)
        for name, lock in (("after float", locks.after(1.0)), ("after bool", locks.after(True)),
                           ("after string", locks.after("1")), ("before float", {"op": "before", "t": 1e18}),
                           ("k float", {"op": "multi", "k": 1.0, "pks": [self.owner.pk]}),
                           ("k bool", {"op": "multi", "k": True, "pks": [self.owner.pk]})):
            self.spend(f"lock {name}", self.req(locks.all_of(locks.sig(self.owner.pk), lock)), 403)
        s0 = self.req()
        self.spend("to query", s0, 200)
        for name, gen, code in (("zero", 0, 200), ("minus zero", -0, 200), ("float", 0.0, 400), ("bool", False, 400),
                                ("string", "0", 400), ("exponent", 1e3, 400), ("2**62", 2**62, 400)):
            self.both(f"status gen {name}", self.plain, "/v0/status", {"sigil": s0["sigil"], "gen": gen}, code)
        for name, sigil in (("upper", s0["sigil"].upper()), ("blank", s0["sigil"] + " "), ("number", 5),
                            ("null", None)):
            self.both(f"status sigil {name}", self.plain, "/v0/status", {"sigil": sigil}, 200)
        for name, ch, code in (("128 two-byte", "\u00e9" * 128, 200), ("129", "\u00e9" * 129, 403),
                               ("128 astral", "\U0001f600" * 128, 200)):
            self.both(f"heartbeat {name}", self.plain, "/v0/heartbeat", {"challenge": ch}, code)

    def test_versions_and_operator_calls(self):
        auth = {"Authorization": f"Bearer {self.token}"}
        for name, v, code in (("int", 0, 200), ("float", 0.0, 403), ("bool", False, 403), ("string", "0", 403),
                              ("null", None, 403), ("minus zero float", -0.0, 403)):
            self.both(f"adopt again version {name}", self.plain, "/v0/adopt",
                      {"constellation": self.cid, "version": v, "snapshots": []}, code, headers=auth)
        S, scid = self.standby, self.s["cid"]
        for name, v in (("float", 0.0), ("bool", False), ("string", "0"), ("null", None)):
            self.both(f"standby version {name}", S, "/v0/standby",
                      {"constellation": scid, "version": v, "snapshots": []}, role="standby", headers=auth)
        for name, v, code in (("float", 0.0, 403), ("bool", False, 403), ("int", 0, 200)):
            r = dict(self.req(cid=scid), version=v)
            self.both(f"mirror version {name}", S, "/v0/mirror", {"request": r}, code, role="standby")
        past = int(time.time()) - 60
        for name, v, code in (("float", 0.0, 403), ("bool", False, 403), ("int", 0, 200)):
            r = dict(self.req(exp=past), version=v)
            self.both(f"unheld version {name}", self.plain, "/v0/unheld", {"request": r}, code)

    def test_paged_handover_forms(self):
        auth = {"Authorization": f"Bearer {self.token}"}
        cid = self.cid
        body = {"constellation": cid, "version": 0, "charter": "ab" * 32, "pages": ["cd" * 32], "bytes": 2}

        def call(name, path, body, code):
            self.both(f"paged {name}", self.plain, path, body, code, headers=auth)

        call("begin a joined version", "/v0/handover_begin", body, 200)
        for name, over, code in (("constellation upper", {"constellation": cid.upper()}, 400),
                                 ("constellation padded", {"constellation": " " + cid}, 400),
                                 ("version float", {"version": 0.0}, 400), ("version bool", {"version": False}, 400),
                                 ("another version", {"version": 1}, 403)):
            call(f"begin {name}", "/v0/handover_begin", dict(body, **over), code)
        for name, handover in spellings("ab" * 32).items():
            call(f"page handover {name}", "/v0/handover_page", {"handover": handover, "index": 0, "page": {}}, 403)
            call(f"commit handover {name}", "/v0/handover_commit", {"handover": handover}, 403)
            call(f"capture {name}", "/v0/snapshot_page", {"capture": handover, "index": 0}, 403)

    def test_certificates_seals_and_proofs(self):
        P, cid, keys = self.plain, self.cid, self.wkeys
        past = int(time.time()) - 60

        def cert(sigil, version=0, gen=0, expires=past, tid="7" * 64, spell=str):
            body = model.release_payload(cid, version, sigil, gen, tid, expires)
            return {"kind": "expired", "version": version, "gen": gen, "tid": tid, "expires": expires,
                    "sigs": {k.pk: spell(k.sign("unheld", body)) for k in keys}, "standby": {}}

        for name, kw in (("float version", {"version": 0.0}), ("bool gen", {"gen": False}),
                         ("float expires", {"expires": float(past)}), ("upper signatures", {"spell": str.upper}),
                         ("upper tid", {"tid": "AB" * 32}), ("short tid", {"tid": "7"})):
            sigil = self.parcel()[1]
            self.both(f"expire {name}", P, "/v0/expire", {"sigil": sigil, "certificate": cert(sigil, **kw)}, 403)
        sigil = self.parcel()[1].upper()
        self.both("expire upper sigil", P, "/v0/expire", {"sigil": sigil, "certificate": cert(sigil)}, 403)
        sigil = self.parcel()[1]
        self.both("expire canonical", P, "/v0/expire", {"sigil": sigil, "certificate": cert(sigil)}, 200)

        # Settlement: seals whose numbers are not integers, or whose votes are spelled oddly.
        r = self.req()
        self.spend("to settle", r, 200)
        sigil, tid = r["sigil"], model.transition_id(r["header"])
        parcel = {"home": r["home"], "lock": r["lock"], "salt": r["salt"]}
        good = self.seal(keys[:3], cid, sigil, 0, tid)
        for name, bad in (("float version", self.seal(keys[:3], cid, sigil, 0, tid, version=0.0)),
                          ("bool version", self.seal(keys[:3], cid, sigil, 0, tid, version=False)),
                          ("float gen", self.seal(keys[:3], cid, sigil, 0.0, tid)),
                          ("float time", self.seal(keys[:3], cid, sigil, 0, tid, at=1.5e9)),
                          ("string time", self.seal(keys[:3], cid, sigil, 0, tid, at="now")),
                          ("upper signatures", dict(good, votes=[dict(v, sig=v["sig"].upper()) for v in good["votes"]])),
                          ("extra key in an entry", dict(good, votes=[dict(v, note=1) for v in good["votes"]])),
                          ("a vote of a number", dict(good, votes=good["votes"] + [dict(good["votes"][0], witness=5)])),
                          ("entry not an object", dict(good, votes=good["votes"] + [5])),
                          ("votes an object", dict(good, votes={"a": good["votes"][0]}))):
            self.both(f"settle {name}", P, "/v0/settle",
                      {"settlement": {"header": r["header"], "inputs": [{"parcel": parcel, "seal": bad}]}}, 403)

        # Death proofs: a swap voted here whose other input was sealed elsewhere.
        px, sx = self.parcel()
        swap = self.req(header=lambda s: {"inputs": [[s, 0], [sx, 0]], "body": "3" * 64})
        self.spend("swap input", swap, 200)
        other = model.transition_id({"inputs": [[sx, 0]], "body": "4" * 64})
        target = {"home": px["home"], "lock": px["lock"], "salt": px["salt"]}

        def release(name, proof, code):
            self.both(f"release {name}", P, "/v0/release", {"sigil": swap["sigil"], "proof": proof}, code)

        def seal_proof(gen=0, **seal):
            seal = {"gen": 0, "version": 0, **seal}
            return {"kind": "seal", "sigil": sx, "gen": gen, "parcel": target,
                    "seal": self.seal(keys[:3], cid, sx, seal["gen"], other, version=seal["version"])}

        def votes_proof(gen=0, vgen=0, version=0, last=None):
            votes = [self.vote(k, cid, sx, vgen, other, version=version) for k in keys[:3]]
            if last is not None:
                votes[-1] = self.vote(keys[2], cid, sx, 0, other, version=last)
            return {"kind": "votes", "sigil": sx, "gen": gen, "parcel": target, "votes": votes}

        release("proof gen float", seal_proof(gen=0.0), 403)
        release("proof gen bool", seal_proof(gen=False), 403)
        release("seal gen float", seal_proof(**{"gen": 0.0}) if False else
                dict(seal_proof(), seal=self.seal(keys[:3], cid, sx, 0.0, other)), 403)
        release("seal version bool", seal_proof(version=False), 403)
        release("seal version float", seal_proof(version=0.0), 403)
        release("votes gen float", votes_proof(vgen=0.0), 403)
        release("votes proof gen float", votes_proof(gen=0.0), 403)
        release("votes version float", votes_proof(version=0.0), 403)
        release("votes version bool", votes_proof(version=False), 403)
        release("one vote version float", votes_proof(last=0.0), 403)
        release("canonical", seal_proof(), 200)

    def test_equivocation_locks_and_gossip(self):
        P, cid, liar = self.plain, self.cid, self.wkeys[3]
        x = "5" * 64

        def proof(gen=0, version=0, at=1_700_000_000, gen_b=None, version_b=None):
            return {"a": self.vote(liar, cid, x, gen, "1" * 64, version=version, at=at),
                    "b": self.vote(liar, cid, x, gen if gen_b is None else gen_b, "2" * 64,
                                   version=version if version_b is None else version_b, at=at)}

        bad = {"float gen": proof(gen=0.0), "bool gen": proof(gen=False), "mixed gen": proof(gen_b=0.0),
               "float version": proof(version=0.0), "bool version": proof(version=False),
               "string gen": proof(gen="0"), "float time": proof(at=1.5)}
        for name, p in bad.items():
            self.spend(f"equivocation {name}", self.req(locks.equivocation(liar.pk), signers={}, extra=[p]), 403)
        self.spend("equivocation canonical", self.req(locks.equivocation(liar.pk), signers={}, extra=[proof()]), 200)

        # Gossip: what is learned (the reply counts) and what is kept (``/v0/proofs``) must match.
        def gossip(name, msg, code=200):
            self.both(f"gossip {name}", P, "/v0/gossip", msg, code)

        for name, p in bad.items():
            gossip(f"proof {name}", {"proofs": [p]})
        gossip("proof second vote of another version", {"proofs": [proof(version_b=7)]})
        gossip("proof second vote version float", {"proofs": [proof(version_b=0.0)]})
        k = KeyPair.from_seed(b"\x09" * 32)
        for name, change in (("version float", {"version": 0.0}), ("version bool", {"version": False}),
                             ("witnesses a string", {"witnesses": "ab"}),
                             ("witnesses an object", {"witnesses": {k.pk: 1}}),
                             ("witnesses of numbers", {"witnesses": [1, 2]})):
            body = {**charter_body("odd-" + name, 0, [k.pk], None), **change}
            gossip(f"charter {name}", {"charters": {constellation_id(body): [{"body": body, "sigs": {}}]}})
        g = charter_body("spelled", 0, [k.pk, k.pk.upper()], None)
        nxt = charter_body("spelled", 1, [k.pk], model.digest("charter", g))
        sigs = {k.pk: k.sign("charter", nxt), k.pk.upper(): k.sign("charter", nxt)}
        gossip("one key twice toward a charter quorum",
               {"charters": {constellation_id(g): [{"body": g, "sigs": {}}, {"body": nxt, "sigs": sigs}]}})
        self.both("proofs after", P, "/v0/proofs", None, 200)
        self.both("charters after", P, "/v0/charters", None, 200)

    # ------------------------------------------------------------ the JSON layer

    def test_json_bytes_both_parsers_read_alike(self):
        s = b'{"sigil":"' + b"ab" * 32 + b'"'
        ok, no = 200, 400
        cases = {
            "utf-8 BOM": (b"\xef\xbb\xbf" + s + b"}", no),
            "utf-16": ((s + b"}").decode().encode("utf-16"), no),
            "utf-16-le": ((s + b"}").decode().encode("utf-16-le"), no),
            "utf-32": ((s + b"}").decode().encode("utf-32"), no),
            "duplicate key": (s + b',"a":1,"a":2}', ok),
            "duplicate hides NaN": (s + b',"a":NaN,"a":1}', no),
            "duplicate hides 1e400": (s + b',"a":1e400,"a":1}', no),
            "duplicate hides a big integer": (s + b',"a":' + str(2**127).encode() + b',"a":1}', no),
            "duplicate hides a lone surrogate": (s + b',"a":"\\ud800","a":1}', no),
            "duplicate hides deep nesting": (s + b',"a":' + b"[" * 300 + b"]" * 300 + b',"a":1}', no),
            "nested duplicate hides NaN": (s + b',"a":{"b":{"c":NaN,"c":1}}}', no),
            "integer of 5000 digits": (s + b',"a":' + b"9" * 5000 + b"}", no),
        }
        for name, (raw, code) in cases.items():
            self.both(f"json {name}", self.plain, "/v0/status", None, code, raw=raw, method="POST")

    def test_content_length_is_plain_digits(self):
        body = b'{"sigil":"x"}'
        for name, length in (("plus", f"+{len(body)}"), ("underscore", "1_3"), ("minus zero", "-0"),
                             ("hex", "0xd"), ("two values", "13, 13"),
                             ("two headers", "13\r\nContent-Length: 12")):
            got = []
            for dmn in self.plain:
                with socket.create_connection((dmn.host, dmn.port), timeout=10) as c:
                    c.sendall((f"POST /v0/status HTTP/1.1\r\nHost: x\r\nConnection: close\r\n"
                               f"Content-Length: {length}\r\n\r\n").encode() + body)
                    got.append(c.makefile("rb").readline().split()[1])
            self.rec.cases += 1
            if got != [b"400", b"400"]:
                self.rec.diffs.append((f"content-length {name}", got))

    # ------------------------------------------------------------ random respellings

    def test_random_respellings(self):
        """Seeded: respell one to three leaves of a valid request. Both witnesses must answer alike."""
        rng = random.Random(SEED)

        def mutate(x):
            if isinstance(x, str):
                i = 2 * rng.randrange(len(x) // 2 + 1)   # between two bytes, where a lenient decoder skips
                if rng.random() < 0.6:                    # the respellings a decoder is likeliest to take
                    return rng.choice([x.upper(), x[:i] + rng.choice(" \t\n") + x[i:]])
                return rng.choice([x[:i] + rng.choice("_0g\uff10") + x[i:], x[:i] + x[i + 1:], "0x" + x, x + "00",
                                   "", None, 5, [x]])
            if type(x) is int:
                return rng.choice([float(x), str(x), bool(x % 2), -x, x + 2**64, None, [x]])
            return rng.choice([None, 0, "", [x]])

        def leaves(x, path=()):
            if isinstance(x, dict) and x:
                for k, v in x.items():
                    yield from leaves(v, (*path, k))
            elif isinstance(x, list) and x:
                for i, v in enumerate(x):
                    yield from leaves(v, (*path, i))
            else:
                yield path, x

        pre = "0123456789abcdef"
        lock = locks.all_of(locks.sig(self.owner.pk), locks.hashlock(hash_preimage(pre)), locks.after(1),
                            locks.multi(1, [self.owner.pk]))
        outcomes = set()
        for n in range(FUZZ_CASES):
            # A copy of the lock each time: a mutation must not change the next case's request.
            r = self.req(copy.deepcopy(lock), preimages={hash_preimage(pre): pre})
            for _ in range(rng.choice([1, 1, 1, 2, 3])):
                every = list(leaves(r))
                # Half the time in the unlock, the part no hash or signature fixes.
                pool = [x for x in every if x[0][0] == "unlock"] if rng.random() < 0.5 else every
                path, value = rng.choice(pool or every)
                target = r
                for k in path[:-1]:
                    target = target[k]
                target[path[-1]] = mutate(value)
            outcomes.add("ok" in self.spend(f"seeded {SEED} #{n} {json.dumps(r)[:120]}", r, None))
        self.assertEqual(outcomes, {True, False})   # the run reaches both answers


if __name__ == "__main__":
    unittest.main()
