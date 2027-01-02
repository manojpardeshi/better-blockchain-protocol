"""The desk's HTTP surface (docs/WIRE.md "Stamp desk"; design tests W1, W4, W5, W7)."""

import http.client
import json
import unittest
import urllib.parse

from sigil.desk import DeskServer
from sigil.server import RemoteWitness
from tests.desk_support import DeskWorld, blinded_batch


def call(url: str, method: str, path: str, body=None, raw: bytes | None = None):
    u = urllib.parse.urlsplit(url)
    c = http.client.HTTPConnection(u.hostname, u.port, timeout=10)
    try:
        c.request(method, path, body=raw if raw is not None else (None if body is None else json.dumps(body).encode()),
                  headers={"Content-Type": "application/json"})
        r = c.getresponse()
        return r.status, json.loads(r.read()), dict(r.getheaders())
    finally:
        c.close()


class DeskWireTests(unittest.TestCase):
    def setUp(self):
        self.w = DeskWorld(self, serve=True)
        self.url = self.w.server.url

    def post(self, method, body=None, **kw):
        return call(self.url, "POST", f"/v0/desk/{method}", body, **kw)

    def test_desk_info_matches_witness(self):
        """W1"""
        status, out, _ = call(self.url, "GET", "/v0/desk/info")
        info = out["ok"]
        witness = RemoteWitness(self.w.wsrv.url)
        self.assertEqual((status, info["witness_pk"], info["constellation"]), (200, witness.pk, witness.cid))
        self.assertEqual(info["stamp_key"], {"n": format(witness.stamps.public["n"], "x"),
                                             "e": format(witness.stamps.public["e"], "x")})
        self.assertEqual(info["pk"], self.w.key.pk)
        self.assertEqual(witness.desk, self.w.desk.advertisement())

    def test_error_envelopes_and_status_codes(self):
        """W4"""
        pid = self.w.new_id()
        status, out, _ = self.post("quote", {"purchase_id": pid, "count": 2})
        self.assertEqual(status, 200)
        self.assertEqual(out["ok"]["amount"], 10)
        status, out, _ = self.post("quote", {"purchase_id": pid, "count": 3})
        self.assertEqual((status, out["error"], out["vote"]), (409, "conflict", None))
        for body in ({"purchase_id": "x", "count": 1}, {"purchase_id": pid, "count": 0}, {"purchase_id": pid},
                     {"purchase_id": pid, "count": 10_000}):
            status, out, _ = self.post("quote", body)
            self.assertEqual((status, out["error"]), (400, "bad_request"), body)
        status, out, _ = self.post("purchase", {"purchase_id": self.w.new_id(), "payment": {}, "blinded": []})
        self.assertEqual(status, 400)
        status, out, _ = self.post("nope", {})
        self.assertEqual((status, out["error"]), (404, "bad_request"))
        self.assertEqual(call(self.url, "GET", "/v0/nope")[0], 404)
        # A refusal is 403 rejected; a purchase of an unknown id too.
        dossier = {"transitions": {}, "seals": {}, "charters": {}}
        status, out, _ = self.post("purchase", {"purchase_id": self.w.new_id(), "blinded": ["2"],
                                                "payment": {"dossier": dossier, "refs": [{"tx": "a", "i": 0}]}})
        self.assertEqual((status, out["error"], out["message"]), (403, "rejected", "unknown purchase"))
        # Starter exhaustion carries retry_after in the body.
        _, _, b = blinded_batch(self.w.public, 3)
        blinded = [format(x, "x") for x in b]
        self.assertEqual(self.post("starter", {"blinded": blinded})[0], 200)
        status, out, _ = self.post("starter", {"blinded": blinded[:1]})
        self.assertEqual((status, out["error"]), (403, "rejected"))
        self.assertIn("retry_after", out)

    def test_unavailable_is_503_retryable(self):
        q = self.post("quote", {"purchase_id": (pid := self.w.new_id()), "count": 1})[1]["ok"]
        payment = self.w.pay(q)
        _, _, b = blinded_batch(self.w.public, 1)
        self.w.wsrv.stop()
        status, out, _ = self.post("purchase", {"purchase_id": pid, "payment": payment, "blinded": [format(b[0], "x")]})
        self.assertEqual((status, out["error"], out.get("retryable")), (503, "rejected", True))

    def test_rate_limit_applies_to_quote_and_purchase(self):
        """W5"""
        w = DeskWorld(self, serve=False)
        srv = DeskServer(w.desk, "127.0.0.1", 0, rate_limit=0.001, rate_burst=2).start()
        self.addCleanup(srv.stop)
        codes = [call(srv.url, "POST", "/v0/desk/quote", {"purchase_id": w.new_id(), "count": 1})[0] for _ in range(4)]
        self.assertEqual(codes, [200, 200, 429, 429])
        status, out, headers = call(srv.url, "POST", "/v0/desk/purchase", {})
        self.assertEqual((status, out["message"]), (429, "rate limited"))
        self.assertIn("Retry-After", headers)

    def test_portable_json_and_body_caps(self):
        """W7"""
        for raw in (b"not json", b"[1]", b'{"count": 1e999}', b'{"a": 340282366920938463463374607431768211456}',
                    b'{"a": "\\ud800"}', b"[" * 300 + b"]" * 300):
            status, out, _ = self.post("quote", raw=raw)
            self.assertEqual((status, out["error"]), (400, "bad_request"), raw[:30])
        status, out, _ = self.post("quote", raw=b'{"x": "' + b"a" * (70 << 10) + b'"}')
        self.assertEqual(status, 400)
        status, out, _ = self.post("starter", raw=b'{"x": "' + b"a" * (70 << 10) + b'"}')
        self.assertEqual(status, 400)


if __name__ == "__main__":
    unittest.main()
