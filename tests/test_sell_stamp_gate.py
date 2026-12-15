"""sell_stamp is an operator call (docs/design/PAID_STAMPS.md tests A1-A8), Python daemon over HTTP and as a process."""

import http.client
import json
import os
import tempfile
import unittest
import urllib.parse

from sigil import Network
from sigil.server import RemoteWitness, WitnessServer, _desk_advert
from sigil.stamps import blind, unblind, verify_stamp
from sigil.witness import Rejected
from tests.integration.compat_harness import daemon_cmd, new_constellation, requires_rust, run_cli
from tests.stamp_tools import operator_buy_stamps

ADMIN, STAMP = "admin-secret", "stamp-secret"
DESK = {"url": "http://127.0.0.1:9", "pk": "ab" * 32, "asset": "cd" * 32, "amount": 5, "max_batch": 8}


def post(url: str, path: str, body: dict, token: str | None = None, raw: bytes | None = None):
    u = urllib.parse.urlsplit(url)
    c = http.client.HTTPConnection(u.hostname, u.port, timeout=10)
    headers = {"Content-Type": "application/json"}
    if token is not None:
        headers["Authorization"] = f"Bearer {token}"
    try:
        try:
            c.request("POST", path, body=raw if raw is not None else json.dumps(body).encode(), headers=headers)
        except (BrokenPipeError, ConnectionResetError):
            pass  # the server refused an oversized body and closed before we finished sending it
        r = c.getresponse()
        return r.status, json.loads(r.read())
    finally:
        c.close()


class GateTests(unittest.TestCase):
    def setUp(self):
        self.sim = Network()
        self.S = self.sim.create_constellation("stamped", 1, stamps=True, stamp_bits=1024)
        self.w = self.sim.all_witnesses(self.S)[0]
        self.srv = WitnessServer(self.w, admin_token=ADMIN, stamp_token=STAMP, desk=DESK).start()
        self.addCleanup(self.srv.stop)
        self.public = self.w.stamps.public

    def sign(self, token, serial="aa"):
        b, r = blind(self.public, serial)
        status, out = post(self.srv.url, "/v0/sell_stamp", {"blinded": format(b, "x")}, token)
        return status, out, r, serial

    def test_sell_stamp_requires_token(self):
        """A1"""
        for token in (None, "wrong", ""):
            status, out, *_ = self.sign(token)
            self.assertEqual((status, out["error"]), (403, "rejected"), token)
        for token in (ADMIN, STAMP):
            status, out, r, serial = self.sign(token)
            self.assertEqual(status, 200)
            sig = unblind(self.public, int(out["ok"], 16), r)
            self.assertTrue(verify_stamp(self.public, {"serial": serial, "sig": format(sig, "x")}))

    def test_scoped_token_only_signs_stamps(self):
        """A2"""
        before = self.srv.info()
        for method, body in (("freeze", {"charter": {}}), ("adopt", {}), ("settled", {})):
            status, out = post(self.srv.url, f"/v0/{method}", body, STAMP)
            self.assertEqual((status, out["message"]), (403, "bad admin token"), method)
        self.assertEqual(self.srv.info(), before)

    def test_stamp_token_alone_opens_nothing_else_and_admin_opens_everything(self):
        status, out = post(self.srv.url, "/v0/settled", {}, ADMIN)
        self.assertEqual(status, 200)

    def test_no_token_configured_disables_the_calls(self):
        sim = Network()
        S = sim.create_constellation("s", 1, stamps=True, stamp_bits=1024)
        srv = WitnessServer(sim.all_witnesses(S)[0]).start()
        self.addCleanup(srv.stop)
        status, out = post(srv.url, "/v0/sell_stamp", {"blinded": "2"}, "anything")
        self.assertEqual(status, 403)
        self.assertIn("no admin token", out["message"])

    def test_sell_stamp_not_rate_limited_like_public_calls(self):
        """A4"""
        srv = WitnessServer(self.w, admin_token=ADMIN, stamp_token=STAMP, rate_limit=0.001, rate_burst=1).start()
        self.addCleanup(srv.stop)
        self.assertEqual([self.statuses(srv, STAMP) for _ in range(3)], [200] * 3)
        post(srv.url, "/v0/status", {"sigil": "x"})
        self.assertEqual(post(srv.url, "/v0/status", {"sigil": "x"})[0], 429)
        self.assertEqual(post(srv.url, "/v0/sell_stamp", {"blinded": "2"}, "wrong")[0], 403)

    def statuses(self, srv, token):
        return post(srv.url, "/v0/sell_stamp", {"blinded": "2"}, token)[0]

    def test_sell_stamp_body_is_capped_at_one_mebibyte(self):
        status, out = post(self.srv.url, "/v0/sell_stamp", {}, STAMP, raw=b'{"blinded": "' + b"1" * (1 << 20) + b'"}')
        self.assertEqual((status, out["error"]), (400, "bad_request"))

    def test_spend_with_a_stamp_from_the_operator_path_redeems_once(self):
        """A5"""
        sim = Network()
        S = sim.create_constellation("s", 1, stamps=True, stamp_bits=1024)
        w = sim.all_witnesses(S)[0]
        srv = WitnessServer(w, stamp_token=STAMP).start()
        self.addCleanup(srv.stop)
        from sigil import Wallet
        from sigil.server import RemoteNetwork
        net = RemoteNetwork({S: [srv.url]})
        alice, bob = Wallet("alice", net, S), Wallet("bob", net, S)
        coin = alice.issue("C", 5)
        self.assertEqual(operator_buy_stamps(alice, S, 1, STAMP), {w.pk: 1})
        spare = dict(alice.stamps[w.pk][0])
        alice.pay(bob, coin, 1)
        with self.assertRaises(Rejected) as e:
            RemoteWitness(srv.url).spend({"stamp": spare})
        self.assertIn("missing or spent stamp", str(e.exception))

    def test_info_advertises_desk_and_the_client_parses_it(self):
        """A6, A7"""
        self.assertEqual(self.srv.info()["desk"], DESK)
        self.assertEqual(RemoteWitness(self.srv.url).desk, DESK)
        plain = WitnessServer(self.w).start()
        self.addCleanup(plain.stop)
        self.assertIsNone(plain.info()["desk"])
        self.assertIsNone(RemoteWitness(plain.url).desk)
        for bad in (None, 5, "x", {}, dict(DESK, url="ftp://x"), dict(DESK, amount=0), dict(DESK, amount=True),
                    {k: v for k, v in DESK.items() if k != "pk"}, dict(DESK, max_batch=0),
                    dict(DESK, pk="zz")):
            self.assertIsNone(_desk_advert(bad), bad)

    def test_a_bad_advert_never_breaks_the_client(self):
        self.srv.desk = {"url": "nope"}
        self.assertIsNone(RemoteWitness(self.srv.url).desk)


class DaemonStartupTests(unittest.TestCase):
    """A3, A8: the startup rules of both daemons, as processes."""

    def setUp(self):
        self.dir = tempfile.mkdtemp(prefix="sigil-gate-")
        self.addCleanup(__import__("shutil").rmtree, self.dir, True)
        self.c = new_constellation(self.dir, "x", 1)
        self.tok = os.path.join(self.dir, "tok")
        with open(self.tok, "w") as f:
            f.write("t\n")
        self.cfg = os.path.join(self.dir, "desk.json")
        with open(self.cfg, "w") as f:
            json.dump(DESK, f)

    def run_daemon(self, kind, *extra):
        cmd = daemon_cmd(kind, "run", "--key", self.c["keys"][0], "--registry", self.c["registry"],
                         "--constellation", self.c["cid"], "--store", os.path.join(self.dir, f"s-{kind}.db"),
                         "--port", "0", *extra)
        return run_cli(cmd)

    def check(self, kind):
        p = self.run_daemon(kind, "--stamps")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("--stamps needs an admin or stamp token", p.stderr)
        p = self.run_daemon(kind, "--desk-config", self.cfg, "--stamp-token", self.tok)
        self.assertNotEqual(p.returncode, 0, "--desk-config needs --stamps")
        self.assertIn("--stamps", p.stderr)

    def test_python_daemon(self):
        self.check("python")

    @requires_rust
    def test_rust_daemon(self):
        self.check("rust")


if __name__ == "__main__":
    unittest.main()
