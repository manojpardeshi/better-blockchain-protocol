"""``--trusted-proxy``: naming the client behind a reverse proxy (docs/WIRE.md "Admission control").

Behind a proxy every request comes from the proxy's address, so one rate-limit bucket (and one starter
allowance) was shared by all clients. With a trusted proxy configured its ``X-Forwarded-For`` names the
client; from any other peer the header is ignored, so a client cannot choose its identity."""

import argparse
import http.client
import json
import unittest

from sigil import Network
from sigil.ratelimit import MAX_FORWARDED, ConnectionLimiter, TrustedProxies
from sigil.server import WitnessServer
from sigil.witnessd import _proxy_cidr
from tests.desk_support import DeskWorld, blinded_batch


class TrustedProxiesUnit(unittest.TestCase):
    P = TrustedProxies(["10.0.0.0/8", "fd00::/8"])

    def test_the_header_is_read_only_from_a_trusted_peer(self):
        self.assertEqual(self.P.client("203.0.113.9", ["1.2.3.4"]), "203.0.113.9")
        self.assertEqual(self.P.client("11.0.0.1", ["1.2.3.4"]), "11.0.0.1")
        self.assertEqual(TrustedProxies().client("10.0.0.5", ["1.2.3.4"]), "10.0.0.5", "none configured: never read")

    def test_entries_are_taken_from_the_right_and_the_client_cannot_write_them(self):
        self.assertEqual(self.P.client("10.0.0.5", ["198.51.100.7"]), "198.51.100.7")
        self.assertEqual(self.P.client("10.0.0.5", ["6.6.6.6, 198.51.100.7, 10.1.1.1"]), "198.51.100.7")
        self.assertEqual(self.P.client("10.0.0.5", ["6.6.6.6", "198.51.100.7"]), "198.51.100.7")
        self.assertEqual(self.P.client("::ffff:10.0.0.5", ["[2001:db8::1]"]), "2001:db8::1")
        self.assertEqual(self.P.client("fd00::1", ["2001:db8::2, fd00::2"]), "2001:db8::2")

    def test_anything_odd_is_not_guessed_at(self):
        for forwarded in ([], ["unknown"], ["1.2.3.4, garbage"], ["10.2.2.2"], [""], [",,"], ["1.2.3.4:80"],
                          [",".join(["1.1.1.1"] * (MAX_FORWARDED + 1))], ["1.2.3.4%eth0"]):
            with self.subTest(forwarded=forwarded):
                self.assertEqual(self.P.client("10.0.0.5", forwarded), "10.0.0.5")

    def test_a_network_of_every_address_and_junk_are_refused(self):
        for bad in ("0.0.0.0/0", "::/0", "10.0.0.1/8", "10.0.0.0/33", "nope", "10.0.0.0/x", ""):
            with self.subTest(bad=bad):
                self.assertRaises(ValueError, TrustedProxies, [bad])
                self.assertRaises(argparse.ArgumentTypeError, _proxy_cidr, bad)

    def test_a_proxy_is_exempt_from_the_per_client_connection_cap_only(self):
        c = ConnectionLimiter(5, 2)
        self.assertTrue(all(c.acquire("proxy", capped=False) for _ in range(5)))
        self.assertFalse(c.acquire("proxy", capped=False), "the total still holds")
        c = ConnectionLimiter(5, 2)
        self.assertTrue(c.acquire("a") and c.acquire("a") and not c.acquire("a"))


def get(port: int, path: str, forwarded=None, headers=None):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
    h = dict(headers or {})
    if forwarded is not None:
        h["X-Forwarded-For"] = forwarded
    try:
        conn.request("GET", path, headers=h)
        r = conn.getresponse()
        r.read()
        return r.status
    finally:
        conn.close()


class WitnessBehindProxy(unittest.TestCase):
    def serve(self, **kw):
        sim = Network()
        cid = sim.create_constellation("proxy", n=1)
        srv = WitnessServer(sim.all_witnesses(cid)[0], rate_limit=0.001, rate_burst=3, **kw).start()
        self.addCleanup(srv.stop)
        return srv.httpd.server_address[1]

    def test_without_the_flag_all_clients_share_a_bucket_and_the_header_is_ignored(self):
        port = self.serve()
        statuses = [get(port, "/v0/info", f"198.51.100.{i}") for i in range(6)]
        self.assertEqual(statuses, [200, 200, 200, 429, 429, 429])

    def test_with_the_flag_each_forwarded_client_has_its_own_bucket(self):
        port = self.serve(trusted_proxies=["127.0.0.0/8"])
        a = [get(port, "/v0/info", "198.51.100.1") for _ in range(5)]
        b = [get(port, "/v0/info", "198.51.100.2") for _ in range(3)]
        self.assertEqual(a, [200, 200, 200, 429, 429])
        self.assertEqual(b, [200, 200, 200], "a second client behind the same proxy is not starved by the first")

    def test_a_client_cannot_dodge_its_limit_by_adding_entries_on_the_left(self):
        port = self.serve(trusted_proxies=["127.0.0.0/8"])
        statuses = [get(port, "/v0/info", f"6.6.6.{i}, 198.51.100.1") for i in range(5)]
        self.assertEqual(statuses, [200, 200, 200, 429, 429])
        self.assertEqual(get(port, "/v0/info", "198.51.100.1, 127.0.0.2"), 429, "trusted hops are skipped")

    def test_a_peer_outside_the_network_cannot_use_the_header(self):
        port = self.serve(trusted_proxies=["10.0.0.0/8"])   # the test client is 127.0.0.1: not a proxy
        statuses = [get(port, "/v0/info", f"198.51.100.{i}") for i in range(5)]
        self.assertEqual(statuses, [200, 200, 200, 429, 429])

    def test_a_malformed_header_falls_back_to_the_proxys_own_bucket(self):
        port = self.serve(trusted_proxies=["127.0.0.0/8"])
        self.assertEqual([get(port, "/v0/info", "not-an-ip") for _ in range(4)], [200, 200, 200, 429])
        self.assertEqual(get(port, "/v0/info", "198.51.100.9"), 200)


class DeskBehindProxy(unittest.TestCase):
    def starter(self, port, forwarded, blinded):
        conn = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
        h = {"Content-Type": "application/json"}
        if forwarded:
            h["X-Forwarded-For"] = forwarded
        try:
            conn.request("POST", "/v0/desk/starter", json.dumps({"blinded": [format(b, "x") for b in blinded]}), h)
            r = conn.getresponse()
            r.read()
            return r.status
        finally:
            conn.close()

    def test_the_starter_allowance_is_per_forwarded_client_only_behind_a_trusted_proxy(self):
        from sigil.desk import DeskServer
        w = DeskWorld(self, starter_count=1)
        server = DeskServer(w.desk, "127.0.0.1", 0, rate_limit=0, trusted_proxies=["127.0.0.0/8"]).start()
        self.addCleanup(server.stop)
        port = server.httpd.server_address[1]
        ok = [self.starter(port, f"198.51.100.{i}", blinded_batch(w.public, 1)[2]) for i in range(3)]
        self.assertEqual(ok, [200, 200, 200])
        self.assertNotEqual(self.starter(port, "198.51.100.1", blinded_batch(w.public, 1)[2]), 200, "same client again")
        # spoofing a fresh identity from a peer that is not a trusted proxy does nothing
        plain = DeskServer(w.desk, "127.0.0.1", 0, rate_limit=0, trusted_proxies=["10.0.0.0/8"]).start()
        self.addCleanup(plain.stop)
        port = plain.httpd.server_address[1]
        first = self.starter(port, "203.0.113.1", blinded_batch(w.public, 1)[2])
        again = [self.starter(port, f"203.0.113.{i}", blinded_batch(w.public, 1)[2]) for i in range(2, 5)]
        self.assertEqual(first, 200)
        self.assertNotIn(200, again, "a forged header chose a new identity")


if __name__ == "__main__":
    unittest.main()
