"""``--trusted-proxy`` on both daemons: the same verdicts for the same requests (docs/WIRE.md "Admission control")."""

import http.client
import subprocess
import sys

from tests.integration.harness import ROOT, IntegrationCase, _env


def get(port: int, forwarded=None):
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
    try:
        conn.request("GET", "/v0/info", headers={"X-Forwarded-For": forwarded} if forwarded is not None else {})
        r = conn.getresponse()
        r.read()
        return r.status
    finally:
        conn.close()


def one_bucket(test, statuses):
    """200s then 429s, never a 200 after a 429, at most the burst of 3: every request drew on one bucket."""
    n = statuses.count(200)
    test.assertEqual(statuses, [200] * n + [429] * (len(statuses) - n), statuses)
    test.assertLessEqual(n, 3)
    test.assertEqual(statuses[-1], 429)


class TrustedProxyParity(IntegrationCase):
    LIMIT = ["--rate-limit", "0.001", "--rate-burst", "3"]

    def serve(self, kind: str, *proxy: str, name: str = "px") -> int:
        args = list(self.LIMIT)
        for p in proxy:
            args += ["--trusted-proxy", p]
        cid, idx = self.c.constellation(f"{name}-{kind}", [kind], extra={kind: args})
        return self.c.witnesses[idx[0]]["port"]

    def test_both_daemons_name_the_client_behind_a_trusted_proxy(self):
        for kind in ("rust", "python"):
            with self.subTest(kind=kind):
                port = self.serve(kind, "127.0.0.0/8")
                self.assertEqual([get(port, "198.51.100.1") for _ in range(5)], [200, 200, 200, 429, 429])
                self.assertEqual([get(port, "198.51.100.2") for _ in range(3)], [200, 200, 200])
                while get(port) == 200:  # the proxy's own bucket (the readiness poll used some of it)
                    pass
                self.assertEqual(get(port, "6.6.6.6, 198.51.100.1"), 429, "entries on the left are the client's own")
                self.assertEqual(get(port, "198.51.100.1, 127.0.0.9"), 429, "trusted hops are skipped")
                self.assertEqual(get(port, "garbage"), 429, "a malformed header is the proxy's own bucket")
                self.assertEqual(get(port, "198.51.100.77"), 200, "while a real client still has its own")

    def test_both_daemons_ignore_the_header_from_a_peer_outside_the_network(self):
        for kind in ("rust", "python"):
            with self.subTest(kind=kind):
                port = self.serve(kind, "10.0.0.0/8", name="px2")
                one_bucket(self, [get(port, f"198.51.100.{i}") for i in range(6)])

    def test_both_daemons_ignore_the_header_without_the_flag(self):
        for kind in ("rust", "python"):
            with self.subTest(kind=kind):
                port = self.serve(kind, name="px3")
                one_bucket(self, [get(port, f"198.51.100.{i}") for i in range(6)])

    def test_both_daemons_document_the_flag(self):
        from tests.integration.harness import RUST_BIN
        for cmd in ([RUST_BIN, "run", "--help"], [sys.executable, "-m", "sigil.witnessd", "run", "--help"],
                    [RUST_BIN, "standby", "--help"], [sys.executable, "-m", "sigil.witnessd", "standby", "--help"]):
            self.assertIn("trusted-proxy", subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT, env=_env()).stdout)
