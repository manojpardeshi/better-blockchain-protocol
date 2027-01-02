"""The desk daemon as a process (design tests W2, W6, W8): flags, locks and the scoped token."""

import json
import subprocess
import sys
import unittest

from tests.integration.desk_harness import DeskCase
from tests.integration.harness import ROOT, _env


class DeskdTests(DeskCase):
    def setUp(self):
        super().setUp()
        self.build(kinds=["python"])
        (self.i,) = self.sidx

    def run_deskd(self, *args, timeout=60):
        return subprocess.run([sys.executable, "-m", "sigil.deskd", *args], cwd=ROOT, env=_env(), capture_output=True,
                              text=True, timeout=timeout)

    def command(self, **replace):
        cmd = self.fleet.command(self.i)
        for flag, value in replace.items():
            cmd[cmd.index("--" + flag.replace("_", "-")) + 1] = value
        return cmd[3:]

    def test_deskd_refuses_mismatched_advertisement(self):
        """W2"""
        self.fleet.kill_desk(self.i)
        p = self.run_deskd(*self.command(price=f"{self.usd}:6", port="0"))
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("does not advertise this desk", p.stderr)

    def test_the_require_refund_key_flag_reaches_the_desk(self):
        import argparse
        from unittest import mock

        from sigil import deskd
        self.fleet.kill_desk(self.i)                        # the desk built here becomes the wallet's one writer
        cmd = self.command(port="0")[1:]
        for extra, expected in (([], False), (["--require-refund-key"], True)):
            with self.subTest(extra=extra), mock.patch.object(deskd, "run") as run:
                deskd.main(["run", *cmd, *extra])
                (args,), _ = run.call_args
                self.assertIsInstance(args, argparse.Namespace)
                desk, _wallet_dir = deskd.build_desk(args)
                self.addCleanup(desk.store.close)
                self.assertIs(desk.require_refund_key, expected)

    def test_deskd_refuses_plain_http_off_loopback(self):
        """A plain-http desk is for loopback, or behind TLS termination said out loud (PAID_STAMPS 15.7)."""
        p = self.run_deskd(*self.command(port="0"), "--host", "0.0.0.0")
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("refusing to serve plain HTTP", p.stderr)

    def test_a_second_desk_on_the_same_wallet_is_refused(self):
        """W6"""
        p = self.run_deskd(*self.command(port="0"))
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("another desk is running", p.stderr)

    def test_wrong_passphrase_is_refused(self):
        bad = self.file("wrong")
        with open(bad, "w") as f:
            f.write("not-the-passphrase\n")
        p = self.run_deskd(*self.command(passphrase_file=bad, port="0"))
        self.assertNotEqual(p.returncode, 0)
        self.assertEqual(p.stdout, "")

    def test_only_the_scoped_token_is_in_the_desk(self):
        """W8: the token the desk holds signs stamps and nothing else."""
        from tests.test_sell_stamp_gate import post
        url = self.c.url(self.i)
        for method in ("freeze", "adopt", "settled"):
            status, out = post(url, f"/v0/{method}", {}, self.fleet.token)
            self.assertEqual((status, out["message"]), (403, "bad admin token"), method)
        self.assertEqual(post(url, "/v0/sell_stamp", {"blinded": "2"}, self.fleet.token)[0], 200)

    def test_desk_serves_info_and_stops_on_sigterm(self):
        import urllib.request
        with urllib.request.urlopen(self.fleet.desks[self.i]["url"] + "/v0/desk/info", timeout=5) as r:
            got = json.loads(r.read())["ok"]["pk"]
        with open(self.fleet.desks[self.i]["key"]) as f:
            self.assertEqual(got, json.load(f)["pk"])
        import signal
        self.fleet.kill_desk(self.i, signal.SIGTERM)
        self.assertIn("stopped", self.fleet.log(self.i))


if __name__ == "__main__":
    unittest.main()
