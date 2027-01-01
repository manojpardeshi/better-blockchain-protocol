"""An operator can see old software in a home (WIRE.md "Features", ``sigil/protections.py``), and a wallet says
when it releases a payment with no release certificate (SPEC §5.8)."""

import contextlib
import io
import json
import unittest

from sigil import Network, Wallet, cli
from sigil.protections import PROTECTIONS, home_report
from sigil.server import RemoteNetwork, StandbyServer, WitnessServer
from sigil.witness import FEATURES

OLD = ["checkpoint", "evidence"]     # what a daemon from before these protections announces
# ... and one that has release certificates but signs no storage receipt for them (commit 2a7a2d8).
NO_RECEIPTS = [f for f in FEATURES if f != "release-receipts"]


class Server(WitnessServer):
    announce = None      # None: this build's own list; a list: those; ...: no such key

    def info(self, nonce=None):
        out = super().info(nonce)
        if self.announce is ...:
            del out["features"]
        elif self.announce is not None:
            out["features"] = self.announce
        return out


class Standby_(StandbyServer):
    announce = None

    def info(self, nonce=None):
        out = super().info(nonce)
        if self.announce is not None:
            out["features"] = self.announce
        return out


class Home:
    def __init__(self, case, old=0, old_standby=0, committee=True, announce=OLD):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4, successor={"n": 4, "dead_man": 1000} if committee else None)
        servers = [Server(w) for w in self.net.members[self.X]]
        standbys = [Standby_(m) for m in self.net.committees[self.X]]
        for s in servers[:old]:
            s.announce = announce
        for s in standbys[:old_standby]:
            s.announce = OLD
        for s in servers + standbys:
            s.start()
            case.addCleanup(s.stop)
        self.remote = RemoteNetwork({self.X: [s.url for s in servers]},
                                    committees={self.X: [s.url for s in standbys]} if standbys else None)
        self.remote.registry.add_chain(self.X, self.net.registry.chain(self.X))
        self.urls = {"witnesses": [s.url for s in servers], "standbys": [s.url for s in standbys]}


class Report(unittest.TestCase):
    def test_a_home_of_current_daemons_lacks_nothing(self):
        h = Home(self)
        r = home_report(h.remote, h.X)
        self.assertEqual((r["f"], r["committee_f"], r["exposed"], len(r["members"])), (1, 1, False, 8))
        self.assertEqual([m["missing"] for m in r["members"]], [[]] * 8)
        self.assertEqual(set(r["protections"]), set(PROTECTIONS))

    def test_up_to_f_old_members_are_named_and_the_home_is_not_exposed(self):
        h = Home(self, old=1)
        r = home_report(h.remote, h.X)
        self.assertFalse(r["exposed"])
        row = r["protections"]["release-certificates"]
        self.assertEqual((row["lacking_members"], row["blocks_release"]), (1, True))
        (old,) = [m for m in r["members"] if m["missing"]]
        self.assertEqual(old["missing"], [f for f in FEATURES if f not in OLD])

    def test_f_plus_one_old_members_or_standbys_expose_it(self):
        for kw in ({"old": 2}, {"old_standby": 2}):
            h = Home(self, **kw)
            r = home_report(h.remote, h.X)
            self.assertTrue(r["exposed"], kw)
            self.assertTrue(r["protections"]["release-certificates"]["exposed"], kw)
        self.assertTrue(r["protections"]["mirror-expiry"]["exposed"])

    def test_members_from_before_the_certificate_history_rule(self):
        """Standby members of every build hold the rule, so only the members are counted."""
        before = [f for f in FEATURES if f != "certificate-history"]
        for old, exposed in ((1, False), (2, True)):
            h = Home(self, old=old, announce=before)
            r = home_report(h.remote, h.X)
            row = r["protections"]["certificate-history"]
            self.assertEqual((row["lacking_members"], row["lacking_standby"], row["exposed"]), (old, 0, exposed))
        h = Home(self, old_standby=4)
        r = home_report(h.remote, h.X)
        self.assertFalse(r["protections"]["certificate-history"]["exposed"])

    def test_a_daemon_without_the_field_lacks_everything(self):
        h = Home(self, old=1, announce=..., committee=False)
        r = home_report(h.remote, h.X)
        (old,) = [m for m in r["members"] if m["missing"]]
        self.assertEqual(old["missing"], FEATURES)
        self.assertNotIn("mirror-expiry", r["protections"])      # no committee to lack it

    def test_a_member_that_does_not_answer_lacks_everything(self):
        h = Home(self, committee=False)
        h.remote.urls[h.X] = h.remote.urls[h.X][:2] + ["http://127.0.0.1:9"] * 2
        r = home_report(h.remote, h.X)
        self.assertEqual(sum(not m["answered"] for m in r["members"]), 2)
        self.assertTrue(r["exposed"])

    def test_the_command(self):
        import os
        import tempfile
        h = Home(self, old=2)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "directory.json")
            with open(path, "w") as f:
                json.dump({"constellations": {h.X: h.urls["witnesses"]}, "committees": {h.X: h.urls["standbys"]}}, f)
            out = io.StringIO()
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(cli.main(["--wallet", os.path.join(d, "w"), "--directory", path, "check-home", h.X], out=out), 0)
        r = json.loads(out.getvalue())
        self.assertTrue(r["exposed"])
        self.assertEqual(sum(bool(m["missing"]) for m in r["members"]), 2)


class ReceiptsReport(unittest.TestCase):
    """``release-receipts``: what ``/v0/info`` says, and what ``check-home`` makes of members without it."""

    def test_info_announces_it(self):
        net = Network()
        X = net.create_constellation("x", 4, successor={"n": 4, "dead_man": 1000})
        for server in (WitnessServer(net.members[X][0]), StandbyServer(net.committees[X][0])):
            self.addCleanup(server.httpd.server_close)   # never started: stop() would wait for it
            self.assertIn("release-receipts", server.info()["features"])

    def rows(self, **kw):
        h = Home(self, announce=NO_RECEIPTS, **kw)
        r = home_report(h.remote, h.X)
        return r, r["protections"]["release-certificates"], r["protections"]["release-receipts"]

    def test_up_to_f_members_without_receipts_block_a_release(self):
        r, certificates, receipts = self.rows(old=1)
        self.assertEqual((certificates["lacking_members"], certificates["blocks_release"]), (0, False))
        self.assertEqual((receipts["lacking_members"], receipts["blocks_release"], receipts["exposed"], r["exposed"]),
                         (1, True, False, False))
        (old,) = [m for m in r["members"] if m["missing"]]
        self.assertEqual(old["missing"], ["release-receipts"])

    def test_more_than_f_expose_the_home(self):
        r, certificates, receipts = self.rows(old=2)
        self.assertEqual((certificates["exposed"], certificates["lacking_members"]), (False, 0))
        self.assertEqual((receipts["lacking_members"], receipts["blocks_release"], receipts["exposed"], r["exposed"]),
                         (2, False, True, True))

    def test_the_command_says_so(self):
        import os
        import tempfile
        h = Home(self, old=4, announce=NO_RECEIPTS, committee=False)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "directory.json")
            with open(path, "w") as f:
                json.dump({"constellations": {h.X: h.urls["witnesses"]}}, f)
            out = io.StringIO()
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(cli.main(["--wallet", os.path.join(d, "w"), "--directory", path, "check-home", h.X],
                                          out=out), 0)
        r = json.loads(out.getvalue())
        self.assertTrue(r["exposed"])
        self.assertEqual({n for n, p in r["protections"].items() if p["exposed"]}, {"release-receipts"})
        self.assertEqual([m["missing"] for m in r["members"]], [["release-receipts"]] * 4)


class NoReceipt:
    """A member of a build that stores release certificates and signs no receipt."""

    def __init__(self, inner):
        self.inner = inner

    def __getattr__(self, name):
        if name == "receipt":
            raise AttributeError(name)
        return getattr(self.inner, name)


class Old:
    """A member of a build from before release certificates."""

    def __init__(self, inner):
        self.inner = inner

    def __getattr__(self, name):
        if name in ("unheld", "expire"):
            raise AttributeError(name)
        return getattr(self.inner, name)


class TheWalletWarns(unittest.TestCase):
    def release(self, old: int, kind=None):
        net = Network()
        X = net.create_constellation("x", 4)
        alice, bob = Wallet("alice", net, X, pledge_ttl=10), Wallet("bob", net, X)
        usd = alice.issue("USD", 100)
        net.members[X][:old] = [(kind or Old)(w) for w in net.members[X][:old]]
        released = []
        for _ in range(2):
            refs, outs = alice.payment_outputs(usd, 10, bob.address())
            header, body, _ = alice.prepare(refs, outs)
            alice.authorise(header, body)          # never sent: expires bound nothing
            net.clock.advance(10 + alice.max_skew + 1)
            released.append(alice.unpledge_if_unbound(header["inputs"][0][0]))
        return alice, X, released

    def test_once_when_it_releases_through_the_exposed_path(self):
        with self.assertLogs("sigil.wallet", "WARNING") as logs:
            alice, X, released = self.release(old=2)
        self.assertEqual(released, [True, True])
        self.assertEqual(len(logs.output), 1)
        self.assertEqual(list(alice.release_warnings), [X])

    def test_not_when_it_leaves_a_certificate_or_keeps_the_pledge(self):
        for old, expected in ((0, True), (1, False)):
            alice, _X, released = self.release(old=old)
            self.assertEqual((released[0], alice.release_warnings), (expected, {}), old)

    def test_once_when_the_certificate_stays_bare(self):
        for old in (2, 4):
            with self.subTest(old=old), self.assertLogs("sigil.wallet", "WARNING") as logs:
                alice, X, released = self.release(old=old, kind=NoReceipt)
                self.assertEqual(released, [True, True])
                self.assertEqual(len(logs.output), 1)
                self.assertIn("no final release certificate", alice.release_warnings[X])
                self.assertNotIn("with no release certificate", alice.release_warnings[X])

    def test_one_member_without_receipts_keeps_the_pledge(self):
        alice, _X, released = self.release(old=1, kind=NoReceipt)
        self.assertEqual((released, alice.release_warnings), ([False, False], {}))


if __name__ == "__main__":
    unittest.main()
