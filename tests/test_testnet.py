"""A real multi-process testnet: every witness is its own ``sigil.witnessd`` process.

Wallets reach the witnesses only over HTTP, through ``RemoteNetwork`` built
from the testnet's directory.json. The crash harness SIGKILLs a witness
while payments are running, restarts it on the same store and port, and
checks that it remembers every vote it gave (durability across a real
process crash, SPEC §5).
"""

import io
import json
import os
import shutil
import signal
import socket
import tempfile
import threading
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from sigil import Wallet, model
from sigil.server import RemoteNetwork, RemoteWitness
from tests.swapwarn import atomic_swap_quiet as atomic_swap
from sigil.witness import Conflict, Rejected
from testnet import Testnet
from testnet.launcher import _runs
from tests.stamp_tools import operator_buy_stamps
from tests.test_security import manual_spend


def _testnet(case, constellations: int, witnesses: int, **kw) -> Testnet:
    """Create and start a testnet that is torn down (SIGKILL) even if the test fails."""
    tmp = tempfile.mkdtemp(prefix="sigil-testnet-")
    tn = Testnet(tmp)
    case.addClassCleanup(shutil.rmtree, tmp, ignore_errors=True)
    case.addClassCleanup(tn.stop_all, signal.SIGKILL)
    tn.create(constellations, witnesses, **kw)
    tn.start_all()
    return tn


class TestnetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tn = _testnet(cls, constellations=2, witnesses=4)
        cls.X, cls.Y = list(cls.tn.directory())

    def network(self) -> RemoteNetwork:
        return RemoteNetwork(self.tn.directory(), timeout=3)

    def test_files_and_key_permissions(self):
        for w in self.tn.witnesses:
            self.assertEqual(os.stat(w["key"]).st_mode & 0o777, 0o600)
        net = self.network()
        for cid in (self.X, self.Y):
            self.assertEqual(len(net.registry.latest(cid)["witnesses"]), 4)
            self.assertEqual(len(net.witnesses(cid)), 4)

    def test_issue_pay_and_swap_across_constellations(self):
        net = self.network()
        alice, bob = Wallet("alice", net, self.X), Wallet("bob", net, self.Y)
        usd, gold = alice.issue("USD", 1_000), bob.issue("GOLD", 10)
        alice.pay(bob, usd, 300)                        # the parcel moves from X to Y
        self.assertEqual((alice.balance(usd), bob.balance(usd)), (700, 300))
        atomic_swap(alice, usd, 100, bob, gold, 2)      # inputs in both constellations
        self.assertEqual((alice.balance(usd), alice.balance(gold)), (600, 2))
        self.assertEqual((bob.balance(usd), bob.balance(gold)), (400, 8))

    def test_crash_restart_keeps_votes_and_payments_continue(self):
        tn, victim = self.tn, 0                          # witness 0 of constellation X
        self.assertEqual(tn.witnesses[victim]["cid"], self.X)
        net = self.network()
        alice, bob, carol = (Wallet(n, net, self.X) for n in ("alice", "bob", "carol"))
        usd = alice.issue("USD", 1_000)

        # The victim votes for one spend of carol's coin before it crashes.
        coin = carol.issue("C", 5)
        refs, _ = carol.select(coin, 5)
        b, a = bob.address(), alice.address()
        *_, r1 = manual_spend(carol, refs, [model.parcel(self.X, coin, 5, b["lock"], b["salt"])])
        *_, r2 = manual_spend(carol, refs, [model.parcel(self.X, coin, 5, a["lock"], a["salt"])])
        client = RemoteWitness(tn.url(victim), timeout=3)
        vote = client.spend(r1[0])

        # SIGKILL the victim from another thread while payments are in flight.
        started, killed = threading.Event(), threading.Event()

        def killer():
            started.wait(30)
            tn.kill(victim, signal.SIGKILL)
            killed.set()

        t = threading.Thread(target=killer, daemon=True)
        t.start()
        after_kill = 0
        for i in range(40):
            alice.pay(bob, usd, 1)                       # must never fail: f=1 is tolerated
            bob.pay(alice, usd, 1)
            if i == 1:
                started.set()
            if killed.is_set():
                after_kill += 1
                if after_kill >= 3:
                    break
        t.join(10)
        self.assertGreaterEqual(after_kill, 3, "payments did not continue with a witness down")
        with self.assertRaises(Rejected):
            client.status(vote["sigil"])                 # really gone

        tn.start(victim)
        tn.wait_ready(victim)

        # Same vote again, byte for byte, and the conflicting spend is refused.
        self.assertEqual(client.spend(r1[0]), vote)
        with self.assertRaises(Conflict) as ctx:
            client.spend(r2[0])
        self.assertEqual(ctx.exception.vote, vote)

        # Every vote of the victim's that went into a seal before the crash is remembered.
        pk = RemoteWitness(tn.url(victim)).pk
        remembered = 0
        for seal in list(alice.dossier.seals.values()) + list(bob.dossier.seals.values()):
            for v in seal["votes"]:
                if v["witness"] == pk:
                    held = {(x["tid"], x["sig"]) for x in client.status(seal["sigil"])["votes"]}
                    self.assertIn((seal["tid"], v["sig"]), held)
                    remembered += 1
        self.assertGreater(remembered, 0)

        # Payments go on with the restarted witness voting again.
        net.down.clear()
        tid = alice.pay(bob, usd, 5)
        sealed_by = {v["witness"] for s in alice.dossier.seals.values() if s["tid"] == tid for v in s["votes"]}
        self.assertIn(pk, sealed_by)


class StampedTestnetTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tn = _testnet(cls, constellations=1, witnesses=1, stamps=True)
        (cls.X,) = cls.tn.directory()

    def test_stamp_key_survives_restart_and_sigterm_is_graceful(self):
        tn = self.tn
        net = RemoteNetwork(tn.directory(), timeout=3)
        alice, bob = Wallet("alice", net, self.X), Wallet("bob", net, self.X)
        coin = alice.issue("C", 10)
        operator_buy_stamps(alice, self.X, 2, tn.stamp_token())
        alice.pay(bob, coin, 1)
        public = RemoteWitness(tn.url(0)).stamps.public

        tn.kill(0, signal.SIGKILL)
        tn.start(0)
        tn.wait_ready(0)
        self.assertEqual(RemoteWitness(tn.url(0)).stamps.public, public)
        alice.pay(bob, coin, 1)                           # a stamp bought before the crash
        self.assertEqual(bob.balance(coin), 2)

        p = tn.procs[0]
        tn.kill(0, signal.SIGTERM)
        self.assertEqual(p.returncode, 0)
        with open(tn.witnesses[0]["log"]) as f:
            self.assertTrue(f.read().rstrip().endswith("stopped"))


class DeskTestnetTests(unittest.TestCase):
    """``stamps=True`` on two constellations: an unstamped payment home and a stamped constellation, a desk per witness."""

    @classmethod
    def setUpClass(cls):
        cls.tn = _testnet(cls, constellations=2, witnesses=2, stamps=True)
        cls.H, cls.S = list(cls.tn.directory())

    def info(self, url, path):
        import urllib.request
        with urllib.request.urlopen(url + path, timeout=3) as r:
            return json.loads(r.read())["ok"]

    def test_every_stamped_witness_has_a_desk_it_advertises(self):
        tn = self.tn
        self.assertEqual([w["cid"] for w in tn.witnesses if w.get("desk")], [self.S, self.S])
        self.assertEqual(tn.desks(), [2, 3])
        self.assertFalse(any(tn.witnesses[i].get("stamps") for i in (0, 1)), "the payment home is unstamped")
        for i in tn.desks():
            d = tn.witnesses[i]["desk"]
            advert = self.info(tn.url(i), "/v0/info")["desk"]
            self.assertEqual(advert["url"], d["url"])
            desk = self.info(d["url"], "/v0/desk/info")
            self.assertEqual((desk["pk"], desk["payment_home"], desk["constellation"]), (advert["pk"], self.H, self.S))
            self.assertEqual(desk["price"], {"asset": tn.desk_state["asset"], "amount": 5})
            self.assertEqual(os.stat(d["key"]).st_mode & 0o777, 0o600)
        self.assertEqual(os.stat(tn.passphrase_file()).st_mode & 0o777, 0o600)

    def test_a_desk_restart_keeps_its_state_and_sigterm_is_graceful(self):
        tn = self.tn
        i = tn.desks()[0]
        d = tn.witnesses[i]["desk"]
        before = self.info(d["url"], "/v0/desk/info")
        tn.kill_desk(i, signal.SIGKILL)
        tn.start_desk(i)
        tn.wait_desk_ready(i)
        self.assertEqual(self.info(d["url"], "/v0/desk/info"), before)
        p = tn.desk_procs[i]
        tn.kill_desk(i, signal.SIGTERM)
        self.assertEqual(p.returncode, 0)
        with open(d["log"]) as f:
            self.assertTrue(f.read().rstrip().endswith("stopped"))
        tn.start_desk(i)
        tn.wait_desk_ready(i)

    def test_state_is_reloaded_and_a_second_start_is_refused(self):
        again = Testnet(self.tn.dir)
        self.assertEqual((again.witnesses, again.desk_state), (self.tn.witnesses, self.tn.desk_state))
        with self.assertRaisesRegex(RuntimeError, "already running"):
            self.tn.start_desk(self.tn.desks()[0])

    def test_the_treasury_holds_the_price_asset_and_can_pay(self):
        tn = self.tn
        net = RemoteNetwork(tn.directory(), timeout=3)
        from sigil import wallet_store
        with open(tn.passphrase_file()) as f:
            pw = f.read().strip()
        treasury = wallet_store.load(tn.desk_state["treasury"], net, pw)
        self.assertEqual(treasury.balance(tn.desk_state["asset"]), 1_000_000)

    def test_a_desk_needs_two_constellations_and_a_price(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(ValueError):
                Testnet(d).create(constellations=1, witnesses=1, stamps=True, desks=True)
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(ValueError):
                Testnet(d).create(constellations=2, witnesses=1, stamps=True, stamp_price=0)
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(ValueError):
                Testnet(d).create(constellations=2, witnesses=1, stamps=False, desks=True)


class TestnetReadinessTests(unittest.TestCase):
    def test_failed_state_write_reaps_new_child_and_preserves_running_witness(self):
        with tempfile.TemporaryDirectory() as directory:
            tn = Testnet(directory)
            tn.create(constellations=1, witnesses=2)
            state = Path(tn.state_path)
            try:
                tn.start(0)
                tn.wait_ready(0)
                tn.init_store(1)   # the one-time store creation also saves state; keep it out of the failing window
                previous = state.read_bytes()
                launched = []

                def disk_full(_fd):
                    launched.append(tn.procs[1])
                    raise OSError("disk full")

                with mock.patch("os.fsync", side_effect=disk_full):
                    with self.assertRaisesRegex(OSError, "disk full"):
                        tn.start(1, detach=True)

                self.assertEqual(state.read_bytes(), previous)
                self.assertEqual(Testnet(directory).witnesses, tn.witnesses)
                self.assertIsNone(tn.procs[0].poll())
                self.assertNotIn(1, tn.procs)
                child, = launched
                self.assertIsNotNone(child.returncode)
            finally:
                tn.stop_all(signal.SIGKILL)

    def test_persistent_save_failure_during_bulk_start_reaps_all_children(self):
        with tempfile.TemporaryDirectory() as directory:
            tn = Testnet(directory)
            tn.create(constellations=1, witnesses=3)
            replace = os.replace
            launched = []

            def fail_third(src, dst):
                if launched:
                    raise OSError("cannot publish cleanup")
                if len(tn.procs) == 3:
                    launched.extend(tn.procs.values())
                    raise OSError("cannot publish third witness")
                replace(src, dst)

            try:
                with mock.patch("os.replace", side_effect=fail_third):
                    with self.assertRaisesRegex(OSError, "cannot publish third witness"):
                        tn.start_all(detach=True)
                self.assertFalse(tn.procs)
                self.assertEqual(len(launched), 3)
                self.assertTrue(all(child.returncode is not None for child in launched))
                # Cleanup could not be written; the last complete state is readable.
                self.assertEqual([w["pid"] for w in Testnet(directory).witnesses],
                                 [launched[0].pid, launched[1].pid, None])
            finally:
                tn.stop_all(signal.SIGKILL)

    def test_start_all_cleans_up_after_a_later_launch_fails(self):
        with tempfile.TemporaryDirectory(prefix="sigil-testnet-start-") as directory:
            tn = Testnet(directory)
            tn.create(constellations=1, witnesses=2)
            original_start = tn.start

            def fail_second(i, *, detach=False):
                if i == 1:
                    raise OSError("cannot launch witness")
                original_start(i, detach=detach)

            try:
                with mock.patch.object(tn, "start", side_effect=fail_second):
                    with self.assertRaisesRegex(OSError, "cannot launch witness"):
                        tn.start_all()
                self.assertEqual([w["pid"] for w in tn.witnesses], [None, None])
                self.assertFalse(tn.procs)
            finally:
                tn.stop_all(signal.SIGKILL)

    def test_start_all_cleans_up_witnesses_after_readiness_failure(self):
        with tempfile.TemporaryDirectory(prefix="sigil-testnet-start-") as directory:
            tn = Testnet(directory)
            tn.create(constellations=1, witnesses=2)
            with socket.socket() as occupied:
                occupied.bind(("127.0.0.1", 0))
                occupied.listen()
                tn.witnesses[1]["port"] = occupied.getsockname()[1]
                try:
                    with self.assertRaisesRegex(RuntimeError, "Address already in use"):
                        tn.start_all(timeout=5)
                    self.assertEqual([w["pid"] for w in tn.witnesses], [None, None])
                    self.assertFalse(tn.procs)
                    reopened = Testnet(directory)
                    self.assertEqual([w["pid"] for w in reopened.witnesses], [None, None])
                finally:
                    tn.stop_all(signal.SIGKILL)

    def test_start_refuses_to_replace_a_live_witness_pid(self):
        with tempfile.TemporaryDirectory(prefix="sigil-testnet-start-") as directory:
            tn = Testnet(directory)
            tn.create(constellations=1, witnesses=1)
            tn.start_all()
            reopened = Testnet(directory)
            try:
                pid = tn.witnesses[0]["pid"]
                with self.assertRaisesRegex(RuntimeError, "already running"):
                    tn.start(0)
                with self.assertRaisesRegex(RuntimeError, "already running"):
                    reopened.start(0)
                self.assertEqual(tn.witnesses[0]["pid"], pid)
                self.assertEqual(reopened.witnesses[0]["pid"], pid)
                self.assertIsNone(tn.procs[0].poll())
                with self.assertRaisesRegex(RuntimeError, "already running"):
                    tn.start_all()
                self.assertIsNone(tn.procs[0].poll())

                tn.kill(0, signal.SIGKILL)
                reopened.start(0)  # its saved PID is stale, so restart is allowed
                reopened.wait_ready(0)
            finally:
                tn.stop_all(signal.SIGKILL)
                reopened.stop_all(signal.SIGKILL)

    def test_wait_ready_reports_daemon_log_if_startup_fails(self):
        with tempfile.TemporaryDirectory(prefix="sigil-testnet-ready-") as d:
            tn = Testnet(d)
            tn.create(constellations=1, witnesses=1)
            with socket.socket() as occupied:
                occupied.bind(("127.0.0.1", 0))
                occupied.listen()
                tn.witnesses[0]["port"] = occupied.getsockname()[1]
                try:
                    tn.start(0)
                    with self.assertRaisesRegex(RuntimeError, "Address already in use") as ctx:
                        tn.wait_ready(0, timeout=5)
                    self.assertIn("orion-0 exited with 1", str(ctx.exception))
                    self.assertIn(tn.url(0), str(ctx.exception))
                finally:
                    tn.stop_all(signal.SIGKILL)

    def test_wait_ready_rejects_another_witness_on_the_port(self):
        with tempfile.TemporaryDirectory(prefix="sigil-testnet-ready-") as d:
            tn = Testnet(d)
            tn.create(constellations=1, witnesses=2)
            try:
                tn.start(0)
                tn.wait_ready(0)
                tn.witnesses[1]["port"] = tn.witnesses[0]["port"]

                # The endpoint is live, but it belongs to witness 0. The old
                # readiness check accepted its nonempty public key for witness 1.
                with self.assertRaisesRegex(RuntimeError, "unexpected identity"):
                    tn.wait_ready(1, timeout=2)

                original_cid = tn.witnesses[0]["cid"]
                tn.witnesses[0]["cid"] = "0" * 64
                with self.assertRaisesRegex(RuntimeError, "unexpected identity"):
                    tn.wait_ready(0, timeout=2)  # right key, wrong constellation
                tn.witnesses[0]["cid"] = original_cid

                tn.start(1)  # cannot bind the already occupied port
                with self.assertRaises(RuntimeError):
                    tn.wait_ready(1, timeout=2)
            finally:
                tn.stop_all(signal.SIGKILL)


class DetachedProcessIdentityTests(unittest.TestCase):
    def test_reopened_launcher_stops_its_detached_witness(self):
        with tempfile.TemporaryDirectory() as directory:
            original = Testnet(directory)
            original.create(constellations=1, witnesses=1)
            original.start_all(detach=True)
            try:
                detached = Testnet(directory)
                witness = detached.witnesses[0]
                self.assertTrue(_runs(witness["pid"], witness["store"]))
                detached.stop_all()
                self.assertIsNone(detached.witnesses[0]["pid"])
            finally:
                original.stop_all(signal.SIGKILL)

    def test_linux_cmdline_requires_exact_module_and_store_argument(self):
        store = "/tmp/sigil testnet/data/orion-0.db"

        def matches(argv):
            data = b"\0".join(os.fsencode(arg) for arg in argv) + b"\0"
            with mock.patch("builtins.open", return_value=io.BytesIO(data)):
                return _runs(12345, store)

        command = ["/usr/bin/python3", "-m", "sigil.witnessd", "run",
                   "--store", store, "--host", "127.0.0.1"]
        self.assertTrue(matches(command))
        self.assertFalse(matches([*command[:5], store + ".backup", *command[6:]]))
        self.assertFalse(matches(["/usr/bin/python3", "-m", "other.sigil.witnessd", "run",
                                  "--store", store, "--host", "127.0.0.1"]))
        self.assertFalse(matches(["/usr/bin/python3", "-m", "sigil.witnessd", "run",
                                  "--note", store, "--host", "127.0.0.1"]))

    def test_macos_ps_fallback_uses_store_option_boundary(self):
        store = "/tmp/sigil testnet/data/orion-0.db"

        def matches(command):
            result = SimpleNamespace(returncode=0, stdout=command + "\n")
            with (mock.patch("builtins.open", side_effect=FileNotFoundError),
                  mock.patch("testnet.launcher.os.path.isdir", return_value=False),
                  mock.patch("testnet.launcher.subprocess.run", return_value=result)):
                return _runs(12345, store)

        command = ("/usr/bin/python3 -m sigil.witnessd run --key key.json "
                   f"--store {store} --host 127.0.0.1 --port 7000")
        self.assertTrue(matches(command))
        self.assertFalse(matches(command.replace(store, store + ".backup")))
        self.assertFalse(matches(command.replace(" -m sigil.witnessd run ",
                                                 " -m unrelated.sigil.witnessd run ")))

    def test_detached_pid_is_rechecked_before_forced_kill(self):
        with tempfile.TemporaryDirectory() as directory:
            tn = Testnet(directory)
            tn.witnesses = [{"pid": 12345, "store": "/tmp/sigil-store.db"}]
            with (mock.patch("testnet.launcher._runs", side_effect=[True, False]) as identity,
                  mock.patch("testnet.launcher._alive", return_value=True),
                  mock.patch("testnet.launcher.time.monotonic", side_effect=[0.0, 11.0]),
                  mock.patch("testnet.launcher.os.kill") as send):
                tn.kill(0, signal.SIGTERM, timeout=10)
            self.assertEqual(identity.call_count, 2)
            send.assert_called_once_with(12345, signal.SIGTERM)
            self.assertIsNone(tn.witnesses[0]["pid"])

    def test_detached_process_still_gets_forced_kill_when_identity_matches(self):
        with tempfile.TemporaryDirectory() as directory:
            tn = Testnet(directory)
            tn.witnesses = [{"pid": 12345, "store": "/tmp/sigil-store.db"}]
            with (mock.patch("testnet.launcher._runs", return_value=True),
                  mock.patch("testnet.launcher._alive", return_value=True),
                  mock.patch("testnet.launcher.time.monotonic", side_effect=[0.0, 11.0]),
                  mock.patch("testnet.launcher.os.kill") as send):
                tn.kill(0, signal.SIGTERM, timeout=10)
            self.assertEqual(send.call_args_list, [mock.call(12345, signal.SIGTERM),
                                                   mock.call(12345, signal.SIGKILL)])


if __name__ == "__main__":
    unittest.main()
