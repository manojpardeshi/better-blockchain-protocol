"""A chaos process whose port was taken between the pick and the start moves instead of failing the run.

Seen in a ``--stamps`` run (seed 30) while a second chaos loop shared the machine: the Byzantine double of the
stamped home exited with ``[Errno 98] Address already in use`` at set-up and the run ended as a harness anomaly,
because ``ChaosCluster.wait_ready`` raised on any exit. ``free_port`` only says a port was free when asked; the
same window opens after every kill, until the restart. ``wait_ready`` now moves a process that exited on a taken
port (and its operator port) to a fresh one, points its proxies at it, and starts it again; anything else that
makes a process exit is still an error.
"""

import os
import socket
import tempfile
import unittest
import urllib.request

from tests.integration.chaos import invariants
from tests.integration.chaos.cluster import RUST_BIN, ChaosCluster

KINDS = ["python", "python", "python", "python"]


class PortConflict(unittest.TestCase):
    def cluster(self, directory):
        c = ChaosCluster(directory, invariants.Observer(), 7, skew_so=None, client_timeout=2)
        self.addCleanup(c.teardown)
        return c

    def blocker(self, port):
        s = socket.socket()
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)   # past TIME_WAIT; a listener still blocks every binder
        s.bind(("127.0.0.1", port))
        s.listen()
        self.addCleanup(s.close)
        return s

    def test_a_first_start_on_a_taken_port_moves_and_the_proxy_follows(self):
        with tempfile.TemporaryDirectory() as d:
            c = self.cluster(d)
            cid = c.create("x", KINDS)
            idx = c.indices(cid)
            taken = c.witnesses[idx[1]]["port"]
            self.blocker(taken)       # without SO_REUSEADDR and listening: nobody can bind it
            c.start_all(only=idx)
            self.assertEqual(c.moved_ports, 1)
            self.assertNotEqual(c.witnesses[idx[1]]["port"], taken)
            for i in idx:             # every process answers through its proxy
                with urllib.request.urlopen(c.url(i) + "/v0/info", timeout=5) as r:
                    self.assertTrue(r.read())

    def test_a_restart_after_a_kill_whose_port_was_taken_in_the_meantime_moves_too(self):
        with tempfile.TemporaryDirectory() as d:
            c = self.cluster(d)
            cid = c.create("x", KINDS)
            idx = c.indices(cid)
            c.start_all(only=idx)
            i = idx[2]
            old = c.witnesses[i]["port"]
            c.kill(i)
            self.blocker(old)
            self.assertTrue(c.restart(i))
            self.assertEqual(c.moved_ports, 1)
            self.assertNotEqual(c.witnesses[i]["port"], old)
            with urllib.request.urlopen(c.url(i) + "/v0/info", timeout=5) as r:
                self.assertTrue(r.read())

    @unittest.skipUnless(os.path.exists(RUST_BIN), "no Rust witness")
    def test_the_rust_witness_is_moved_as_well(self):
        with tempfile.TemporaryDirectory() as d:
            c = self.cluster(d)
            cid = c.create("x", ["rust", "rust", "python", "python"])
            idx = c.indices(cid)
            self.blocker(c.witnesses[idx[0]]["port"])
            c.start_all(only=idx)
            self.assertEqual(c.moved_ports, 1)

    def test_another_reason_to_exit_is_still_an_error(self):
        with tempfile.TemporaryDirectory() as d:
            c = self.cluster(d)
            cid = c.create("x", KINDS)
            idx = c.indices(cid)
            c.witnesses[idx[0]]["args"] += ["--no-such-flag"]
            with self.assertRaises(RuntimeError) as cm:
                c.start_all(only=idx)
            self.assertIn("exited with", str(cm.exception))
            self.assertEqual(c.moved_ports, 0)


if __name__ == "__main__":
    unittest.main()
