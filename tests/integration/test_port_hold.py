"""The integration helpers' port picking (``compat_harness.free_port``, ``Daemon.start``).

Picking a port, closing it and binding it later is a race with every other process on the machine.
These tests pin the two defences: a picked port stays reserved (a plain ``bind`` of it fails and the
function never hands it out twice) while the daemons can still use it, and a daemon whose port was
taken anyway by a process that binds without ``SO_REUSEADDR`` moves on its first start.
"""

import errno
import os
import socket
import unittest
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from tests.integration.compat_harness import (Daemon, free_port, make_tmpdir, new_constellation, port_in_use_error,
                                              release_port, rust_available)
from tests.integration.harness import common


class FreePortHold(unittest.TestCase):
    def test_a_picked_port_is_never_handed_out_twice(self):
        ports = [free_port() for _ in range(300)]
        self.assertEqual(len(set(ports)), len(ports))

    def test_a_picked_port_cannot_be_bound_by_someone_else(self):
        port = free_port()
        with socket.socket() as s:
            with self.assertRaises(OSError) as cm:
                s.bind(("127.0.0.1", port))      # a binder without SO_REUSEADDR (the race this closes)
            self.assertEqual(cm.exception.errno, errno.EADDRINUSE)

    def test_a_daemon_style_server_can_still_listen_on_it(self):
        port = free_port()
        srv = ThreadingHTTPServer(("127.0.0.1", port), BaseHTTPRequestHandler)   # SO_REUSEADDR as the daemons bind
        self.addCleanup(srv.server_close)
        with socket.create_connection(("127.0.0.1", port), timeout=2):
            pass

    def test_in_use_wording(self):
        self.assertTrue(port_in_use_error("OSError: [Errno 98] Address already in use"))
        self.assertTrue(port_in_use_error("Error: Address already in use (os error 98)"))
        self.assertFalse(port_in_use_error("store belongs to witness key X"))


class HeldOnEveryAddress(unittest.TestCase):
    """A daemon told to listen on 0.0.0.0 (the open listener of ``test_admission``, ``bench/interop.py``)
    needs its port free on every local address, not only on 127.0.0.1: clients calling from 127.0.0.2
    (connections they closed, in TIME_WAIT) otherwise took it, six times in a row under load."""

    def assert_taken_everywhere(self, port: int):
        for host in ("127.0.0.1", "127.0.0.2"):
            with self.subTest(host=host), socket.socket() as s:
                with self.assertRaises(OSError) as cm:
                    s.bind((host, port))
                self.assertEqual(cm.exception.errno, errno.EADDRINUSE)

    def test_a_picked_port_is_held_on_every_loopback_address(self):
        port = free_port()
        self.assert_taken_everywhere(port)
        srv = ThreadingHTTPServer(("0.0.0.0", port), BaseHTTPRequestHandler)   # the open listener still can
        self.addCleanup(srv.server_close)

    def test_the_end_to_end_clusters_ports_are_held_too(self):
        c = common.Cluster(make_tmpdir(self, "porthold3"))
        self.assert_taken_everywhere(c._port())


class DaemonFirstStartMoves(unittest.TestCase):
    """A port taken between the pick and the bind, by a binder the hold cannot stop."""

    kinds = ["python"] + (["rust"] if rust_available() else [])

    def test_a_first_start_on_a_taken_port_moves_to_another(self):
        d = make_tmpdir(self, "porthold")
        c = new_constellation(d, "ph", 1)
        for kind in self.kinds:
            with self.subTest(kind=kind):
                blocker = socket.socket()                  # no SO_REUSEADDR: nobody can bind this port at all
                blocker.bind(("127.0.0.1", 0))
                blocker.listen()
                self.addCleanup(blocker.close)
                taken = blocker.getsockname()[1]
                ext = "redb" if kind == "rust" else "db"
                dmn = Daemon(kind, c["keys"][0], c["registry"], c["cid"], os.path.join(d, f"s-{kind}.{ext}"),
                             os.path.join(d, f"{kind}.log"), port=taken)
                self.addCleanup(dmn.stop)
                dmn.start()
                self.assertNotEqual(dmn.port, taken)
                self.assertTrue(dmn.served)
                dmn.stop()
                # A restart keeps its port: a port that was served is not silently moved.
                dmn.start()
                self.assertTrue(dmn.served)

    def test_a_restart_whose_port_was_taken_fails_instead_of_moving(self):
        d = make_tmpdir(self, "porthold2")
        c = new_constellation(d, "ph", 1)
        dmn = Daemon("python", c["keys"][0], c["registry"], c["cid"], os.path.join(d, "s.db"), os.path.join(d, "l.log"))
        self.addCleanup(dmn.stop)
        dmn.start()
        dmn.stop()
        release_port(dmn.port)
        blocker = socket.socket()
        blocker.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)   # past the TIME_WAIT of the daemon's clients
        blocker.bind(("127.0.0.1", dmn.port))
        blocker.listen()
        self.addCleanup(blocker.close)
        with self.assertRaises(RuntimeError):
            dmn.start()


if __name__ == "__main__":
    unittest.main()
