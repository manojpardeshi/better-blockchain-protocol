"""Local testnet creation and persisted configuration."""

import contextlib
import io
import os
import tempfile
import unittest
from unittest.mock import MagicMock, patch

from testnet import up
from testnet.launcher import Testnet


class TestnetConfigTests(unittest.TestCase):
    def test_creation_skips_a_port_reissued_across_constellations(self):
        attempts = []
        for port in (20001, 20001, 20002):
            sock = MagicMock()
            sock.__enter__.return_value = sock
            sock.getsockname.return_value = ("127.0.0.1", port)
            attempts.append(sock)
        # The duplicate remains bound until the replacement has been allocated.
        attempts[2].bind.side_effect = lambda addr: attempts[1].__exit__.assert_not_called()
        with tempfile.TemporaryDirectory() as directory:
            with (patch("testnet.launcher.socket.socket", side_effect=attempts),
                  patch("testnet.launcher._witnessd", side_effect=["", "first", "", "second"])):
                Testnet(directory).create(2, 1)
            saved = Testnet(directory)
            self.assertEqual([w["port"] for w in saved.witnesses], [20001, 20002])
            self.assertEqual(saved.directory(), {"first": ["http://127.0.0.1:20001"],
                                                 "second": ["http://127.0.0.1:20002"]})
        for sock in attempts:
            sock.__exit__.assert_called_once()

    def test_create_rejects_invalid_sizes_without_side_effects(self):
        for constellations, witnesses in ((0, 1), (-1, 1), (1, 0), (1, -1), (1, 129)):
            with self.subTest(constellations=constellations, witnesses=witnesses):
                with tempfile.TemporaryDirectory() as directory:
                    with patch("testnet.launcher._witnessd", side_effect=AssertionError("started keygen")):
                        with self.assertRaises(ValueError):
                            Testnet(directory).create(constellations, witnesses)
                    self.assertEqual(os.listdir(directory), [])

    def test_up_reports_invalid_size_as_usage_error(self):
        with tempfile.TemporaryDirectory() as directory:
            with contextlib.redirect_stderr(io.StringIO()) as stderr:
                with self.assertRaises(SystemExit) as raised:
                    up.main(["--dir", directory, "--constellations", "0"])
            self.assertEqual(raised.exception.code, 2)
            self.assertIn("constellations", stderr.getvalue())
            self.assertEqual(os.listdir(directory), [])


if __name__ == "__main__":
    unittest.main()
