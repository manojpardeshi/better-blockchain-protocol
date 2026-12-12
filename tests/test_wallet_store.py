"""Failure handling for the wallet's atomic file writer."""

import errno
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from sigil import wallet_store


class AtomicWriteTests(unittest.TestCase):
    def test_mode_failure_closes_temp_file_and_preserves_destination(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "state.json"
            path.write_text("previous")
            with patch.object(os, "fchmod", side_effect=PermissionError("mode denied")) as chmod:
                with self.assertRaisesRegex(PermissionError, "mode denied"):
                    wallet_store._atomic_write(str(path), "replacement")
            fd, _ = chmod.call_args.args
            with self.assertRaises(OSError) as closed:
                os.fstat(fd)
            self.assertEqual(closed.exception.errno, errno.EBADF)
            self.assertEqual(path.read_text(), "previous")
            self.assertEqual(list(path.parent.iterdir()), [path])
