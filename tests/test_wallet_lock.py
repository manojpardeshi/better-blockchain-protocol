"""The wallet directory lock: exclusive for state-changing commands, released on death."""

import os
import signal
import subprocess
import sys
import threading
import time

from sigil import wallet_store
from tests.wallet_cli_case import WalletCase

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class LockTests(WalletCase):
    def setUp(self):
        super().setUp()
        self.run_cli("a", "init", "--home", self.X)

    def test_second_state_changing_command_is_refused(self):
        with wallet_store.wallet_lock(self.path("a")):
            err = self.run_cli("a", "address", ok=False)
            self.assertEqual(err["error"], "WalletBusy")
            self.assertIn("another state-changing command", err["message"])
            for cmd in (["trust", self.X], ["backup", "--out", self.path("b.tar")]):
                self.assertEqual(self.run_cli("a", *cmd, ok=False)["error"], "WalletBusy")
            # read-only commands take no lock
            self.run_cli("a", "balance", offline=True, passphrase=False)
            self.run_cli("a", "pending", offline=True, passphrase=False)
        self.run_cli("a", "address")

    def test_lock_timeout_waits_for_the_holder(self):
        lock = wallet_store.wallet_lock(self.path("a"))
        lock.__enter__()
        threading.Timer(0.5, lambda: lock.__exit__()).start()
        t = time.monotonic()
        out = self.run_cli_lock("a", "5")
        self.assertGreater(time.monotonic() - t, 0.3)
        self.assertIn("salt", out)

    def run_cli_lock(self, who, timeout):
        import io
        from contextlib import redirect_stderr
        from sigil import cli
        import json
        out, err = io.StringIO(), io.StringIO()
        with redirect_stderr(err):
            code = cli.main(["--wallet", self.path(who), "--directory", self.directory, "--passphrase-file",
                             self.pwfile, "--lock-timeout", timeout, "address"], out=out)
        self.assertEqual(code, 0, err.getvalue())
        return json.loads(out.getvalue())

    def test_lock_released_after_sigkill_of_holder(self):
        code = ("import sys,time; from sigil import wallet_store as w\n"
                "l=w.wallet_lock(sys.argv[1]); l.__enter__(); print('held', flush=True); time.sleep(60)")
        p = subprocess.Popen([sys.executable, "-c", code, self.path("a")], cwd=ROOT, stdout=subprocess.PIPE, text=True)
        self.addCleanup(p.stdout.close)
        self.addCleanup(p.kill)
        self.assertEqual(p.stdout.readline().strip(), "held")
        self.assertEqual(self.run_cli("a", "address", ok=False)["error"], "WalletBusy")
        p.send_signal(signal.SIGKILL)
        p.wait()
        self.assertTrue(os.path.exists(os.path.join(self.path("a"), wallet_store.LOCK)))  # stale file remains
        self.run_cli("a", "address")                                                     # ... and does not matter

    def test_concurrent_commands_in_threads_one_wins(self):
        results = []

        def go():
            try:
                with wallet_store.wallet_lock(self.path("a")):
                    time.sleep(0.5)
                    results.append("ok")
            except wallet_store.WalletBusy:
                results.append("busy")

        ts = [threading.Thread(target=go) for _ in range(3)]
        [t.start() for t in ts]
        [t.join() for t in ts]
        self.assertEqual(sorted(results), ["busy", "busy", "ok"])
