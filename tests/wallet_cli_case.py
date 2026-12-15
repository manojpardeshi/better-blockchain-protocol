"""Shared harness for the wallet-safety tests: witnesses over real HTTP, cli.main in-process."""

import io
import json
import os
import tempfile
import unittest
from contextlib import redirect_stderr
from unittest import mock

from sigil import Network, cli, wallet_store
from sigil.server import WitnessServer

PASS = "correct horse battery staple"


class WalletCase(unittest.TestCase):
    def setUp(self):
        # Cheap KDF for tests; the default's strength is asserted separately.
        p = mock.patch.object(wallet_store, "KDF_LOG_N", 10)
        p.start()
        self.addCleanup(p.stop)
        env = mock.patch.dict(os.environ, {}, clear=False)
        env.start()
        self.addCleanup(env.stop)
        for k in ("SIGIL_WALLET_PASSPHRASE", "SIGIL_WALLET_NEW_PASSPHRASE", "SIGIL_REQUIRE_ENCRYPTION"):
            os.environ.pop(k, None)
        self.sim = Network()
        self.X = self.sim.create_constellation("orion")
        self.servers = [WitnessServer(w).start() for w in self.sim.all_witnesses(self.X)]
        self.addCleanup(lambda: [s.stop() for s in self.servers])
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = tmp.name
        self.directory = os.path.join(self.d, "directory.json")
        with open(self.directory, "w") as f:
            json.dump({"constellations": {self.X: [s.url for s in self.servers]}}, f)
        self.pwfile = self.path("pw.txt")
        with open(self.pwfile, "w") as f:
            f.write(PASS + "\n")

    def path(self, name):
        return os.path.join(self.d, name)

    def run_cli(self, who, *argv, ok=True, offline=False, passphrase=True, wallet=None):
        out, err = io.StringIO(), io.StringIO()
        pre = ["--wallet", wallet or self.path(who)]
        if not offline:
            pre += ["--directory", self.directory]
        if passphrase is True:
            pre += ["--passphrase-file", self.pwfile]
        with redirect_stderr(err):
            code = cli.main([*pre, *argv], out=out)
        self.assertEqual(code == 0, ok, err.getvalue() + out.getvalue())
        return json.loads(out.getvalue()) if ok else json.loads(err.getvalue())

    def address_file(self, who):
        addr = self.run_cli(who, "address")
        p = self.path(f"{who}-addr-{addr['salt'][:8]}.json")
        with open(p, "w") as f:
            json.dump(addr, f)
        return p

    def pay(self, src, dst, asset, amount, name="pay.json"):
        out = self.path(name)
        self.run_cli(src, "pay", self.address_file(dst), asset, str(amount), "--out", out)
        return out

    def keys_file(self, who):
        return os.path.join(self.path(who), wallet_store.KEYS)
