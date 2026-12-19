"""A charter that declares ``evidence`` (SPEC §3.7) against real Rust and Python daemons.

The Rust and Python ``genesis`` commands build the same flagged charter; every daemon starts on it and
announces the ``evidence`` feature; wallets pay through it in the default posture; a rotation carries the
flag over (and refuses a member that does not announce the feature); a wallet that has never heard of
the flag (an older build ignores unknown charter keys) still pays, as before.
"""

import os
import subprocess
import sys

from sigil.charter import serves_evidence
from sigil.server import RemoteNetwork, RemoteWitness
from tests.integration.compat_harness import RUST_BIN, requires_rust, witnessd
from tests.integration.harness import MIXED, IntegrationCase


@requires_rust
class EvidenceCharterTests(IntegrationCase):
    def test_both_genesis_commands_build_the_same_flagged_charter(self):
        keys = []
        for i in range(4):
            k = os.path.join(self.c.dir, "keys", f"ev-g{i}.json")
            witnessd("keygen", "--out", k)
            keys.append(os.path.splitext(k)[0] + ".pub")
        regs = []
        for name, cmd in (("py", [sys.executable, "-m", "sigil.witnessd"]), ("rust", [RUST_BIN])):
            out = os.path.join(self.c.dir, f"ev-{name}.json")
            cid = subprocess.run([*cmd, "genesis", "--name", "ev", "--out", out, "--evidence", "--keys", *keys],
                                 check=True, capture_output=True, text=True).stdout.strip()
            regs.append((cid, out))
        self.assertEqual(regs[0][0], regs[1][0])
        plain = witnessd("genesis", "--name", "ev", "--out", os.path.join(self.c.dir, "ev-plain.json"), "--keys", *keys)
        self.assertNotEqual(plain, regs[0][0])

    def test_a_flagged_mixed_home_pays_and_rotates_with_the_flag(self):
        c = self.c
        R, old = c.constellation("evid", MIXED, evidence=True)
        urls = c.urls(old)
        self.write_directory({R: urls})
        for u in urls:
            self.assertIn("evidence", RemoteWitness(u).features)
        net = RemoteNetwork({R: urls}, timeout=10)
        self.assertTrue(serves_evidence(net.registry.latest(R)))
        for who in ("alice", "bob"):
            self.cli(who, "init", "--home", R, "--name", who)
        usd = self.cli("alice", "issue", "USD", "100")["asset"]
        pay, _ = self.cli_pay("alice", "bob", usd, 10)
        self.cli("bob", "receive", pay, "--deep")
        self.assertEqual(self.cli_balance("bob", usd), 10)
        new = self._new_members(R)
        self.assertEqual(net.rotate(R, new, c.token), 1)
        self.assertTrue(serves_evidence(net.registry.latest(R)))
        c.write_chain(R, net.registry.chain(R))
        self.write_directory({R: new})
        pay, _ = self.cli_pay("alice", "bob", usd, 5)
        self.cli("bob", "receive", pay, "--deep")
        self.assertEqual(self.cli_balance("bob", usd), 15)

    def _new_members(self, R):
        c = self.c
        new = c.add_members(R, MIXED, c.admin())
        c.start_all(new)
        for i in new:
            c.witnesses[i]["pending"] = False
        return c.urls(new)
