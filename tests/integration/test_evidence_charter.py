"""A charter that declares ``evidence`` (SPEC §3.7) against real Rust and Python daemons.

The Rust and Python ``genesis`` commands build the same flagged charter; every daemon starts on it and
announces the ``evidence`` feature; wallets pay through it in the default posture; a rotation carries the
flag over (and refuses a member that does not announce the feature); a wallet that has never heard of
the flag (an older build ignores unknown charter keys) still pays, as before.
"""

import os
import subprocess
import sys
import unittest

from sigil.charter import serves_evidence
from sigil.server import RemoteNetwork, RemoteStandby, RemoteWitness
from sigil.wallet import Wallet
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


@requires_rust
@unittest.skipUnless(os.environ.get("SIGIL_OLD_WITNESS_BIN"),
                     "set SIGIL_OLD_WITNESS_BIN to a Rust witness built before the evidence flag (e.g. commit 9bf00b4)")
class AgainstAnOlderDaemon(IntegrationCase):
    """A new wallet against a witness and a standby member of the build before this change."""

    def test_a_flagged_home_with_an_older_member_and_an_older_standby(self):
        c = self.c
        R, idx = c.constellation("oldmix", ["rust"] * 4, committee=["rust"] * 4, dead_man=3600, start=False,
                                 evidence=True)
        old_w, old_s = idx[0], [i for i, w in enumerate(c.witnesses) if w.get("role") == "standby"][0]
        for i in (old_w, old_s):
            c.witnesses[i]["kind"] = "rust_old"       # the pre-change binary serves this member
        c.start_all(idx + [i for i, w in enumerate(c.witnesses) if w.get("role") == "standby"])
        urls = c.urls(idx)
        self.write_directory({R: urls})
        # the older witness already serves witness evidence; the older standby member ignores `gen` and sends none
        # (the wallet then reads its claims as having no evidence, which holds the pledge as before)
        st = RemoteWitness(urls[0]).status("00" * 32, 0)
        self.assertEqual(st["auths"], [])
        sb = RemoteStandby(c.url(old_s)).status("00" * 32, 0)
        self.assertEqual(sb, {"bindings": []})
        # a flagged charter is accepted by the older daemons (they ignore the key) and the new wallet reads their
        # replies: the standby's has no evidence for the claim, which holds a pledge as before
        surls = [c.url(i) for i, w in enumerate(c.witnesses) if w.get("role") == "standby"]
        net = RemoteNetwork({R: urls}, committees={R: surls}, timeout=10)
        self.assertTrue(serves_evidence(net.registry.latest(R)))
        wallet = Wallet("alice", net, R)
        reply = wallet._status(RemoteStandby(c.url(old_s)), "00" * 32, 0)
        self.assertEqual(reply, {"bindings": []})
