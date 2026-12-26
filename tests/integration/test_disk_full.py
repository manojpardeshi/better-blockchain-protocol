"""A witness on a filling disk, as a real process on a real (tmpfs) filesystem (root only).

While the disk is full no witness may answer a vote it has not stored. The Python daemon refuses
the request and, once space returns, serves again in the same process, without a restart. The Rust
daemon aborts at the first failed commit (in-memory state would otherwise be ahead of the disk) and
a supervisor starts it again on the same store; after a restart it serves, and what it had answered
before is still there. Unit-level fault injection at every write point of the Python store is
``tests/test_store_full.py``.
"""

import os
import subprocess
import time
import unittest

from tests.integration.harness import IntegrationCase, poll


def _can_mount(path: str) -> bool:
    os.makedirs(path, exist_ok=True)
    r = subprocess.run(["mount", "-t", "tmpfs", "-o", "size=64k", "probe", path], capture_output=True)
    if r.returncode == 0:
        subprocess.run(["umount", path], capture_output=True)
    return r.returncode == 0


class DiskFullTests(IntegrationCase):
    kind = "python"
    size_kib = 2048

    def setUp(self):
        super().setUp()
        self.mnt = os.path.join(self.tmp, "full")
        if not _can_mount(self.mnt):
            self.skipTest("cannot mount a tmpfs (needs root)")
        self.A, self.idx = self.c.constellation("lyra", [self.kind, "python", "python", "python"], start=False)
        self.victim_idx = self.idx[0]
        v = self.c.witnesses[self.victim_idx]
        subprocess.run(["mount", "-t", "tmpfs", "-o", f"size={self.size_kib}k", "victim", self.mnt], check=True)
        self.addCleanup(subprocess.run, ["umount", "-l", self.mnt], capture_output=True)
        v["store"] = os.path.join(self.mnt, os.path.basename(v["store"]))
        self.c.start_all(self.idx)
        self.write_directory(self.c.directory())
        for who in ("alice", "bob"):
            self.cli(who, "init", "--home", self.A, "--name", who)

    def fill(self) -> None:
        with open(os.path.join(self.mnt, "filler"), "ab") as f:
            try:
                while True:
                    f.write(b"\0" * 4096)
                    f.flush()
            except OSError:
                pass

    def free(self) -> None:
        os.remove(os.path.join(self.mnt, "filler"))

    def victim_status(self, sigil: str):
        w = next(x for x in self.net().witnesses(self.A) if x.url == self.c.url(self.victim_idx))
        return w.status(sigil)["tid"]

    def held(self, who: str) -> list:
        return [h["sigil"] for h in self.load_wallet(who).holdings.values()]

    def pay(self, usd: str, name: str) -> list:
        """alice pays bob 1 (three of four witnesses are enough); returns the sigils it spent."""
        spent = self.held("alice")
        self.cli("alice", "pay", self.address_file("bob"), usd, 1, "--out", self.file(name))
        return spent

    def test_refuses_then_serves_again(self):
        usd = self.cli("alice", "issue", "USD", "500")["asset"]
        spent = self.pay(usd, "p0.json")
        self.assertIsNotNone(self.victim_status(spent[0]))       # healthy: it voted
        pid = self.c.procs[self.victim_idx].pid
        self.fill()
        spent = self.pay(usd, "p1.json")                          # the other three carry it
        if self.kind == "python":
            self.assertEqual(self.c.procs[self.victim_idx].pid, pid)
            self.assertIsNone(self.victim_status(spent[0]), "a vote was answered that cannot have been stored")
        else:
            poll(lambda: self.c.procs[self.victim_idx].poll() is not None, 10, what="the daemon to abort")
            self.assertNotEqual(self.c.procs[self.victim_idx].returncode, 0)
        self.free()
        if self.kind != "python":
            self.c.restart(self.victim_idx)
        time.sleep(1)
        spent = self.pay(usd, "p2.json")
        self.assertIsNotNone(self.victim_status(spent[0]), "the witness did not serve again after space returned")
        if self.kind == "python":
            self.assertEqual(self.c.procs[self.victim_idx].pid, pid, "it needed a restart to recover")


class DiskFullRustTests(DiskFullTests):
    kind = "rust"
    size_kib = 4096


if __name__ == "__main__":
    unittest.main()
