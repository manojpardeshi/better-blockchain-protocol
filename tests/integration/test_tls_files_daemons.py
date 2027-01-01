"""Both daemons at startup with the files of ``tests/tls_file_cases.json``: ``--tls-cert``/``--tls-key``
(witness and standby member) and a standby member's ``--ca-file``. They take and refuse the same files,
with one line naming the file; and ``--ca-file`` is read once, at start."""

import json
import os
import select
import shutil
import subprocess
import time
import unittest
from concurrent.futures import ThreadPoolExecutor

from tests.integration.compat_harness import (ROOT, Daemon, env, free_port, http, make_tmpdir, new_constellation,
                                              requires_rust, write_token)
from tests.tls_pki import Pki

with open(os.path.join(ROOT, "tests", "tls_file_cases.json"), encoding="utf-8") as f:
    ALL = json.load(f)

KINDS = ("rust", "python")


def write(path: str, text: str) -> str:
    with open(path, "wb") as f:
        f.write(text.encode())
    return path


@requires_rust
class TlsFileDaemonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = cls.dir = make_tmpdir(cls, "tlsfiles")
        cls.c = new_constellation(d, "tlsfiles", 4, committee=4, dead_man=3600)
        cls.token, cls.token_file = write_token(d)
        cls.stores = {}
        for kind in KINDS:
            for role, key in (("witness", cls.c["keys"][0]), ("standby", cls.c["committee"][0])):
                dmn = cls.daemon(kind, role, f"template-{kind}-{role}", key=key).init()
                cls.stores[kind, role] = dmn.store

    @classmethod
    def daemon(cls, kind, role, tag, *, key=None, args=()):
        key = key or (cls.c["keys"] if role == "witness" else cls.c["committee"])[0]
        return Daemon(kind, key, cls.c["registry"], cls.c["cid"],
                      os.path.join(cls.dir, f"{tag}.{'redb' if kind == 'rust' else 'db'}"),
                      os.path.join(cls.dir, f"{tag}.log"), role=role, args=list(args))

    def start(self, kind, role, tag, args):
        """Start once: ``(None, "")`` if it listens (then it is stopped), else ``(exit code, output)``."""
        dmn = self.daemon(kind, role, tag, args=args)
        shutil.copy(self.stores[kind, role], dmn.store)
        cmd = dmn.command()
        cmd[cmd.index("--port") + 1] = "0"
        proc = subprocess.Popen(cmd, env=env(), cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL)
        out, deadline = b"", time.monotonic() + 60
        try:
            while b"listening on" not in out:
                if time.monotonic() > deadline:
                    return "hung", out.decode(errors="replace")
                if select.select([proc.stdout], [], [], 1)[0]:
                    chunk = os.read(proc.stdout.fileno(), 4096)
                    if not chunk:
                        return proc.wait(30), out.decode(errors="replace")
                    out += chunk
            return None, ""
        finally:
            proc.kill()
            proc.wait()
            proc.stdout.close()

    def agree(self, runs):
        """``runs``: ``(label, role, args for both, whether it starts, a file a refusal names)``."""
        def one(job):
            i, kind = job
            label, role, args, ok, named = runs[i]
            code, out = self.start(kind, role, f"case-{i}-{role}-{kind}", args)
            if ok:
                return None if code is None else f"{label}, {kind}: refused: {out[-300:]}"
            if code is None or code == "hung":
                return f"{label}, {kind}: taken"
            lines = out.strip().splitlines()
            if len(lines) != 1 or not any(n in lines[0] for n in named):
                return f"{label}, {kind}: unclear refusal: {out[-400:]}"
            return None

        with ThreadPoolExecutor(8) as pool:
            bad = [r for r in pool.map(one, [(i, k) for i in range(len(runs)) for k in KINDS]) if r]
        self.assertFalse(bad, f"{len(bad)} differ:\n" + "\n".join(bad))

    def test_certificate_and_key_files(self):
        runs = []
        for i, case in enumerate(c for c in ALL["cases"] if c["kind"] == "server"):
            cert = write(os.path.join(self.dir, f"s{i}.crt"), case["cert"])
            key = write(os.path.join(self.dir, f"s{i}.key"), case["key"])
            args = ["--tls-cert", cert, "--tls-key", key]
            runs.append((case["name"], "witness", args, case["ok"], (cert, key)))
            if i % 8 == 0 or case["name"] in ("expired certificate", "DSA"):   # the standby member loads them the same way
                runs.append((case["name"], "standby", args, case["ok"], (cert, key)))
        self.agree(runs)

    def test_a_standbys_ca_file(self):
        runs = []
        for i, case in enumerate(c for c in ALL["cases"] if c["kind"] == "ca"):
            ca = write(os.path.join(self.dir, f"ca{i}.pem"), case["text"])
            runs.append((case["name"], "standby", ["--ca-file", ca], case["ok"], (ca,)))
        missing = os.path.join(self.dir, "no-such-ca.pem")
        runs.append(("missing", "standby", ["--ca-file", missing], False, (missing,)))
        self.agree(runs)

    def test_the_ca_file_is_read_once_at_start(self):
        """A member certified by a CA that only ``--ca-file`` names is heard; rewriting the file
        afterwards changes nothing, until a restart."""
        first, second = Pki(self.dir, "first"), Pki(self.dir, "second")
        members = []
        for i, pki in ((1, first), (2, second)):
            cert, key = pki.issue(f"member-{i}")
            m = self.daemon("python", "witness", f"member-{i}", key=self.c["keys"][i],
                            args=["--tls-cert", cert, "--tls-key", key])
            m.init()
            port = free_port("127.0.0.1")
            m.args += ["--port", str(port)]   # the last --port wins
            with open(m.log, "a") as log:
                m.proc = subprocess.Popen(m.command(), env=env(), cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
            self.addCleanup(m.stop)
            self.wait_for(m.log, b"listening on", m.proc)
            members.append(f"https://127.0.0.1:{port}")
        auth = {"Authorization": f"Bearer {self.token}"}
        for kind in KINDS:
            with self.subTest(kind):
                ca = write(os.path.join(self.dir, f"live-{kind}.pem"), first.ca_pem)
                sb = self.daemon(kind, "standby", f"live-{kind}",
                                 args=["--admin-token", self.token_file, "--ca-file", ca])
                shutil.copy(self.stores[kind, "standby"], sb.store)
                sb.initialised = True
                sb.start()
                self.addCleanup(sb.stop)

                def heard(url):
                    code, body, _ = http(sb.url, "/v0/probe", {"urls": [url]}, headers=auth, timeout=30)
                    self.assertEqual(code, 200, body)
                    return body["ok"]["answered"]

                # nothing was probed yet, and the file is replaced before the first probe
                write(ca, second.ca_pem)
                self.assertEqual(heard(members[0]), 1, "the CA of the file as it was at start")
                self.assertEqual(heard(members[1]), 0, "the file was read again")
                sb.stop()
                sb.start()
                self.assertEqual(heard(members[1]), 1, "a restart reads the file again")
                self.assertEqual(heard(members[0]), 0)

    def wait_for(self, log, text, proc):
        deadline = time.monotonic() + 30
        while True:
            with open(log, "rb") as f:
                if text in f.read():
                    return
            self.assertIsNone(proc.poll(), f"exited: {log}")
            self.assertLess(time.monotonic(), deadline, f"not listening: {log}")
            time.sleep(0.05)


if __name__ == "__main__":
    unittest.main()
