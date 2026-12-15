"""Stamp desks for integration tests: one ``sigil.deskd`` process per stamp-selling witness.

``DeskFleet`` takes a stamped constellation that is created but not started (``constellation(..., start=False)``)
and a started, unstamped home constellation where the desks are paid. ``setup()`` creates every desk (wallet,
key, database), gives each witness its ``--stamp-token`` and ``--desk-config``, starts the witnesses, then the
desks. It starts only processes of its own, and ``stop()`` kills only those.
"""

import json
import os
import signal
import subprocess
import sys
import urllib.request

from tests.integration.compat_harness import free_port, write_token
from tests.integration.harness import ROOT, _env, poll


class DeskFleet:
    def __init__(self, case, S: str, sidx: list, home: str, directory: str, asset: str, price: int = 5, *, run_directory: str | None = None,
                 starter_count: int = 3, extra_env: dict | None = None, max_batch: int = 64):
        self.case, self.c, self.S, self.sidx, self.home = case, case.c, S, sidx, home
        self.directory, self.asset, self.price = directory, asset, price
        self.run_directory = run_directory or directory   # init needs only the home; run also S (to trust it)
        self.starter_count, self.max_batch, self.extra_env = starter_count, max_batch, extra_env or {}
        self.dir = os.path.join(case.tmp, "desks")
        os.makedirs(self.dir, exist_ok=True)
        self.token, self.token_file = write_token(self.dir)
        self.passphrase_file = os.path.join(self.dir, "passphrase")
        with open(self.passphrase_file, "w") as f:
            f.write("desk-passphrase\n")
        os.chmod(self.passphrase_file, 0o600)
        self.desks: dict[int, dict] = {}
        self.procs: dict[int, subprocess.Popen] = {}
        case.addCleanup(self.stop)

    def _run(self, *args) -> str:
        p = subprocess.run([sys.executable, "-m", "sigil.deskd", *args], cwd=ROOT, env=_env(), capture_output=True,
                           text=True, timeout=120)
        if p.returncode != 0:
            raise AssertionError(f"deskd {' '.join(args)}\nstdout: {p.stdout}\nstderr: {p.stderr}")
        return p.stdout

    def setup(self) -> None:
        for i in self.sidx:
            name, port = f"desk-{i}", free_port()
            d = {"name": name, "port": port, "url": f"http://127.0.0.1:{port}", "wallet": os.path.join(self.dir, name),
                 "key": os.path.join(self.dir, f"{name}.key"), "db": os.path.join(self.dir, f"{name}.db"),
                 "log": os.path.join(self.dir, f"{name}.log"), "config": os.path.join(self.dir, f"{name}.json")}
            out = json.loads(self._run(
                "init", "--wallet", d["wallet"], "--directory", self.directory, "--home", self.home, "--key", d["key"],
                "--db", d["db"], "--public-url", d["url"], "--price", f"{self.asset}:{self.price}",
                "--max-batch", str(self.max_batch), "--passphrase-file", self.passphrase_file))
            with open(d["config"], "w") as f:
                json.dump(out["desk"], f)
            self.desks[i] = d
            self.c.witnesses[i]["args"] += ["--stamp-token", self.token_file, "--desk-config", d["config"]]
        self.c.start_all(self.sidx)
        for i in self.sidx:
            self.start_desk(i)

    def command(self, i: int) -> list:
        d = self.desks[i]
        return [sys.executable, "-m", "sigil.deskd", "run", "--wallet", d["wallet"], "--directory", self.run_directory,
                "--key", d["key"], "--db", d["db"], "--public-url", d["url"], "--price", f"{self.asset}:{self.price}",
                "--max-batch", str(self.max_batch), "--passphrase-file", self.passphrase_file,
                "--witness", self.c.url(i), "--witness-token", self.token_file, "--port", str(d["port"]),
                "--starter-count", str(self.starter_count), "--trust", self.S]

    def start_desk(self, i: int, env: dict | None = None) -> None:
        d = self.desks[i]
        with open(d["log"], "a") as log:
            self.procs[i] = subprocess.Popen(self.command(i), cwd=ROOT, env={**_env(), **self.extra_env, **(env or {})},
                                             stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        self.wait_ready(i)

    def wait_ready(self, i: int, timeout: float = 30) -> None:
        d = self.desks[i]

        def up():
            p = self.procs[i]
            if p.poll() is not None:
                with open(d["log"], errors="replace") as f:
                    raise AssertionError(f"{d['name']} exited with {p.returncode}:\n{f.read()[-2000:]}")
            try:
                with urllib.request.urlopen(d["url"] + "/v0/desk/info", timeout=1) as r:
                    return json.loads(r.read())["ok"]["pk"] is not None
            except (OSError, ValueError, KeyError):
                return False
        poll(up, timeout=timeout, interval=0.05, what=f"{d['name']} to answer")

    def kill_desk(self, i: int, sig: int = signal.SIGKILL) -> None:
        p = self.procs.pop(i, None)
        if p is None:
            return
        p.send_signal(sig)
        try:
            p.wait(15)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()

    def restart_desk(self, i: int, env: dict | None = None) -> None:
        self.kill_desk(i)
        self.start_desk(i, env)

    def stop(self) -> None:
        for i in list(self.procs):
            self.kill_desk(i)

    def log(self, i: int) -> str:
        with open(self.desks[i]["log"], errors="replace") as f:
            return f.read()
