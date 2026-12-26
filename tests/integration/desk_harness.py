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

from sigil import wallet_store
from tests.integration.compat_harness import free_port, port_in_use_error, write_token
from tests.integration.harness import MIXED, ROOT, IntegrationCase, _env, poll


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
        for attempt in range(8):
            with open(d["log"], "a") as log:
                self.procs[i] = subprocess.Popen(self.command(i), cwd=ROOT, env={**_env(), **self.extra_env, **(env or {})},
                                                 stdout=log, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
            try:
                self.wait_ready(i)
            except AssertionError as exc:
                # The port was picked at ``setup`` and taken since: on the first start only, move the desk
                # (its URL is in its config, which its witness advertises, so the witness restarts too).
                if d.get("served") or attempt == 7 or not port_in_use_error(str(exc)):
                    raise
                self.procs.pop(i, None)
                d["port"] = free_port()
                d["url"] = f"http://127.0.0.1:{d['port']}"
                with open(d["config"]) as f:
                    cfg = json.load(f)
                cfg["url"] = d["url"]
                with open(d["config"], "w") as f:
                    json.dump(cfg, f)
                self.c.restart(i)
                continue
            d["served"] = True
            return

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


class DeskCase(IntegrationCase):
    """A home constellation H, a stamp-requiring S with one desk per witness, and a CLI wallet ``alice`` at H."""

    PRICE = 5


    def build(self, *, starter_count: int = 3, extra_env: dict | None = None, kinds: list | None = None):
        c = self.c
        self.H, hidx = c.constellation("home", ["python"] * 4)
        home_dir = self.write_directory({self.H: c.urls(hidx)}, path=self.file("home-directory.json"))
        self.write_directory({self.H: c.urls(hidx)})
        self.cli("alice", "init", "--home", self.H, "--name", "alice")
        self.usd = self.cli("alice", "issue", "USD", "1000")["asset"]
        self.S, self.sidx = c.constellation("stamped", kinds or MIXED, extra={"rust": ["--stamps"], "python": ["--stamps"]},
                                            start=False)
        self.write_directory({self.H: c.urls(hidx), self.S: c.urls(self.sidx)})
        self.fleet = DeskFleet(self, self.S, self.sidx, self.H, home_dir, self.usd, self.PRICE,
                               run_directory=self.directory_file,
                               starter_count=starter_count, extra_env=extra_env)
        self.fleet.setup()

    def move_to_stamped(self, who: str, amount: int) -> None:
        """Pay ``who`` an address at S (stamps are needed only to spend what lives at S)."""
        self.cli(who, "trust", self.S)
        addr = self.cli(who, "address", "--home", self.S)
        path = self.file(f"addr-{who}-s.json")
        with open(path, "w") as f:
            json.dump(addr, f)
        out = self.file(f"self-{who}.json")
        self.cli(who, "pay", path, self.usd, amount, "--out", out)
        self.cli(who, "receive", out)

    def desk_wallets(self) -> dict:
        with open(self.fleet.passphrase_file) as f:
            pw = f.read().strip()
        return {name: wallet_store.load(d["wallet"], self.net(), pw) for name, d in
                ((d["name"], d) for d in self.fleet.desks.values())}

    def cli_desk_balance(self, d) -> int:
        import subprocess
        import sys
        from tests.integration.harness import ROOT, _env
        with open(self.fleet.passphrase_file) as f:
            pw = f.read().strip()
        code = ("import sys;from sigil import wallet_store;from sigil.network import Network;"
                "w=wallet_store.load(sys.argv[1],Network(),sys.argv[2]);print(w.balance(sys.argv[3]))")
        r = subprocess.run([sys.executable, "-c", code, d["wallet"], pw, self.usd], cwd=ROOT, env=_env(),
                           capture_output=True, text=True)
        return int(r.stdout.strip())

