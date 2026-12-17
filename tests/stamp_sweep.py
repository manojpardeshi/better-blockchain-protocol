"""Crash injection for paid stamps (used by ``test_stamp_crash_sweep.py``): the CLI ``buy-stamps`` against real desks.

A "crash" here is a ``BaseException`` raised at one *event* on the buyer's side, with nothing after it run and
nothing cleaned up; the buyer is then rebuilt from the wallet directory alone (``cli.main`` loads it fresh every
time, exactly like a new process). Events are the places where the outside world or the disk is touched:

* ``write:<file>``  just before one of the wallet's atomic file writes (``dossier.json`` and ``state.json`` are two
  writes of one save, so a crash between them is an event of its own; a temp file that never got renamed is the
  same state as no write at all);
* ``desk:<method>:sent`` / ``desk:<method>:reply-lost``  just before a desk request leaves, and after the desk
  answered it (its effects are done) but before the buyer saw the answer;
* ``seal:<n>:sent`` / ``seal:<n>:done``  just before and after the request that makes one input's witnesses
  vote for the payment.

A desk "crash" is the desk's own ``CRASH_POINTS`` (``sigil.desk.CRASH_HOOK``): the handler dies at that point, and
the desk is then rebuilt from its wallet directory and ``desk.db`` alone, as after a SIGKILL.
"""

import contextlib
import io
import json
import os
import shutil
import tempfile
import threading
from unittest import mock

from sigil import cli, wallet_store
from sigil import wallet as wallet_mod
from sigil.server import Unreachable
from sigil.stampdesk_client import DeskClient
from sigil.wallet import SealFailed


class Crash(BaseException):
    """The process dies here."""


_excepthook = threading.excepthook
# A desk's handler thread that dies of a ``Crash`` is the point of the test, not a traceback to print.
threading.excepthook = lambda a: None if issubclass(a.exc_type, Crash) else _excepthook(a)


class PartialSeal:
    """The first seal request of the run reaches only the witnesses of the home that are not in ``down`` (their votes
    are cast and kept, there is no quorum): a payment bound at some witnesses only. ``net.down`` is cleared after."""

    def __init__(self, net, down: set):
        self.net, self.down, self.n, self.log, self.fired = net, set(down), 0, [], None
        self.thread = threading.get_ident()

    def hit(self, name: str) -> None:
        if threading.get_ident() == self.thread and name.startswith("seal:") and name.endswith(":sent") and not self.fired:
            self.fired = name
            self.net.down |= self.down


class Events:
    """Counts the buyer's events and raises ``Crash`` at the ``crash_at``-th (1-based; ``None``: never).

    ``fail=True`` is the network instead: only desk requests and witness seal requests count, and at the chosen one
    the call fails the way a lost message does (``Unreachable`` / ``SealFailed``) while the process lives on; at a
    ``...:reply-lost`` / ``seal:..:done`` event the other side has already done its part.
    """

    def __init__(self, crash_at: int | None = None, *, fail: bool = False):
        self.crash_at, self.fail, self.n, self.log = crash_at, fail, 0, []
        self.thread = threading.get_ident()
        self.fired = None

    def hit(self, name: str) -> None:
        if threading.get_ident() != self.thread:   # a desk's own threads are not the buyer
            return
        if self.fail and not name.startswith(("desk:", "seal:")):
            return
        self.n += 1
        self.log.append(name)
        if self.n == self.crash_at:
            self.fired = name
            if not self.fail:
                raise Crash(name)
            if name.startswith("desk:"):
                raise Unreachable(f"injected: {name}")
            raise SealFailed("injected " + name, [], [])


@contextlib.contextmanager
def instrumented(events: Events, buyer_dir: str):
    real_write = wallet_store._atomic_write
    real_call = DeskClient.call
    real_seal = wallet_mod.request_seal
    seals = [0]

    def write(path, data, mode=0o600, *, replace=True):
        if os.path.abspath(path).startswith(os.path.abspath(buyer_dir) + os.sep):
            events.hit("write:" + os.path.basename(path))
        return real_write(path, data, mode, replace=replace)

    def call(client, method, body):
        events.hit(f"desk:{method}:sent")
        out = real_call(client, method, body)
        events.hit(f"desk:{method}:reply-lost")
        return out

    def seal(network, req, *a, **k):
        seals[0] += 1
        events.hit(f"seal:{seals[0]}:sent")
        out = real_seal(network, req, *a, **k)
        events.hit(f"seal:{seals[0]}:done")
        return out

    with mock.patch.object(wallet_store, "_atomic_write", write), mock.patch.object(DeskClient, "call", call), \
            mock.patch.object(wallet_mod, "request_seal", seal):
        yield


class Buyer:
    """A CLI wallet directory: every ``run`` is a fresh process (the wallet is loaded from disk)."""

    PASSPHRASE = "sweep passphrase"

    def __init__(self, world, name: str, funds: int = 1000, *, encrypted: bool = False):
        self.world, self.name, self.encrypted = world, name, encrypted
        self.dir = tempfile.mkdtemp(prefix="sigil-sweep-buyer-")
        self.funds = funds
        w = world.buyer(name, funds)
        if encrypted:   # keys.json is then rewritten only when a key is added: its own crash points
            w._keystore = wallet_store.KeyStore.new(self.PASSPHRASE)
        wallet_store.save(w, self.dir)

    def cleanup(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def run(self, count: int, *flags: str, events: Events | None = None) -> tuple[int, dict | None]:
        """One ``sigil.cli buy-stamps``; returns ``(exit code, its JSON answer)``. A ``Crash`` propagates."""
        out = io.StringIO()
        argv = ["--wallet", self.dir, "--directory", "unused", "buy-stamps", self.world.S, str(count), *flags]
        net = self.world.net()
        env = {"SIGIL_WALLET_PASSPHRASE": self.PASSPHRASE} if self.encrypted else {}
        with mock.patch.object(cli, "_network", lambda _p: net), mock.patch.dict(os.environ, env), \
                contextlib.ExitStack() as stack:
            if events is not None:
                stack.enter_context(instrumented(events, self.dir))
            rc = cli.main(argv, out=out)
        text = out.getvalue()
        return rc, (json.loads(text) if text.strip() else None)

    def wallet(self):
        return wallet_store.load(self.dir, self.world.net(), self.PASSPHRASE if self.encrypted else None)

    def orders(self) -> dict:
        with open(os.path.join(self.dir, "state.json")) as f:
            return json.load(f).get("stamp_orders") or {}

    def balance(self) -> int:
        return self.wallet().balance(self.world.asset)

    def held(self) -> list:
        w = self.wallet()
        return [len(w.stamps.get(x.pk, [])) for x in self.world.witnesses]


class DeskCrash:
    """Arms desk ``desk_index`` of ``world`` to die (``Crash`` in its handler) once, the first time it reaches ``point``."""

    def __init__(self, world, desk_index: int, point: str):
        self.desk, self.point, self.fired = world.desks[desk_index], point, []

    def _hook(self, point: str) -> None:
        if point == self.point and not self.fired:
            self.fired.append(point)
            raise Crash(point)

    def __enter__(self):
        self.desk.crash_hook = self._hook
        return self

    def __exit__(self, *exc):
        self.desk.crash_hook = None
        return False


class _CountingDb:
    """Stands in for a desk's sqlite connection: every write statement is an event of the desk."""

    WRITES = ("INSERT", "UPDATE", "DELETE", "BEGIN", "COMMIT", "REPLACE")

    def __init__(self, real, hit):
        self.real, self.hit = real, hit

    def execute(self, sql, *args):
        if sql.lstrip().upper().startswith(self.WRITES):
            self.hit("sql:" + " ".join(sql.split()[:3]))
        return self.real.execute(sql, *args)

    def __getattr__(self, name):
        return getattr(self.real, name)


class DeskEvents:
    """Counts the writes of desk ``desk_index`` (every atomic file write of its wallet, every database write) and
    dies (``Crash`` in its handler) just before the ``crash_at``-th; the desk is rebuilt from its files afterwards."""

    def __init__(self, world, desk_index: int, crash_at: int | None = None):
        self.world, self.i, self.crash_at = world, desk_index, crash_at
        self.n, self.log, self.fired = 0, [], None

    def hit(self, name: str) -> None:
        self.n += 1
        self.log.append(name)
        if self.n == self.crash_at:
            self.fired = name
            raise Crash(name)

    def __enter__(self):
        self.desk = self.world.desks[self.i]
        wdir = os.path.abspath(os.path.join(self.world.dir, f"desk-wallet-{self.i}")) + os.sep
        real = wallet_store._atomic_write

        def write(path, data, mode=0o600, *, replace=True):
            if os.path.abspath(path).startswith(wdir):
                self.hit("write:" + os.path.basename(path))
            return real(path, data, mode, replace=replace)

        self._patch = mock.patch.object(wallet_store, "_atomic_write", write)
        self._patch.start()
        self._db = self.desk.store.db
        self.desk.store.db = _CountingDb(self._db, self.hit)
        return self

    def __exit__(self, *exc):
        self.desk.store.db = self._db
        self._patch.stop()
        return False
