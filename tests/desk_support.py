"""Fixtures for the stamp desk tests: an in-process constellation pair, a stamped witness served over
HTTP, and a desk (docs/design/PAID_STAMPS.md).

``DeskWorld`` builds: a home constellation ``H`` (4 witnesses, no stamps) where the payer's coins and the
desk's quote addresses live, a stamped one-witness constellation ``S``, an HTTP server for ``S``'s witness
that sells stamps to the scoped token only, and a ``Desk`` for it with its own wallet directory.
"""

import errno
import json
import os
import secrets
import tempfile

from sigil import KeyPair, Network, Wallet, model, wallet_store
from sigil.desk import Desk, DeskServer, DeskStore
from sigil.server import RemoteWitness, WitnessServer
from sigil.stamps import blind, full_domain_hash, unblind, verify_stamp
from testnet.launcher import free_port

TOKEN = "desk-stamp-token"
ADMIN = "witness-admin-token"


def blinded_batch(public: dict, n: int) -> tuple[list, list, list]:
    """``n`` fresh serials with their blinding factors and blinded values (what a buyer sends)."""
    serials = [secrets.token_hex(16) for _ in range(n)]
    pairs = [blind(public, s) for s in serials]
    return serials, [r for _b, r in pairs], [b for b, _r in pairs]


def unblind_all(public: dict, serials: list, rs: list, sigs_hex: list) -> list:
    """The stamps the signatures make; every one verifies, or this raises ``AssertionError``."""
    out = []
    for serial, r, sig in zip(serials, rs, sigs_hex):
        stamp = {"serial": serial, "sig": format(unblind(public, int(sig, 16), r), "x")}
        assert verify_stamp(public, stamp)
        out.append(stamp)
    return out


class DeskWorld:
    def __init__(self, case, *, price: int = 5, starter_count: int = 3, serve: bool = False, **desk_kw):
        self.dir = tempfile.mkdtemp(prefix="sigil-desk-")
        case.addCleanup(self._rmtree)
        self.sim = Network()
        self.clock = self.sim.clock
        self.H = self.sim.create_constellation("home", 4)
        self.S = self.sim.create_constellation("stamped", 1, stamps=True, stamp_bits=1024)
        self.witness = self.sim.all_witnesses(self.S)[0]
        self.alice = Wallet("alice", self.sim, self.H, clock=self.clock)
        self.asset = self.alice.issue("USD", 100_000)
        self.price = price
        self.key = KeyPair.generate()
        self.desk_port = free_port() if serve else 1
        self.public_url = f"http://127.0.0.1:{self.desk_port}"
        self.advert = {"url": self.public_url, "pk": self.key.pk, "asset": self.asset, "amount": price,
                       "max_batch": desk_kw.get("max_batch", 64)}
        self.wsrv = WitnessServer(self.witness, stamp_token=TOKEN, admin_token=ADMIN, desk=self.advert).start()
        case.addCleanup(self.wsrv.stop)
        self.wallet_dir, self.db_path = os.path.join(self.dir, "wallet"), os.path.join(self.dir, "desk.db")
        self.desk_kw = dict(desk_kw, starter_count=starter_count)
        self.wallet = Wallet("desk", self.sim, self.H, clock=self.clock)
        self.wallet.on_pledge = lambda w: wallet_store.save(w, self.wallet_dir)
        wallet_store.save(self.wallet, self.wallet_dir)
        self.desk = self.make_desk()
        self.server = None
        if serve:
            for attempt in range(10):
                try:
                    self.server = DeskServer(self.desk, "127.0.0.1", self.desk_port).start()
                    break
                except OSError as e:
                    if e.errno != errno.EADDRINUSE or attempt == 9:
                        raise
                    # The port was free when picked and is taken now: move the desk (and what advertises it).
                    self.desk.store.close()
                    self.desk_port = free_port(exclude={self.desk_port})
                    self.public_url = f"http://127.0.0.1:{self.desk_port}"
                    self.advert["url"] = self.public_url
                    self.desk = self.make_desk()
            case.addCleanup(self.server.stop)
        case.addCleanup(self.desk.store.close)

    def _rmtree(self):
        import shutil
        shutil.rmtree(self.dir, ignore_errors=True)

    @property
    def public(self) -> dict:
        return self.desk.witness.stamps.public

    def remote_witness(self) -> RemoteWitness:
        return RemoteWitness(self.wsrv.url, admin_token=TOKEN)

    def make_desk(self, wallet=None, store=None) -> Desk:
        """A desk over the (possibly reloaded) wallet and desk.db: a restarted desk process."""
        d = Desk(wallet or self.wallet, self.wallet_dir, store or DeskStore(self.db_path), self.remote_witness(),
                 self.key, asset=self.asset, price=self.price, payment_home=self.H, public_url=self.public_url,
                 clock=self.clock, **self.desk_kw)
        d.check_witness()
        return d

    def restart_desk(self) -> Desk:
        """Drop the desk and its wallet and load both again from disk, as after a crash."""
        self.desk.store.close()
        self.wallet = wallet_store.load(self.wallet_dir, self.sim)
        self.wallet.clock = self.clock
        self.wallet.on_pledge = lambda w: wallet_store.save(w, self.wallet_dir)
        self.desk = self.make_desk(self.wallet)
        self.desk.recover()
        return self.desk

    # ------------------------------------------------------------ buyer side

    def new_id(self) -> str:
        return secrets.token_hex(32)

    def pay(self, quote: dict, *, wallet=None, amount: int | None = None, asset: str | None = None) -> dict:
        """Pay a quote's address from ``wallet`` (alice); returns the payment file body."""
        w = wallet or self.alice
        refs, outputs = w.payment_outputs(asset or quote["asset"], amount or quote["amount"], quote["address"])
        tid = w.transact(refs, outputs)
        return {"dossier": json.loads(w.dossier.ancestry([tid]).to_json()), "refs": [model.ref(tid, 0)]}

    def buy(self, count: int, client: str = "buyer"):
        """quote, pay and purchase: returns ``(quote, payment, serials, rs, blinded, reply)``."""
        pid = self.new_id()
        q = self.desk.quote(pid, count, client)
        payment = self.pay(q)
        serials, rs, blinded = blinded_batch(self.public, count)
        reply = self.desk.purchase(pid, payment, [format(b, "x") for b in blinded])
        return q, payment, serials, rs, blinded, reply


def fdh(public: dict, serial: str) -> int:
    return full_domain_hash(public["n"], serial)


class MultiDeskWorld:
    """A stamp-requiring constellation ``S`` of ``n`` witnesses, each with its own desk, all served over HTTP.

    The payer's coins live at the unstamped home ``H`` (where the desks are paid too). ``prices`` gives the
    price of one stamp at each desk. ``Net`` is the network a buyer wallet uses: ``S``'s witnesses are reached
    over HTTP, everything else in process.
    """

    def __init__(self, case, n: int = 3, *, prices=None, starter_count: int = 3, **desk_kw):
        self.case, self.n = case, n
        self.dir = tempfile.mkdtemp(prefix="sigil-multidesk-")
        case.addCleanup(self._rmtree)
        self.sim = Network()
        self.clock = self.sim.clock
        self.H = self.sim.create_constellation("home", 4)
        self.S = self.sim.create_constellation("stamped", n, stamps=True, stamp_bits=1024)
        self.witnesses = self.sim.all_witnesses(self.S)
        self.alice = Wallet("alice", self.sim, self.H, clock=self.clock)
        self.asset = self.alice.issue("USD", 100_000)
        self.prices = list(prices or [5] * n)
        self.desk_kw = dict(desk_kw, starter_count=starter_count)
        self.keys = [KeyPair.generate() for _ in range(n)]
        self.ports = [free_port() for _ in range(n)]
        self.wsrv, self.desks, self.servers, self.wallets = [], [], [None] * n, []
        for i in range(n):
            url = f"http://127.0.0.1:{self.ports[i]}"
            advert = {"url": url, "pk": self.keys[i].pk, "asset": self.asset, "amount": self.prices[i],
                      "max_batch": desk_kw.get("max_batch", 64)}
            ws = WitnessServer(self.witnesses[i], stamp_token=TOKEN, admin_token=ADMIN, desk=advert).start()
            case.addCleanup(ws.stop)
            self.wsrv.append(ws)
            wdir = os.path.join(self.dir, f"desk-wallet-{i}")
            wallet = Wallet(f"desk{i}", self.sim, self.H, clock=self.clock)
            wallet.on_pledge = lambda w, d=wdir: wallet_store.save(w, d)
            wallet_store.save(wallet, wdir)
            self.wallets.append(wallet)
            self.desks.append(self._make_desk(i))
            self._first_serve(i)
        case.addCleanup(self._close)

    def _rmtree(self):
        import shutil
        shutil.rmtree(self.dir, ignore_errors=True)

    def _close(self):
        for i in range(self.n):
            self.unserve(i)
            self.desks[i].store.close()

    def advert(self, i: int) -> dict:
        return {"url": f"http://127.0.0.1:{self.ports[i]}", "pk": self.keys[i].pk, "asset": self.asset,
                "amount": self.prices[i], "max_batch": self.desk_kw.get("max_batch", 64)}

    def _make_desk(self, i: int, wallet=None) -> Desk:
        d = Desk(wallet or self.wallets[i], os.path.join(self.dir, f"desk-wallet-{i}"),
                 DeskStore(os.path.join(self.dir, f"desk-{i}.db")),
                 RemoteWitness(self.wsrv[i].url, admin_token=TOKEN), self.keys[i], asset=self.asset,
                 price=self.prices[i], payment_home=self.H, public_url=f"http://127.0.0.1:{self.ports[i]}",
                 clock=self.clock, **self.desk_kw)
        d.check_witness()
        return d

    def serve(self, i: int) -> None:
        self.servers[i] = DeskServer(self.desks[i], "127.0.0.1", self.ports[i]).start()

    def _first_serve(self, i: int) -> None:
        """Serve desk ``i`` on its picked port; if another listener took the port meanwhile, move the desk.

        A picked port can be lost between picking and binding (the suite opens many listeners and
        connections). Everything that embeds the port (the witness's advert, the desk's public URL)
        is rebuilt. A restart (``serve`` after ``unserve``) keeps its port: the closed listener's
        port is reusable (``SO_REUSEADDR``).
        """
        for attempt in range(10):
            try:
                return self.serve(i)
            except OSError as e:
                if e.errno != errno.EADDRINUSE or attempt == 9:
                    raise
                self.desks[i].store.close()
                self.ports[i] = free_port(exclude=set(self.ports))
                self.wsrv[i].desk = self.advert(i)
                self.desks[i] = self._make_desk(i)

    def unserve(self, i: int) -> None:
        if self.servers[i] is not None:
            self.servers[i].stop()
            self.servers[i] = None

    def kill_desk(self, i: int) -> None:
        """The desk process dies: its listener and database go; its wallet and ``desk.db`` stay on disk."""
        self.unserve(i)
        self.desks[i].store.close()

    def restart_desk(self, i: int) -> None:
        """A new desk process on the same wallet directory, ``desk.db`` and port."""
        wdir = os.path.join(self.dir, f"desk-wallet-{i}")
        wallet = wallet_store.load(wdir, self.sim)
        wallet.clock = self.clock
        wallet.on_pledge = lambda w: wallet_store.save(w, wdir)
        self.wallets[i] = wallet
        self.desks[i] = self._make_desk(i, wallet)
        self.desks[i].recover()
        self.serve(i)

    def remote_witnesses(self) -> list:
        return [RemoteWitness(ws.url, admin_token=TOKEN) for ws in self.wsrv]

    def net(self) -> "_SNet":
        return _SNet(self)

    def buyer(self, name: str = "bob", funds: int = 1000) -> Wallet:
        w = Wallet(name, _SNet(self), self.H, clock=self.clock)
        self.alice.pay(w, self.asset, funds)
        return w

    def desk_balance(self, i: int) -> int:
        return self.wallets[i].balance(self.asset)

    def new_id(self) -> str:
        return secrets.token_hex(32)


class _SNet:
    """The in-process network, except that the stamped constellation's witnesses are reached over HTTP."""

    def __init__(self, world):
        self._w = world

    def __getattr__(self, name):
        return getattr(self._w.sim, name)

    def all_witnesses(self, cid):
        if cid == self._w.S:
            return self._w.remote_witnesses()
        return self._w.sim.all_witnesses(cid)
