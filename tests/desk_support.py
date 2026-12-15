"""Fixtures for the stamp desk tests: an in-process constellation pair, a stamped witness served over
HTTP, and a desk (docs/design/PAID_STAMPS.md).

``DeskWorld`` builds: a home constellation ``H`` (4 witnesses, no stamps) where the payer's coins and the
desk's quote addresses live, a stamped one-witness constellation ``S``, an HTTP server for ``S``'s witness
that sells stamps to the scoped token only, and a ``Desk`` for it with its own wallet directory.
"""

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
            self.server = DeskServer(self.desk, "127.0.0.1", self.desk_port).start()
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
