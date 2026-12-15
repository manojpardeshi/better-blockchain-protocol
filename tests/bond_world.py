"""A world for the witness-bond tests (docs/design/BONDS.md 8, B11).

Constellation X (n = 4) has one ``Equivocator``; constellation Y, with no operator in common,
homes the bond of that witness: ``locks.bond(operator, T, byz, [a1, a2, a3], 2)``. Everything is
built on the in-process ``Network``; ``serve()`` puts HTTP servers (``WitnessServer``) in front of
the very same witnesses, so the CLI and the auditors can reach them as they would real daemons.
"""

import io
import json
import os
import tempfile
import time
from contextlib import redirect_stderr

from sigil import KeyPair, Network, Wallet, cli, locks, model
from sigil import bonds as B
from sigil.auditor import Auditor, AuditorServer
from sigil.server import WitnessServer
from sigil.wallet import request_seal
from tests.adversary import Equivocator
from tests.test_security import manual_spend

YEAR = 365 * 86400


class BondWorld:
    def __init__(self, *, unbond_in: int = YEAR, n_auditors: int = 3, k: int = 2, amount: int = 1_000,
                 byzantine: bool = True, claimer_bps: int = 1000):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = self.tmp.name
        self.net = Network()
        self.net.clock.t = int(time.time())  # the clock the CLI uses too
        self.X = self.net.create_constellation("orion", byzantine={3: Equivocator} if byzantine else None)
        self.Y = self.net.create_constellation("vega")
        self.byz = self.net.witnesses(self.X)[3]
        self.operator = Wallet("operator", self.net, self.Y)
        self.amount = amount
        self.stake = self.operator.issue("STAKE", amount * 2, self.Y)
        self.op_key = self.operator.fresh_key()
        self.auditor_keys = [KeyPair.generate() for _ in range(n_auditors)]
        self.k = k
        self.T = int(self.net.clock()) + unbond_in
        self.pool = KeyPair.generate()  # the auditors' compensation pool
        self.claimer_bps = claimer_bps
        self.ref = self.post_bond(amount)
        self.servers: list = []
        self.aud_servers: list = []
        self.auditors: list = []

    def close(self):
        for s in self.aud_servers:
            s.stop()
        for s in self.servers:
            s.stop()
        self.tmp.cleanup()

    # ------------------------------------------------------------ the bond

    def lock(self, witness_pk=None, k=None, auditors=None, operator=None, T=None) -> dict:
        return locks.bond(operator or self.op_key.pk, T or self.T, witness_pk or self.byz.pk,
                          auditors or [a.pk for a in self.auditor_keys], k or self.k)

    def post_bond(self, amount: int, lock: dict | None = None) -> dict:
        refs, _ = self.operator.select(self.stake, amount)
        parcels = [model.parcel(self.Y, self.stake, amount, lock or self.lock(), "bond-" + os.urandom(4).hex())]
        total = sum(self.operator.dossier.output(r)["amount"] for r in refs)
        if total > amount:
            c = self.operator.address()
            parcels.append(model.parcel(self.Y, self.stake, total - amount, c["lock"], c["salt"]))
        tid = self.operator.transact(refs, parcels)
        return model.ref(tid, 0)

    @property
    def dossier(self):
        return self.operator.dossier.ancestry([self.ref["tx"]])

    def manifest(self, ref=None, *, seq=1, key=None, witness=None) -> dict:
        ref = ref or self.ref
        key = key or self.byz.kp
        d = self.operator.dossier.ancestry([ref["tx"]])
        p = d.output(ref)
        entry = {"home": p["home"], "ref": ref, "asset": p["asset"], "amount": p["amount"], "unbond_time": self.T}
        m = {"witness": witness or key.pk, "constellation": self.X, "seq": seq, "issued": 1_700_000_000, "bonds": [entry]}
        return B.sign_manifest(key, m, {"transitions": d.transitions, "seals": d.seals, "charters": d.charters})

    def publish(self, doc=None):
        """Make the equivocating witness serve its bonds document (in process)."""
        doc = doc or self.manifest()
        self.byz.bonds = lambda: doc
        return doc

    def holder(self, name="holder", trusted=None) -> Wallet:
        return Wallet(name, self.net, self.X, trusted=trusted if trusted is not None else {self.X, self.Y})

    def bond_file(self, name="bond.json") -> str:
        path = os.path.join(self.dir, name)
        with open(path, "w") as f:
            json.dump(B.bond_entry_file(self.ref, self.dossier), f)
        return path

    # ----------------------------------------------------- the double spend

    def double_spend(self, bob=None, carol=None, bob_addr=None, carol_addr=None):
        """Mallory pays Bob; she also tells the equivocating witness to vote for a payment to Carol.

        Returns ``(bob, carol, proof)``: the proof is the two votes the byzantine witness signed.
        ``bob_addr`` (an address Bob handed out) makes the payment without Bob's wallet taking
        custody: it is then in ``self.payment`` (a payment file's content) for Bob to receive.
        """
        self.mallory = Wallet("mallory", self.net, self.X)
        self.bob = bob or Wallet("bob", self.net, self.X)
        self.carol = carol or Wallet("carol", self.net, self.X)
        usd = self.mallory.issue("USD", 100)
        refs, _ = self.mallory.select(usd, 100)
        to_bob = bob_addr or self.bob.address()
        to_carol = carol_addr or self.carol.address()
        h1, b1, u1, r1 = manual_spend(self.mallory, refs, [model.parcel(self.X, usd, 100, to_bob["lock"], to_bob["salt"])])
        h2, b2, u2, r2 = manual_spend(self.mallory, refs, [model.parcel(self.X, usd, 100, to_carol["lock"], to_carol["salt"])])
        seal = request_seal(self.net, r1[0])
        self.mallory.dossier.add_seal(seal)
        self.mallory.dossier.add_transition(h1, b1, u1)
        v2 = self.byz.spend(r2[0])
        self.tid1 = model.transition_id(h1)
        self.sigil = r1[0]["sigil"]
        self.payment = {"dossier": json.loads(self.mallory.dossier.ancestry([self.tid1]).to_json()),
                        "refs": [model.ref(self.tid1, 0)]}
        if bob_addr is None:
            self.bob.receive(self.mallory.dossier.ancestry([self.tid1]), [model.ref(self.tid1, 0)])
        v1 = next(v for v in seal["votes"] if v["witness"] == self.byz.pk)
        v1 = {**{k: seal[k] for k in ("constellation", "version", "sigil", "gen", "tid")}, **v1}
        self.proof = {"a": v1, "b": v2}
        self.usd = usd
        self.seal1 = seal
        return self.bob, self.carol, self.proof

    # ------------------------------------------------------------- claims

    def claim_request(self, hunter, proof, *, expires=None, outputs=None, claimer_addr=None):
        """What ``claim-bond`` sends an auditor for ``hunter``'s claim of the bond."""
        hunter.watch(self.dossier, self.ref)
        parcel = hunter.dossier.output(self.ref)
        claimer = parcel["amount"] * self.claimer_bps // 10_000
        a = claimer_addr or hunter.address()
        if outputs is None:
            outputs = [model.parcel(a["home"], parcel["asset"], claimer, a["lock"], a["salt"]),
                       model.parcel(self.Y, parcel["asset"], parcel["amount"] - claimer, locks.sig(self.pool.pk),
                                    "ben-" + os.urandom(4).hex())]
        header, body, tid = hunter.prepare([self.ref], outputs, memo="bond claim")
        exp = expires if expires is not None else int(self.net.clock()) + hunter.pledge_ttl
        req = {"bond": {"ref": self.ref, "dossier": json.loads(self.dossier.to_json())}, "proof": proof,
               "header": header, "body": body, "expires": exp}
        return req, header, body, tid, exp, model.sigil_of(parcel)

    def unbond(self):
        """The operator takes the bond back after ``T`` (the clock is moved past it)."""
        if self.net.clock() < self.T:
            self.net.clock.advance(self.T - self.net.clock() + 1)
        self.operator.watch(self.dossier, self.ref)
        a = self.operator.address()
        out = [model.parcel(a["home"], self.stake, self.amount, a["lock"], a["salt"])]
        # Signed without the wallet's own guard, so a spent bond fails at the witnesses, not here.
        header, body, unlocks, reqs = manual_spend(self.operator, [self.ref], out)
        self.operator.dossier.add_seal(request_seal(self.net, reqs[0]))
        return self.operator.finalise(header, body, unlocks)

    # ---------------------------------------------------------------- HTTP

    def serve(self, *, publish: bool = True) -> dict:
        """HTTP servers for X and Y over the same witnesses; returns the directory."""
        urls = {}
        for cid in (self.X, self.Y):
            urls[cid] = []
            for w in self.net.all_witnesses(cid):
                bonds_file = None
                if w is self.byz and publish:
                    bonds_file = os.path.join(self.dir, "bonds.json")
                    with open(bonds_file, "w") as f:
                        json.dump(self.manifest(), f)
                    self.bonds_file = bonds_file
                s = WitnessServer(w, bonds_file=bonds_file).start()
                self.servers.append(s)
                urls[cid].append(s.url)
        self.directory_dict = {"constellations": urls}
        self.directory = os.path.join(self.dir, "directory.json")
        with open(self.directory, "w") as f:
            json.dump(self.directory_dict, f)
        return self.directory_dict

    def policy(self, **extra) -> dict:
        return {"beneficiary": {"home": self.Y, "lock": locks.sig(self.pool.pk)}, "claimer_bps": self.claimer_bps, **extra}

    def start_auditors(self, online: int | None = None, network=None, **policy) -> list:
        """Auditor daemons (in this process) for the first ``online`` auditor keys; returns their URLs."""
        urls = []
        for i, kp in enumerate(self.auditor_keys[:online]):
            net = network or self.net
            a = Auditor(kp, net, self.policy(**policy), os.path.join(self.dir, f"auditor{i}.db"))
            s = AuditorServer(a).start()
            self.auditors.append(a)
            self.aud_servers.append(s)
            urls.append(s.url)
        return urls

    # ----------------------------------------------------------------- CLI

    def wallet_dir(self, who: str) -> str:
        return os.path.join(self.dir, who)

    def cli(self, who: str, *argv, ok: bool = True):
        """Run ``sigil.cli.main`` for ``who``'s wallet against the served directory."""
        out, err = io.StringIO(), io.StringIO()
        with redirect_stderr(err):
            code = cli.main(["--wallet", self.wallet_dir(who), "--directory", self.directory, *argv], out=out)
        if (code == 0) != ok:
            raise AssertionError(f"cli {argv} exited {code}: {err.getvalue()}{out.getvalue()}")
        return json.loads(out.getvalue()) if ok else json.loads(err.getvalue())

    def cli_init(self, who: str, home: str | None = None) -> None:
        self.cli(who, "init", "--home", home or self.Y, "--name", who, "--no-encrypt")

    def address_of(self, who: str) -> dict:
        return self.cli(who, "address", "--home", self.X)

    def write(self, name: str, obj) -> str:
        path = os.path.join(self.dir, name)
        with open(path, "w") as f:
            json.dump(obj, f)
        return path


def fake_votes(witness, cid, sigil="ab" * 32) -> list:
    """Two valid, conflicting votes signed by ``witness``'s key for ``cid`` (which may be invented)."""
    out = []
    for tid in ("11" * 32, "22" * 32):
        v = {"constellation": cid, "version": 0, "witness": witness.pk, "sigil": sigil, "gen": 0, "tid": tid,
             "time": 1_700_000_000}
        v["sig"] = witness.kp.sign("vote", model.vote_payload(v))
        out.append(v)
    return out
