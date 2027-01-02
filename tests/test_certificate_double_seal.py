"""One seal per coin with release certificates (SPEC §5.8), in the shape of formal/MC_lrotd.tla.

A certificate can be stored in part, late or never, by someone who follows no release rule, while members and
standby members of a later version adopt at different times. A certificate that dropped bindings wherever it
turned up let a later version lose a binding that had already been SEALED, and seal a second spend of the coin.
Here: a hostile owner (it keeps no pledge), and one faulty key that hands an expired authorisation over.

And a dead transition with two inputs (formal/MC_lrotm.tla): sealed on one coin, dead because the other went
elsewhere. Whoever released it holds nothing of it, so a certificate of it would let a member that cannot
verify the death proof (it does not know the charter the proof cites) drop the SEALED binding, seal a second
transition at that generation, and use the old seal to "kill" that one and spend its other input twice. No
witness is faulty there. A member therefore signs no release statement for a binding its log ever held.

Every test drives real Witness, StandbyMember and Wallet objects; only the order of the steps is chosen.
"""

import unittest

from sigil import KeyPair, Network, Wallet, model
from sigil.charter import Registry, charter_body, charter_hash
from sigil.model import release_payload
from sigil.proofs import RELEASE_STANDBY, RELEASE_WITNESS, proves_dead, release_cert_key, verify_seal
from sigil.succession import Standby
from sigil.witness import CONTESTED, Record, Rejected, Witness, classify_evidence

DEAD = 100


class Scene:
    """Version 0 = {a, b, c, z} of one constellation (f = 1, z is the faulty key); Alice holds one coin and
    signs two payments of it, A to bob and B to carol, keeping no pledge of either."""

    def __init__(self):
        self.net = net = Network()
        self.X = net.create_constellation("x", 4)
        self.alice, self.bob, self.carol = (Wallet(n, net, self.X) for n in ("alice", "bob", "carol"))
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        self.A, self.B = self._payment(self.bob), self._payment(self.carol)
        self.a, self.b, self.c, self.z = net.members[self.X]
        self.unlocks, self.req = {}, {}
        self._sign(self.A)

    def _payment(self, to):
        refs, outs = self.alice.payment_outputs(self.usd, 100, to.address())
        return self.alice.prepare(refs, outs)

    def _sign(self, tx):
        header, body, tid = tx
        unlocks = self.alice.authorise(header, body)
        self.alice.pledged.pop(self.sigil, None)              # a hostile owner keeps no pledge
        parcel = self.alice.dossier.output(body["inputs"][0])
        self.unlocks[tid] = unlocks
        self.req[tid] = {"sigil": self.sigil, "header": header, "home": self.X, "lock": parcel["lock"],
                         "salt": parcel["salt"], "unlock": unlocks[self.sigil]}

    def rival(self) -> str:
        """Only now sign B (a live authorisation: the refusals below are not about expiry); returns its tid."""
        self.alice._bound_elsewhere = lambda *a: False        # hostile: does not ask the members first
        self._sign(self.B)
        assert self.req[self.B[2]]["unlock"]["expires"] > int(self.net.clock())
        return self.B[2]

    def bind_entry(self, tid):
        return {"kind": "bind", "gen": 0,
                "auth": {k: self.req[tid][k] for k in ("home", "lock", "salt", "unlock", "header")}}

    def certificate(self, tid, standby=()):
        """A complete bare certificate from every member of version 0: true statements, A was never seen."""
        sigs = {w.pk: w.unheld(dict(self.req[tid], version=0))["sig"] for w in (self.a, self.b, self.c, self.z)}
        cert = {"kind": "expired", "version": 0, "gen": 0, "tid": tid,
                "expires": self.req[tid]["unlock"]["expires"], "sigs": sigs,
                "standby": {m.pk: m.unheld(dict(self.req[tid], version=0))["sig"] for m in standby}}
        assert release_cert_key(self.sigil, cert, self.X, self.net.registry)
        return cert

    def rotate(self, signers, keys, successor=None):
        """A successor charter signed by ``signers``; returns (version, their snapshots)."""
        chain = self.net.registry.chain(self.X)
        cur = chain[-1]["body"]
        nxt = charter_body(cur["name"], cur["version"] + 1, [k.pk for k in keys], charter_hash(cur), successor)
        sigs, snapshots = {}, []
        for w in signers:
            sigs[w.pk], snap = w.freeze(nxt)
            snapshots.append(snap)
        self.net.registry.add_chain(self.X, chain + [{"body": nxt, "sigs": sigs}])
        return nxt["version"], snapshots

    def final_certificate(self, tid, version, members):
        """A final certificate of ``tid`` from every one of ``members``, the whole of ``version``."""
        bare = {"kind": "expired", "version": version, "gen": 0, "tid": tid,
                "expires": self.req[tid]["unlock"]["expires"], "standby": {},
                "sigs": {w.pk: w.unheld(dict(self.req[tid], version=version))["sig"] for w in members}}
        final = dict(bare, sigs={w.pk: w.receipt(self.sigil, bare)["sig"] for w in members}, stored=True)
        assert release_cert_key(self.sigil, final, self.X, self.net.registry)
        for w in members:
            assert w.expire(self.sigil, final)
        return final

    def authorisation(self, tid, version):
        return dict(self.req[tid], version=version)

    def member(self, kp, version, snapshots):
        w = Witness(kp, self.net.registry, self.net.clock)
        w.adopt(self.X, version, snapshots)
        return w

    def seal(self, members, tid, mirrors=()):
        """A seal of ``tid`` by those of ``members`` that vote, or None without a quorum."""
        acks = []
        for m in mirrors:
            try:
                acks.append(m.mirror_bind(dict(self.req[tid], version=m.version)))
            except Rejected:
                pass
        votes = []
        for w in members:
            try:
                votes.append(w.spend(dict(self.req[tid], mirror=acks) if mirrors else self.req[tid]))
            except Rejected:
                pass
        if len(votes) < 3:
            return None
        seal = model.seal_from_votes(votes)
        assert verify_seal(seal, self.net.registry)
        return seal

    def accepts(self, wallet, tx, seal) -> bool:
        """Hand the payment with its seal to the payee."""
        tid = self.alice.dossier.add_transition(tx[0], tx[1], self.unlocks[tx[2]])
        self.alice.dossier.add_seal(seal)
        self.alice.dossier.add_charters(self.net.registry, [self.X])
        parcel = self.alice.dossier.ancestry([tid])
        del self.alice.dossier.transitions[tid]
        return bool(wallet.receive(parcel, [model.ref(tid, 0)]))


class OneSealWithALateAdopter(unittest.TestCase):
    """v0 -> v1 = {d, e, g, z} -> v2. d and e adopt v1 before anyone stored the certificate and seal A with z;
    g adopts later, from a hand-over that carries it from c."""

    def run_scene(self, store_before_the_seal: bool):
        s = Scene()
        s.net.clock.advance(10_000)                           # both authorisations expire; no member saw either
        A = s.A[2]
        cert = s.certificate(A)
        keys = [KeyPair.generate() for _ in range(3)]
        v1, (sa, sb, _sz) = s.rotate((s.a, s.b, s.z), [*keys, s.z.kp])
        poison = {s.sigil: [s.bind_entry(A)]}                 # z hands the expired authorisation over
        d, e, z1 = (s.member(k, v1, [sa, sb, poison]) for k in (keys[0], keys[1], s.z.kp))
        s.net.members[s.X] = [d, e, z1]
        if store_before_the_seal:
            self.assertTrue(s.c.expire(s.sigil, cert))        # one member alone stores it
        seal_a = s.seal([d, e, z1], A)                        # they hold A: a re-vote is allowed after expiry
        self.assertIsNotNone(seal_a)
        self.assertTrue(s.accepts(s.bob, s.A, seal_a))
        if not store_before_the_seal:
            self.assertTrue(s.c.expire(s.sigil, cert))
        _, sc = s.c.freeze(s.net.registry.charter(s.X, v1))
        g = s.member(keys[2], v1, [sa, sc, poison])
        fresh = [KeyPair.generate() for _ in range(4)]
        v2, (sd, sg, _) = s.rotate((d, g, z1), fresh)
        members = [s.member(k, v2, [sd, sg]) for k in fresh]
        s.net.members[s.X] = members
        for w in members:
            self.assertEqual(w.records[s.sigil].tid, A, "the sealed binding was lost in the hand-over")
        self.assertIsNone(s.seal(members, s.rival()), "a second spend of one coin was sealed")

    def test_the_certificate_stored_at_one_member_after_the_first_seal(self):
        self.run_scene(store_before_the_seal=False)

    def test_the_certificate_stored_at_one_member_before_the_seal(self):
        self.run_scene(store_before_the_seal=True)


class OneSealThroughASuccession(unittest.TestCase):
    """The committee path: v1 has a successor committee; one standby member enters late, from a hand-over that
    carries the certificate, and the committee then takes over from the fenced mirror logs."""

    def test_a_late_standby_member_cannot_void_a_sealed_binding(self):
        s = Scene()
        s.net.clock.advance(10_000)
        A = s.A[2]
        cert = s.certificate(A)
        keys = [KeyPair.generate() for _ in range(3)]
        ckeys = [KeyPair.generate() for _ in range(4)]
        v1, (sa, sb, _sz) = s.rotate((s.a, s.b, s.z), [*keys, s.z.kp],
                                     successor={"committee": [k.pk for k in ckeys], "dead_man": DEAD})
        poison = {s.sigil: [s.bind_entry(A)]}
        d, e, g, z1 = (s.member(k, v1, [sa, sb, poison]) for k in (*keys, s.z.kp))
        committee = [Standby(k, s.net.registry, s.net.clock) for k in ckeys]
        for m in (committee[0], committee[1], committee[3]):
            m.enter(s.X, v1, [sa, sb, poison])
        seal_a = s.seal([d, e, z1], A, mirrors=[committee[0], committee[1], committee[3]])
        self.assertIsNotNone(seal_a)
        s.net.members[s.X], s.net.committees[s.X] = [d, e, g, z1], committee
        self.assertTrue(s.accepts(s.bob, s.A, seal_a))
        self.assertTrue(s.c.expire(s.sigil, cert))
        _, sc = s.c.freeze(s.net.registry.charter(s.X, v1))
        committee[2].enter(s.X, v1, [sa, sc, poison])         # the late one
        s.net.down.update(w.pk for w in (d, e, g, z1))
        for m in committee:
            m.probe([])
        s.net.clock.advance(DEAD + 1)
        s.net.succeed(s.X, [KeyPair.generate() for _ in range(4)])
        s.net.down.clear()
        members = s.net.all_witnesses(s.X)
        for w in members:
            self.assertEqual(w.records[s.sigil].tid, A, "the sealed binding was lost in the takeover")
        self.assertIsNone(s.seal(members, s.rival()), "a second spend of one coin was sealed")


class AReleaseThatStaysBare(unittest.TestCase):
    """An honest release whose final certificate never reached anyone: the bare one, stored by everyone, drops
    nothing, but every member carries it and votes for nothing it released."""

    def setUp(self):
        self.s = s = Scene()
        s.net.clock.advance(10_000)
        self.A = s.A[2]
        self.cert = s.certificate(self.A)
        for w in (s.a, s.b, s.c, s.z):
            self.assertTrue(w.expire(s.sigil, self.cert))
        fresh = [KeyPair.generate() for _ in range(4)]
        v1, snaps = s.rotate((s.a, s.b, s.c), fresh)
        self.members = [s.member(k, v1, [*snaps, {s.sigil: [s.bind_entry(self.A)]}]) for k in fresh]
        s.net.members[s.X] = self.members

    def test_the_replayed_binding_is_never_voted(self):
        s = self.s
        for w in self.members:
            self.assertEqual(w.records[s.sigil].tid, self.A)  # carried: only a final certificate drops it
            with self.assertRaisesRegex(Rejected, "released by a certificate"):
                w.spend(s.req[self.A])

    def test_a_later_authorisation_is_recorded_before_it_is_voted(self):
        """The owner signs the transition again. The vote must leave the new authorisation in the log, or the
        final form of the old certificate would later drop a binding this member voted."""
        s = self.s
        unlocks = s.alice.authorise(s.A[0], s.A[1])
        again = dict(s.req[self.A], unlock=unlocks[s.sigil])
        self.assertGreater(again["unlock"]["expires"], self.cert["expires"])
        w = self.members[0]
        self.assertEqual(w.spend(again)["tid"], self.A)
        reach = [e["auth"]["unlock"]["expires"] for e in w.records[s.sigil].log if e["kind"] == "bind"]
        self.assertIn(again["unlock"]["expires"], reach)

    def test_a_standby_member_neither_acknowledges_it_nor_forgets_a_later_one(self):
        s = self.s
        ckeys = [KeyPair.generate() for _ in range(4)]
        fresh = [KeyPair.generate() for _ in range(4)]
        v2, snaps = s.rotate(self.members[:3], fresh,
                             successor={"committee": [k.pk for k in ckeys], "dead_man": DEAD})
        m = Standby(ckeys[0], s.net.registry, s.net.clock)
        m.enter(s.X, v2, snaps)
        with self.assertRaisesRegex(Rejected, "released by a certificate"):
            m.mirror_bind(dict(s.req[self.A], version=v2))
        unlocks = s.alice.authorise(s.A[0], s.A[1])
        again = dict(s.req[self.A], unlock=unlocks[s.sigil], version=v2)
        m.mirror_bind(again)
        reach = [e["auth"]["unlock"]["expires"] for e in m.mirror[s.sigil] if e["kind"] == "bind"]
        self.assertIn(again["unlock"]["expires"], reach)


class DeadScene:
    """Homes x and y, four members each, nobody faulty. A spends a coin of x and one of y. x seals A; y seals
    a rival for its coin, so A is dead and x's members release it with that proof. A hostile owner signed
    both."""

    def __init__(self):
        self.net = net = Network()
        self.X, self.Y = net.create_constellation("x", 4), net.create_constellation("y", 4)
        self.alice, self.bob, self.carol = (Wallet(n, net, self.X) for n in ("alice", "bob", "carol"))
        self.alice._bound_elsewhere = lambda *a: False        # hostile: signs two spends of one coin
        self.alice.unpledge_if_unbound = lambda *a: False
        self.usd = self.alice.issue("USD", 100)
        self.eur = self.alice.issue("EUR", 100, home=self.Y)
        self.gbp = self.alice.issue("GBP", 100, home=self.Y)
        self.s, self.s2, self.s3 = (self._sigil(x) for x in (self.usd, self.eur, self.gbp))
        self.req, self.unlocks = {}, {}
        A, U = self._build(self.bob, self.usd, self.eur), self._build(self.carol, self.eur)
        self.A, self.U = self._sign(A), self._sign(U)
        a, b, c, _z = self.old = net.members[self.X]
        self.seal_a = self.seal([a, b, c], self.A[2], self.s)
        seal_u = self.seal(net.members[self.Y][:3], self.U[2], self.s2)
        assert self.seal_a and seal_u
        parcel = self.alice.dossier.output(self.U[1]["inputs"][0])
        self.death = {"kind": "seal", "sigil": self.s2, "gen": 0, "parcel": parcel, "seal": seal_u}
        for w in (a, b, c):
            assert w.release(self.s, self.death) == 1
        net.clock.advance(10_000)                             # A's authorisation expires

    def _sigil(self, asset):
        return next(h["sigil"] for h in self.alice.holdings.values() if h["parcel"]["asset"] == asset)

    def _build(self, to, *assets):
        refs, outs = [], []
        for x in assets:
            r, o = self.alice.payment_outputs(x, 100, to.address())
            refs, outs = refs + r, outs + o
        return self.alice.prepare(refs, outs)

    def _sign(self, tx):
        header, body, tid = tx
        self.alice.pledged.clear()
        unlocks = self.unlocks[tid] = self.alice.authorise(header, body)
        for ref in body["inputs"]:
            p = self.alice.dossier.output(ref)
            sigil = model.sigil_of(p)
            self.req[tid, sigil] = {"sigil": sigil, "header": header, "home": p["home"], "lock": p["lock"],
                                    "salt": p["salt"], "unlock": unlocks[sigil]}
        return header, body, tid

    def seal(self, members, tid, sigil, mirrors=()):
        acks = []
        for m in mirrors:
            try:
                acks.append(m.mirror_bind(dict(self.req[tid, sigil], version=m.version)))
            except Rejected:
                pass
        votes = []
        for w in members:
            try:
                votes.append(w.spend(dict(self.req[tid, sigil], mirror=acks) if mirrors
                                     else self.req[tid, sigil]))
            except Rejected:
                pass
        if len(votes) < 3:
            return None
        seal = model.seal_from_votes(votes)
        assert verify_seal(seal, self.net.registry)
        return seal

    def blind(self):
        """A registry that knows x's chain and not y's."""
        reg = Registry()
        reg.add_chain(self.X, self.net.registry.chain(self.X))
        return reg

    def rotate(self, signers, successor=None, registry=None):
        """Four fresh members of the next version of x, adopting from ``signers``."""
        keys = [KeyPair.generate() for _ in range(4)]
        chain = self.net.registry.chain(self.X)
        cur = chain[-1]["body"]
        nxt = charter_body(cur["name"], cur["version"] + 1, [k.pk for k in keys], charter_hash(cur), successor)
        sigs, snapshots = {}, []
        for w in signers:
            sigs[w.pk], snap = w.freeze(nxt)
            snapshots.append(snap)
        self.net.registry.add_chain(self.X, chain + [{"body": nxt, "sigs": sigs}])
        members = [Witness(k, registry() if registry else self.net.registry, self.net.clock) for k in keys]
        for w in members:
            w.adopt(self.X, nxt["version"], snapshots)
        self.net.members[self.X] = members
        return members, snapshots

    def certify_if_the_members_will(self, members):
        """The hostile owner asks every member for a certificate of the dead A and finishes it if it can.
        Returns how many of them signed."""
        version = members[0].version
        req = dict(self.req[self.A[2], self.s], version=version)
        sigs = {}
        for w in members:
            try:
                sigs[w.pk] = w.unheld(req)["sig"]
            except Rejected:
                pass
        if len(sigs) == len(members):
            cert = {"kind": "expired", "version": version, "gen": 0, "tid": self.A[2],
                    "expires": req["unlock"]["expires"], "sigs": sigs, "standby": {}}
            try:
                receipts = {w.pk: w.receipt(self.s, cert)["sig"] for w in members}
            except Rejected:
                return len(sigs)
            for w in members:
                w.expire(self.s, dict(cert, stored=True, sigs=receipts))
        return len(sigs)

    def second_spend(self):
        """R spends the coin of x again, with a third coin of y. Signed only now: a live authorisation."""
        self.alice.pledged.clear()
        return self._sign(self._build(self.carol, self.usd, self.gbp))


class ADeadTransitionIsNeverCertified(unittest.TestCase):
    def test_by_rotation_to_members_that_cannot_verify_its_death(self):
        s = DeadScene()
        a, b, c, _z = s.old
        v1, _ = s.rotate((a, b, c))
        signed = s.certify_if_the_members_will(v1)            # they hold nothing of A
        v2, _ = s.rotate(v1[:3], registry=s.blind)
        R = s.second_spend()[2]
        self.assertIsNone(s.seal(v2, R, s.s), "two seals of one coin: the sealed A was dropped")
        self.assertEqual(signed, 0, "a member signed for a binding its log held")
        for w in v2:                                          # safe: they keep the dead binding
            rec = w.records[s.s]
            self.assertEqual((rec.gen, rec.tid), (0, s.A[2]))

        # Not stuck for good: once the members learn y's chain the proof verifies, and the coin moves on.
        for w in v2:
            w.registry.add_chain(s.Y, s.net.registry.chain(s.Y))
            self.assertEqual(w.release(s.s, s.death), 1)
        next(h for h in s.alice.holdings.values() if h["sigil"] == s.s)["gen"] = 1
        s.alice.pledged.clear()
        moved = s._sign(s._build(s.carol, s.usd))[2]
        self.assertIsNotNone(s.seal(v2, moved, s.s))

    def test_by_takeover_from_a_committee_that_cannot_verify_its_death(self):
        s = DeadScene()
        a, b, c, _z = s.old
        v1, _ = s.rotate((a, b, c))
        signed = s.certify_if_the_members_will(v1)
        ckeys = [KeyPair.generate() for _ in range(4)]
        _v2, snaps = s.rotate(v1[:3], successor={"committee": [k.pk for k in ckeys], "dead_man": DEAD})
        committee = [Standby(k, s.blind(), s.net.clock) for k in ckeys]
        for m in committee:
            m.enter(s.X, 2, snaps)
        s.net.committees[s.X] = committee
        s.net.down.update(w.pk for w in s.net.members[s.X])
        for m in committee:
            m.probe([])
        s.net.clock.advance(DEAD + 1)
        s.net.succeed(s.X, [KeyPair.generate() for _ in range(4)])
        s.net.down.clear()
        v3 = s.net.all_witnesses(s.X)
        R = s.second_spend()[2]
        self.assertIsNone(s.seal(v3, R, s.s), "two seals of one coin: the sealed A was dropped")
        self.assertEqual(signed, 0, "a member signed for a binding its log held")
        for w in v3:       # these know y: the release the committee carried unverified retires generation 0
            rec = w.records[s.s]
            self.assertEqual((rec.gen, rec.tid), (1, None))
        self.assertTrue(proves_dead(s.A[0], s.A[2], s.death, s.net.registry))

    def test_no_receipt_either_for_statements_an_older_build_signed(self):
        """A build from before this rule signs UNHELD once it holds nothing. A member upgraded after that
        stores such a certificate and vetoes on it, but gives no storage receipt: it never becomes final
        through that member."""
        s = DeadScene()
        a, b, c, _z = s.old
        v1, _ = s.rotate((a, b, c))
        req = s.req[s.A[2], s.s]
        expires = req["unlock"]["expires"]
        body = release_payload(s.X, 1, s.s, 0, s.A[2], expires)
        cert = {"kind": "expired", "version": 1, "gen": 0, "tid": s.A[2], "expires": expires,
                "sigs": {w.pk: w.kp.sign(RELEASE_WITNESS, body) for w in v1}, "standby": {}}
        self.assertIsNotNone(release_cert_key(s.s, cert, s.X, s.net.registry))
        for w in v1:
            with self.assertRaisesRegex(Rejected, "holds the binding"):
                w.receipt(s.s, cert)
            self.assertIn(cert, w.records[s.s].log)

    def test_a_standby_member_gives_no_receipt_for_a_binding_it_holds(self):
        s = DeadScene()
        a, b, c, _z = s.old
        ckeys = [KeyPair.generate() for _ in range(4)]
        v1, snaps = s.rotate((a, b, c), successor={"committee": [k.pk for k in ckeys], "dead_man": DEAD})
        committee = [Standby(k, s.net.registry, s.net.clock) for k in ckeys]
        for m in committee:
            m.enter(s.X, 1, snaps)
        req = s.req[s.A[2], s.s]
        expires = req["unlock"]["expires"]
        body = release_payload(s.X, 1, s.s, 0, s.A[2], expires)
        cert = {"kind": "expired", "version": 1, "gen": 0, "tid": s.A[2], "expires": expires,
                "sigs": {w.pk: w.kp.sign(RELEASE_WITNESS, body) for w in v1},
                "standby": {m.pk: m.kp.sign(RELEASE_STANDBY, body) for m in committee}}
        for m in committee:
            with self.assertRaisesRegex(Rejected, "holds the binding"):
                m.unheld(dict(req, version=1))
            with self.assertRaisesRegex(Rejected, "holds the binding"):
                m.receipt(s.s, cert)


class TheFinalCertificate(unittest.TestCase):
    def setUp(self):
        self.s = s = Scene()
        s.net.clock.advance(10_000)
        self.A = s.A[2]
        self.cert = s.certificate(self.A)
        self.members = (s.a, s.b, s.c, s.z)

    def final(self, sigs):
        return dict(self.cert, stored=True, sigs=sigs)

    def test_it_is_made_of_storage_receipts_and_replaces_the_bare_one(self):
        s = self.s
        sigs = {w.pk: w.receipt(s.sigil, self.cert)["sig"] for w in self.members}
        final = self.final(sigs)
        self.assertIsNotNone(release_cert_key(s.sigil, final, s.X, s.net.registry))
        for w in self.members:
            self.assertTrue(w.expire(s.sigil, final))
            self.assertEqual(w.records[s.sigil].log, [final])
            self.assertTrue(w.expire(s.sigil, self.cert))     # the bare one is covered: nothing added
            self.assertEqual(w.records[s.sigil].log, [final])

    def test_statements_and_receipts_do_not_stand_in_for_each_other(self):
        s = self.s
        sigs = {w.pk: w.receipt(s.sigil, self.cert)["sig"] for w in self.members}
        for forged in (self.final(self.cert["sigs"]),                       # statements passed off as receipts
                       dict(self.cert, sigs=sigs),                          # receipts passed off as statements
                       dict(self.final(sigs), stored=False),
                       dict(self.final(sigs), stored=1),
                       self.final(dict(list(sigs.items())[:3]))):           # one member's receipt missing
            self.assertIsNone(release_cert_key(s.sigil, forged, s.X, s.net.registry), forged)
        with self.assertRaises(Rejected):
            s.a.receipt(s.sigil, self.final(sigs))

    def test_a_frozen_member_gives_no_receipt(self):
        s = self.s
        s.rotate((s.a, s.b, s.z), [KeyPair.generate() for _ in range(4)])
        with self.assertRaisesRegex(Rejected, "not active"):
            s.a.receipt(s.sigil, self.cert)


if __name__ == "__main__":
    unittest.main()


class SupersededScene(Scene):
    """Version 0 splits: a votes A, b votes B, faulty z votes A, and nothing is sealed. The authorisations
    expire and the owner signs T. The three votes are a death proof of T, so T must never be sealed.

    Members of a later version truthfully certify that they never held A. That says nothing about members of
    an EARLIER version who adopt only now: A's bind there is what keeps T out."""

    def __init__(self):
        super().__init__()
        s = self
        s.dave = Wallet("dave", s.net, s.X)
        s.rival()
        zz = Witness(s.z.kp, s.net.registry, s.net.clock)
        zz.join(s.X, 0)
        votes = [s.a.spend(s.req[s.A[2]]), s.b.spend(s.req[s.B[2]]), zz.spend(s.req[s.A[2]])]
        s.net.clock.advance(10_000)
        s.T = s._payment(s.dave)
        s._sign(s.T)
        parcel = s.alice.dossier.output(s.A[1]["inputs"][0])
        death = {"kind": "votes", "sigil": s.sigil, "gen": 0, "parcel": parcel, "votes": votes}
        assert proves_dead(s.T[0], s.T[2], death, s.net.registry)


class ACertificateOfALaterVersion(unittest.TestCase):
    """SPEC §5.8, formal/MC_lroth.tla: a final certificate drops a binding only for who enters a LATER
    version than its own."""

    def test_through_a_succession(self):
        """v0 -> v1 (committee K1; nobody of v1 has adopted) -> K1 takes over -> v2 certifies A. Members of v1
        adopt only now, from a v0 quorum plus that certificate, and hold K1's mirror acks of T."""
        s = SupersededScene()
        A, T = s.A[2], s.T[2]
        keys1 = [KeyPair.generate() for _ in range(4)]
        ckeys = [KeyPair.generate() for _ in range(4)]
        v1, (sa, sb, sc) = s.rotate((s.a, s.b, s.c), keys1,
                                    successor={"committee": [k.pk for k in ckeys], "dead_man": DEAD})
        k1 = [Standby(k, s.net.registry, s.net.clock) for k in ckeys]
        for m in k1[:3]:
            m.enter(s.X, v1, [sb, sc, {}])                    # this quorum of v0 carries B only
        acks = [m.mirror_bind(s.authorisation(T, v1)) for m in k1[:3]]
        for m in k1[:3]:
            m.probe([])
        s.net.clock.advance(DEAD + 1)
        chain = s.net.registry.chain(s.X)
        keys2 = [KeyPair.generate() for _ in range(4)]
        nxt = charter_body(chain[-1]["body"]["name"], 2, [k.pk for k in keys2], charter_hash(chain[-1]["body"]))
        sigs, snaps = {}, []
        for m in k1[:3]:
            sigs[m.pk], snap = m.succeed(nxt)
            snaps.append(snap)
        s.net.registry.add_chain(s.X, chain + [{"body": nxt, "sigs": sigs}])
        v2 = [s.member(k, 2, snaps) for k in keys2]
        cert = s.final_certificate(A, 2, v2)

        late = [s.member(k, v1, [sa, sc, {}, {s.sigil: [cert]}]) for k in keys1]
        for w in late:
            self.assertEqual(w.records[s.sigil].tid, A, "a later version's certificate dropped the binding")
        votes = []
        for w in late:
            with self.assertRaises(Rejected):
                votes.append(w.spend(dict(s.req[T], mirror=acks)))
        self.assertEqual(votes, [], "T has a death proof and got a vote")
        # a standby member of v1 that enters only now keeps it too
        k1[3].enter(s.X, v1, [sa, sc, {}, {s.sigil: [cert]}])
        self.assertIn(("bind", 0), [(e["kind"], e.get("gen")) for e in k1[3].mirror[s.sigil]])

    def test_versions_lower_equal_and_higher(self):
        """Rotations only. v1 = {d, e, g, h}: d, e and g adopt without A and certify it in version 1; h adopts
        after v2 exists, and v2 certifies it too."""
        s = SupersededScene()
        A, T = s.A[2], s.T[2]
        keys1 = [KeyPair.generate() for _ in range(4)]
        v1, (sa, sb, sc) = s.rotate((s.a, s.b, s.c), keys1)
        bind = {s.sigil: [s.bind_entry(A)]}
        early = [s.member(k, v1, [sb, sc, {}]) for k in keys1]
        cert1 = s.final_certificate(A, v1, early)
        keys2 = [KeyPair.generate() for _ in range(4)]
        v2, snaps = s.rotate(early[:3], keys2)
        members = [s.member(k, v2, snaps) for k in keys2]
        cert2 = s.final_certificate(A, v2, members)

        # equal and higher: the adopter of version 1 keeps A, refuses T, and hands the certificates on
        for cert in (cert1, cert2):
            h = s.member(keys1[3], v1, [sa, sc, {s.sigil: [cert]}])
            self.assertEqual(h.records[s.sigil].tid, A)
            self.assertIn(cert, h.records[s.sigil].log)
            with self.assertRaises(Rejected):
                h.spend(s.req[T])
        # its own version's certificate is not "already held" because a later one is
        self.assertTrue(h.expire(s.sigil, cert1))
        self.assertIn(cert1, h.records[s.sigil].log)
        # lower: who enters a later version drops A, whatever else is handed with the certificate
        again = s.final_certificate(A, v2, members)
        for below, dropped in ((v1, False), (v2, True), (v2 + 1, True)):
            ev = classify_evidence(s.sigil, [*bind[s.sigil], cert1], s.X, s.net.registry, below=below)
            self.assertEqual((0, A) not in ev.binds, dropped, below)
        for log in ([cert2, cert1], [cert1, cert2], [again, cert1]):
            ev = classify_evidence(s.sigil, bind[s.sigil] + log, s.X, s.net.registry, below=v2)
            self.assertNotIn((0, A), ev.binds)
        v3, snaps = s.rotate(members[:3], fresh := [KeyPair.generate() for _ in range(4)])
        for k in fresh:
            w = s.member(k, v3, [*snaps, bind, {s.sigil: [cert2]}])
            self.assertNotEqual(w.records[s.sigil].tid, A, "the certified binding was not released")
            self.assertNotIn(A, [c[1] for c in w.records[s.sigil].candidates])

    def test_the_released_coin_moves_on(self):
        """Nobody but a faulty old member ever handed A on. The members of version 2 release it and seal
        another payment; a member of version 1 that adopts after that only keeps a binding nobody asks it
        about, and who enters version 3 with the same hand-over drops it."""
        s = Scene()
        s.net.clock.advance(10_000)
        A = s.A[2]
        v1, (sa, sb, sc) = s.rotate((s.a, s.b, s.c), keys1 := [KeyPair.generate() for _ in range(4)])
        early = [s.member(k, v1, [sb, sc]) for k in keys1[:3]]
        v2, snaps = s.rotate(early, keys2 := [KeyPair.generate() for _ in range(4)])
        members = [s.member(k, v2, snaps) for k in keys2]
        cert = s.final_certificate(A, v2, members)
        poison = {s.sigil: [s.bind_entry(A), cert]}
        late = s.member(keys1[3], v1, [sa, sc, poison])
        self.assertEqual(late.records[s.sigil].tid, A)
        paid = s._payment(s.carol)
        s._sign(paid)
        self.assertIsNotNone(s.seal(members, paid[2]), "a released coin is stuck")
        v3, snaps = s.rotate(members[:3], keys3 := [KeyPair.generate() for _ in range(4)])
        for k in keys3:
            self.assertEqual(s.member(k, v3, [*snaps, poison]).records[s.sigil].tid, paid[2])

    def test_a_later_final_one_is_not_lost_behind_an_earlier_ones_expiry(self):
        """The version 2 certificate reaches further than the version 1 one; both stay in the log, and the
        binding that only the version 2 one covers is dropped from version 3 on, not before."""
        s = SupersededScene()
        A = s.A[2]
        keys1 = [KeyPair.generate() for _ in range(4)]
        v1, (sa, sb, sc) = s.rotate((s.a, s.b, s.c), keys1)
        early = [s.member(k, v1, [sb, sc, {}]) for k in keys1]
        cert1 = s.final_certificate(A, v1, early)
        v2, snaps = s.rotate(early[:3], keys2 := [KeyPair.generate() for _ in range(4)])
        members = [s.member(k, v2, snaps) for k in keys2]
        s._sign(s.A)                                          # signed again: a later expiry
        longer = s.bind_entry(A)
        s.net.clock.advance(10_000)
        cert2 = s.final_certificate(A, v2, members)
        self.assertGreater(cert2["expires"], cert1["expires"])
        for below, dropped in ((v1, False), (v2, False), (v2 + 1, True)):
            ev = classify_evidence(s.sigil, [longer, cert1, cert2], s.X, s.net.registry, below=below)
            self.assertEqual((0, A) not in ev.binds, dropped, below)
            self.assertIn(cert2, ev.log)
            if not dropped:
                self.assertIn(cert1, ev.log)

    def test_a_contested_record_is_read_at_its_own_version(self):
        s = SupersededScene()
        A = s.A[2]
        v1, (sa, sb, sc) = s.rotate((s.a, s.b, s.c), keys1 := [KeyPair.generate() for _ in range(4)])
        early = [s.member(k, v1, [sb, sc, {}]) for k in keys1]
        v2, snaps = s.rotate(early[:3], keys2 := [KeyPair.generate() for _ in range(4)])
        members = [s.member(k, v2, snaps) for k in keys2]
        cert = s.final_certificate(A, v2, members)
        rec = Record(tid=CONTESTED, log=[s.bind_entry(A), cert], candidates=[[0, A, s.A[0]]])
        late = s.member(keys1[0], v1, [sa, sc])
        self.assertEqual(late._lone_survivor(s.sigil, rec), (0, A, s.A[0]))
        members[0].version = v2 + 1                           # as a member of a later version would read it
        self.assertIsNone(members[0]._lone_survivor(s.sigil, rec))
