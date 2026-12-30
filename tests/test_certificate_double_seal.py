"""One seal per coin with release certificates (SPEC §5.8), in the shape of formal/MC_lrotd.tla.

A certificate can be stored in part, late or never, by someone who follows no release rule, while members and
standby members of a later version adopt at different times. A certificate that dropped bindings wherever it
turned up let a later version lose a binding that had already been SEALED, and seal a second spend of the coin.
Here: a hostile owner (it keeps no pledge), and one faulty key that hands an expired authorisation over.

Every test drives real Witness, StandbyMember and Wallet objects; only the order of the steps is chosen.
"""

import unittest

from sigil import KeyPair, Network, Wallet, model
from sigil.charter import charter_body, charter_hash
from sigil.proofs import release_cert_key, verify_seal
from sigil.succession import Standby
from sigil.witness import Rejected, Witness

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
