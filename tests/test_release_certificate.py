"""Release certificates (SPEC §5.8): a pledge released by expiry stays released in every later version.

A hand-over cannot tell a faulty member's copy of a real authorisation from the one copy of a binding that a
single honest member voted, so ADOPT and STANDBY keep it. The release therefore leaves a positive trace: every
member signs that it holds nothing of the transition, and every member keeps the certificate, which voids that
authorisation wherever a later hand-over finds it. These tests cover both directions: the replay is refused,
and ≤ f faulty members can neither forge a certificate nor use one to kill a binding an honest member holds.
"""

import tempfile
import unittest

from sigil import KeyPair, Network, Wallet, model
from sigil.proofs import release_cert_key, verify_seal
from sigil.store import WitnessStore
from sigil.witness import MAX_RELEASE_CERTS, Rejected, Unsupported, Witness, classify_evidence

DEAD = 100


class Payment:
    """Alice authorises a payment to bob and it reaches nobody (unless a test sends it)."""

    def __init__(self, net: Network, **kw):
        self.net = net
        self.X = net.create_constellation("x", 4, **kw)
        self.alice, self.bob = Wallet("alice", net, self.X), Wallet("bob", net, self.X)
        self.usd = self.alice.issue("USD", 100)
        self.sigil = next(h["sigil"] for h in self.alice.holdings.values())
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        self.header, self.body, self.tid = self.alice.prepare(refs, outs)
        self.unlocks = self.alice.authorise(self.header, self.body)
        parcel = self.alice.dossier.output(self.body["inputs"][0])
        self.req = {"sigil": self.sigil, "header": self.header, "home": self.X, "lock": parcel["lock"],
                    "salt": parcel["salt"], "unlock": self.unlocks[self.sigil]}

    def members(self):
        return self.net.all_witnesses(self.X)

    def expire(self):
        self.net.clock.advance(10_000)

    def bind_entry(self, req=None):
        req = req or self.req
        return {"kind": "bind", "gen": 0, "auth": {k: req[k] for k in ("home", "lock", "salt", "unlock", "header")}}

    def spend_all(self, members, req=None):
        votes = []
        for w in members:
            try:
                votes.append(w.spend(req or self.req))
            except Rejected:
                pass
        return votes

    def certificate(self) -> dict:
        """The certificate the members hold after a release."""
        (cert,) = [e for e in self.members()[0].records[self.sigil].log if e["kind"] == "expired"]
        return cert

    def statements(self, members, version=0) -> dict:
        out = {}
        for w in members:
            try:
                out[w.pk] = w.unheld(dict(self.req, version=version))["sig"]
            except Rejected:
                pass
        return out

    def cert(self, sigs, standby=None, version=0, gen=0, tid=None, expires=None) -> dict:
        return {"kind": "expired", "version": version, "gen": gen, "tid": tid or self.tid,
                "expires": self.req["unlock"]["expires"] if expires is None else expires,
                "sigs": sigs, "standby": standby or {}}


class TheCertificate(unittest.TestCase):
    def test_a_release_leaves_it_at_every_member_and_standby_member(self):
        keys = [KeyPair.generate() for _ in range(4)]
        p = Payment(Network(), successor={"keys": keys, "dead_man": DEAD})
        p.expire()
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])
        cert = p.certificate()
        self.assertEqual(release_cert_key(p.sigil, cert, p.X, p.net.registry),
                         (0, p.tid, p.req["unlock"]["expires"]))
        for w in p.members():
            self.assertIn(cert, w.records[p.sigil].log)
        for m in p.net.committees[p.X]:
            self.assertIn(cert, m.mirror[p.sigil])

    def test_a_replay_is_refused_after_a_takeover(self):
        """The committee path: a faulty standby member hands the authorisation to the successor."""
        keys = [KeyPair.generate() for _ in range(4)]
        p = Payment(Network(), successor={"keys": keys, "dead_man": DEAD})
        p.expire()
        self.assertTrue(p.alice.unpledge_if_unbound(p.sigil))
        faulty = p.net.committees[p.X][3]
        faulty.mirror.setdefault(p.sigil, []).append(p.bind_entry())
        old = p.members()
        p.net.down.update(w.pk for w in old)
        for m in p.net.committees[p.X]:
            m.probe(p.net.witnesses(p.X))
        p.net.clock.advance(DEAD + 1)
        p.net.succeed(p.X, [KeyPair.generate() for _ in range(4)])
        new = p.members()
        for w in new:
            self.assertIsNone(w.status(p.sigil)["tid"])
        self.assertEqual(p.spend_all(new), [])

    def test_an_authorisation_signed_again_afterwards_is_not_voided(self):
        p = Payment(Network())
        p.expire()
        self.assertTrue(p.alice.unpledge_if_unbound(p.sigil))
        unlocks = p.alice.authorise(p.header, p.body)         # the same transition, a later expiry
        again = dict(p.req, unlock=unlocks[p.sigil])
        p.members()[0].spend(again)                           # one honest member holds the new one
        p.net.down.update(w.pk for w in p.members()[3:])
        p.net.rotate(p.X, [KeyPair.generate() for _ in range(4)])
        p.net.down.clear()
        p.expire()
        new = p.members()
        votes = p.spend_all(new, again)
        self.assertEqual(len(votes), 4)
        self.assertTrue(verify_seal(model.seal_from_votes(votes), p.net.registry))

    def test_it_survives_a_restart(self):
        with tempfile.TemporaryDirectory() as d:
            p = Payment(Network())
            old = p.members()[0]
            w = Witness(old.kp, p.net.registry, p.net.clock, store=WitnessStore(f"{d}/w.db"))
            w.join(p.X, 0)
            p.net.members[p.X][0] = w
            p.expire()
            self.assertTrue(p.alice.unpledge_if_unbound(p.sigil))
            cert = p.certificate()
            w.store.close()
            w = Witness(old.kp, p.net.registry, p.net.clock, store=WitnessStore(f"{d}/w.db"))
            self.assertIn(cert, w.records[p.sigil].log)
            w.store.close()


class ABindingHeldByOneHonestMemberStillCompletes(unittest.TestCase):
    def setUp(self):
        self.p = Payment(Network())
        self.holder = self.p.members()[0]
        self.holder.spend(self.p.req)                         # one member alone ever saw the request
        self.p.expire()

    def complete_in_the_next_version(self):
        p = self.p
        p.net.down.update(w.pk for w in p.members()[3:])      # the holder is in the hand-over
        p.net.rotate(p.X, [KeyPair.generate() for _ in range(4)])
        p.net.down.clear()
        votes = p.spend_all(p.members())
        self.assertEqual(len(votes), 4)
        self.assertTrue(verify_seal(model.seal_from_votes(votes), p.net.registry))

    def test_it_completes(self):
        self.assertFalse(self.p.alice.unpledge_if_unbound(self.p.sigil))
        self.complete_in_the_next_version()

    def test_no_certificate_can_be_made_over_it(self):
        """A faulty member that was shown the authorisation collects every statement it can, signs with its own
        key, and hands the result to the members and to the next version: the holder's statement is missing."""
        p = self.p
        members = p.members()
        with self.assertRaisesRegex(Rejected, "holds the binding"):
            self.holder.unheld(dict(p.req, version=0))
        sigs = p.statements(members[1:])
        self.assertEqual(len(sigs), 3)
        faulty = members[3]
        for forged in (p.cert(sigs),                                               # one member missing
                       p.cert(dict(sigs, **{self.holder.pk: sigs[faulty.pk]})),    # another's signature for it
                       p.cert(dict(sigs, **{self.holder.pk: "00" * 64}))):
            self.assertIsNone(release_cert_key(p.sigil, forged, p.X, p.net.registry))
            with self.assertRaises(Rejected):
                members[1].expire(p.sigil, forged)
            faulty.records.setdefault(p.sigil, type(self.holder.records[p.sigil])()).log.append(forged)
        self.complete_in_the_next_version()

    def test_the_certificate_of_another_transition_or_an_earlier_expiry_does_not_touch_it(self):
        p = self.p
        keys = {w.pk: w.kp for w in p.members()}              # (every key: more than f faulty, to build them)

        def signed(**kw):
            c = dict(p.cert({}, **kw), stored=True)          # the final form: only it drops anything
            body = model.release_payload(p.X, c["version"], p.sigil, c["gen"], c["tid"], c["expires"])
            c["sigs"] = {pk: kp.sign("stored", body) for pk, kp in keys.items()}
            return c
        bind = p.bind_entry()
        for cert in (signed(tid="ab" * 32), signed(gen=1), signed(expires=p.req["unlock"]["expires"] - 1)):
            ev = classify_evidence(p.sigil, [bind, cert], p.X, p.net.registry)
            self.assertIn((0, p.tid), ev.binds)
        ev = classify_evidence(p.sigil, [bind, signed()], p.X, p.net.registry)
        self.assertNotIn((0, p.tid), ev.binds)
        self.assertEqual([e["kind"] for e in ev.log], ["expired"])
        bare = {k: v for k, v in signed().items() if k != "stored"}
        body = model.release_payload(p.X, 0, p.sigil, 0, p.tid, bare["expires"])
        bare["sigs"] = {pk: kp.sign("unheld", body) for pk, kp in keys.items()}
        self.assertIsNotNone(release_cert_key(p.sigil, bare, p.X, p.net.registry))
        ev = classify_evidence(p.sigil, [bind, bare], p.X, p.net.registry)
        self.assertIn((0, p.tid), ev.binds)                   # carried and vetoed on, never a drop
        self.assertEqual([e["kind"] for e in ev.log], ["bind", "expired"])
        # A seal of the transition outranks any certificate: it was bound by a quorum after all.
        votes = [w._vote(p.sigil, 0, p.tid) for w in p.members()]
        seal = {"kind": "seal", "gen": 0, "tid": p.tid, "seal": model.seal_from_votes(votes)}
        ev = classify_evidence(p.sigil, [bind, signed(), seal], p.X, p.net.registry)
        self.assertIn((0, p.tid), ev.binds)


class ABindingHeldByOneHonestStandbyMemberSurvives(unittest.TestCase):
    """The request was mirrored while it was live and reached no member. A careless or hostile holder of a key
    in the lock skips the wallet's STATUS step, collects every statement it can once the authorisation expired,
    and hands the result to everyone: a certificate must not come out of it (the trace of
    formal/MC_lrotc_quorumstandby_mutant.cfg)."""

    def setUp(self):
        keys = [KeyPair.generate() for _ in range(4)]
        self.p = p = Payment(Network(), successor={"keys": keys, "dead_man": DEAD})
        self.committee = p.net.committees[p.X]
        self.holder = self.committee[0]
        self.holder.mirror_bind(dict(p.req, version=0))
        p.expire()

    def careless_certificate(self) -> dict:
        p, standby = self.p, {}
        for m in self.committee:
            try:
                standby[m.pk] = m.unheld(dict(p.req, version=0))["sig"]
            except Rejected:
                self.assertIs(m, self.holder)
        sigs = p.statements(p.members())
        self.assertEqual((len(sigs), len(standby)), (4, 3))          # a quorum of the committee, not all of it
        return p.cert(sigs, standby)

    def test_no_certificate_comes_of_it(self):
        p, cert = self.p, self.careless_certificate()
        self.assertIsNone(release_cert_key(p.sigil, cert, p.X, p.net.registry))
        for w in [*p.members(), *self.committee]:
            with self.assertRaisesRegex(Rejected, "invalid release certificate"):
                w.expire(p.sigil, cert)
        ev = classify_evidence(p.sigil, [p.bind_entry(), cert], p.X, p.net.registry)
        self.assertIn((0, p.tid), ev.binds)

    def test_the_successor_inherits_the_binding_and_completes_it(self):
        p, cert = self.p, self.careless_certificate()
        for w in [*p.members(), *self.committee]:
            try:
                w.expire(p.sigil, cert)
            except Rejected:
                pass
        self.committee[3].mirror.setdefault(p.sigil, []).append(cert)     # a faulty one hands it over anyway
        p.net.down.update(w.pk for w in p.members())
        for m in self.committee:
            m.probe(p.net.witnesses(p.X))
        p.net.clock.advance(DEAD + 1)
        p.net.succeed(p.X, [KeyPair.generate() for _ in range(4)])
        p.net.down.clear()
        new = p.members()
        votes = p.spend_all(new)
        self.assertEqual(len(votes), 4, "the mirrored binding was voided")
        self.assertTrue(verify_seal(model.seal_from_votes(votes), p.net.registry))


class Refuses(Witness):
    def unheld(self, req):
        raise Rejected("no")


class Old(Witness):
    """A daemon from before release certificates."""

    def unheld(self, req):
        raise Unsupported("unknown method 'unheld'")

    def expire(self, sigil, cert):
        raise Unsupported("unknown method 'expire'")


class WhoCanHoldBackARelease(unittest.TestCase):
    def release(self, byzantine):
        p = Payment(Network(), byzantine=byzantine)
        p.expire()
        return p, p.alice.unpledge_if_unbound(p.sigil)

    def test_a_member_that_gives_no_statement_keeps_the_pledge(self):
        p, released = self.release({3: Refuses})
        self.assertFalse(released)
        self.assertIn(p.sigil, p.alice.pledged)

    def test_a_silent_standby_member_keeps_the_pledge(self):
        """Every standby member signs or nothing is released; the wallet's STATUS step needs them all already."""
        keys = [KeyPair.generate() for _ in range(4)]
        p = Payment(Network(), successor={"keys": keys, "dead_man": DEAD})
        p.expire()
        silent = p.net.committees[p.X][3]

        def refuse(_req):
            raise Rejected("no")

        silent.unheld = refuse
        self.assertFalse(p.alice.unpledge_if_unbound(p.sigil))
        self.assertIn(p.sigil, p.alice.pledged)
        del silent.unheld
        self.assertTrue(p.alice.unpledge_if_unbound(p.sigil))

    def test_an_entry_that_only_says_it_stored_does_not_stand_in_for_the_member(self):
        """Two listed entries claim one member's key: the certificate must be stored at both."""
        p = Payment(Network())
        p.expire()
        real = p.members()[0]

        class SaysStored:
            pk = real.pk

            def __getattr__(self, name):
                return getattr(real, name)

            def expire(self, _sigil, _cert):
                return True

        def refuse(_sigil, _cert):
            raise Rejected("no")

        p.net.members[p.X].insert(0, SaysStored())
        real.expire = refuse
        self.assertFalse(p.alice.unpledge_if_unbound(p.sigil))
        self.assertIn(p.sigil, p.alice.pledged)

    def test_one_member_claiming_to_be_old_cannot_switch_the_certificate_off(self):
        p, released = self.release({3: Old})
        self.assertFalse(released)

    def test_a_home_of_older_daemons_releases_as_before(self):
        p, released = self.release({2: Old, 3: Old})
        self.assertTrue(released)
        self.assertNotIn(p.sigil, p.members()[0].records)

    def test_a_frozen_member_signs_and_keeps_nothing(self):
        p = Payment(Network())
        p.expire()
        sigs = p.statements(p.members())
        w = p.members()[0]
        w.frozen = True
        with self.assertRaisesRegex(Rejected, "not active"):
            w.unheld(dict(p.req, version=0))
        with self.assertRaisesRegex(Rejected, "not active"):
            w.expire(p.sigil, p.cert(sigs))

    def test_a_statement_needs_an_expired_authorisation_signed_by_a_holder(self):
        p = Payment(Network())
        w = p.members()[0]
        with self.assertRaisesRegex(Rejected, "not expired"):
            w.unheld(dict(p.req, version=0))
        p.expire()
        unsigned = dict(p.req, unlock=dict(p.req["unlock"], sigs={}), version=0)
        stranger = KeyPair.generate()
        other = dict(p.req, version=0,
                     unlock=dict(p.req["unlock"], sigs={stranger.pk: next(iter(p.req["unlock"]["sigs"].values()))}))
        for req in (unsigned, other, dict(p.req, version=1), dict(p.req, version=0, home="ab" * 32)):
            with self.assertRaises(Rejected):
                w.unheld(req)

    def test_the_number_kept_for_one_sigil_is_bounded(self):
        p = Payment(Network())
        p.expire()
        members = p.members()
        w = members[0]
        for i in range(MAX_RELEASE_CERTS + 1):
            body = model.release_payload(p.X, 0, p.sigil, 0, f"{i:064x}", 5)
            cert = p.cert({m.pk: m.kp.sign("unheld", body) for m in members}, tid=f"{i:064x}", expires=5)
            if i < MAX_RELEASE_CERTS:
                self.assertTrue(w.expire(p.sigil, cert))
                self.assertTrue(w.expire(p.sigil, cert))       # again: kept once
            else:
                with self.assertRaisesRegex(Rejected, "too many"):
                    w.expire(p.sigil, cert)
        self.assertEqual(len(w.records[p.sigil].log), MAX_RELEASE_CERTS)


if __name__ == "__main__":
    unittest.main()
