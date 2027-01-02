"""Red team of seal reinforcement (``Wallet.reinforce_seals``) and of the seals a holder accepts.

A payee that convicted a signer of a seal asks the home's current members to vote the binding
again. These tests try to turn that (or the checks around it) into a second seal for one
generation, a vote an honest member would refuse if asked fresh, a seal whose quorum was never
valid, or a seal the payee accepts under a charter or constellation it does not trust. Each is
a property that must hold; each test names the attack it tries.
"""

import unittest
from unittest import mock

from sigil import InvalidDossier, Network, SealFailed, Wallet, model
from sigil.proofs import verify_seal
from sigil.wallet import request_seal
from sigil.witness import Conflict, Witness
from tests.adversary import Equivocator
from tests.test_security import manual_spend
from tests.test_seal_reinforcement import World


def other_tx(w, refs, payee, amount=None):
    """A second transition of the coin ``refs`` that Alice, the payer, also signed."""
    usd_amount = amount if amount is not None else w.alice.dossier.output(refs[0])["amount"]
    a = payee.address()
    return manual_spend(w.alice, refs, [model.parcel(w.X, w.usd, usd_amount, a["lock"], a["salt"])])


class OneSealPerGeneration(unittest.TestCase):
    def test_a_payer_cannot_get_a_second_seal_through_a_payees_reinforcement(self):
        """Alice signed T (weakly sealed: a quorum with the Byzantine vote) and T2 (the same coin to
        Carol). Bob convicts the Byzantine signer, so the reinforcement asks for T's seal again. The
        members bound to T answer T only; nobody seals T2, and the coin stays consumed once."""
        w = World()
        carol = Wallet("carol", w.net, w.X)
        refs, outs = w.alice.payment_outputs(w.usd, 100, w.bob.address())
        w.net.down.add(w.away.pk)
        tid = w.alice.transact(refs, outs)
        w.net.down.discard(w.away.pk)
        h2, _b2, _u2, reqs2 = manual_spend(
            w.alice, refs, [model.parcel(w.X, w.usd, 100, *(lambda a: (a["lock"], a["salt"]))(carol.address()))])
        tid2 = model.transition_id(h2)
        w.convict(w.bob)
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])          # reinforced: T
        with self.assertRaises(SealFailed) as e:                                       # T2 never sealed
            request_seal(w.net, reqs2[0], convicted=w.bob.policy.convicted)
        self.assertGreaterEqual(len(e.exception.conflicts), 3)
        sealed = {}
        for member in w.net.all_witnesses(w.X):
            for v in member.status(w.sigil)["votes"]:
                sealed.setdefault((v["gen"], v["tid"]), set()).add(v["witness"])
        for (_g, t), signers in sealed.items():
            if t == tid2:
                self.assertLessEqual(signers, {w.byz.pk}, "only the Byzantine member voted T2")
        self.assertEqual(w.bob.balance(w.usd), 100)

    def test_every_request_a_reinforcement_sends_is_for_the_binding_in_the_dossier(self):
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        sent = []
        real = Witness.spend

        def spy(self, req):
            sent.append(model.transition_id(req["header"]))
            return real(self, req)

        with mock.patch.object(Witness, "spend", spy):
            w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertTrue(sent)
        self.assertEqual(set(sent), {tid})

    def test_a_member_votes_again_only_for_the_binding_it_holds(self):
        """The same request for another transition of the coin is a Conflict that carries the held
        vote, however often and whoever asks; nothing in the member's record changes."""
        w = World()
        tid = w.weak_payment()
        refs = w.alice.dossier.transitions[tid]["body"]["inputs"]
        _h2, _b2, _u2, reqs2 = other_tx(w, refs, w.bob)
        held = [m for m in w.net.all_witnesses(w.X) if m.status(w.sigil)["tid"] == tid]
        self.assertGreaterEqual(len(held), 3)
        for m in held:
            before = (m.status(w.sigil), m.records[w.sigil].log[:])
            for _ in range(2):
                with self.assertRaises(Conflict):
                    m.spend(reqs2[0])
            self.assertEqual((m.status(w.sigil), m.records[w.sigil].log), before)


class NoSealWithoutAQuorum(unittest.TestCase):
    def test_a_seal_filed_under_another_transitions_key_is_refused(self):
        """A payer pays Carol with T2 (sealed), then sends Bob a dossier of T' (the same coin, never
        sealed) whose seal for T' is T2's seal filed under T''s key. The seal is valid, for a
        different transition: a holder checks what the seal says it is for, not the key."""
        w = World()
        carol = Wallet("carol", w.net, w.X)
        refs, outs = w.alice.payment_outputs(w.usd, 100, carol.address())
        tid2 = w.alice.transact(refs, outs)
        h, b, u, _reqs = other_tx(w, refs, w.bob)
        tid1 = w.alice.dossier.add_transition(h, b, u)
        d = w.alice.dossier.ancestry([tid1])
        d.seals[model.seal_key(w.sigil, tid1)] = w.alice.dossier.seals[model.seal_key(w.sigil, tid2)]
        with self.assertRaisesRegex(InvalidDossier, "another transition"):
            w.bob.receive(d, [model.ref(tid1, 0)])
        self.assertEqual(w.bob.balance(w.usd), 0)
        self.assertNotIn(model.seal_key(w.sigil, tid1), w.bob.dossier.seals)

    def test_a_seal_that_never_had_a_quorum_costs_the_members_nothing(self):
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        d = w.alice.dossier.ancestry([tid])
        key = model.seal_key(w.sigil, tid)
        d.seals[key] = dict(d.seals[key], votes=d.seals[key]["votes"][:3])        # one short of a quorum
        with mock.patch("sigil.wallet.request_seal") as asked:
            with self.assertRaises(InvalidDossier):
                w.bob.receive(d, [model.ref(tid, 0)])
        asked.assert_not_called()

    def test_a_forged_fresh_seal_is_not_kept(self):
        """The members answer a re-vote with votes for another transition, a retired version, or
        garbage; what does not make a quorum under our policy is never stored."""
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        key = model.seal_key(w.sigil, tid)
        good = w.alice.dossier.seals[key]
        before = dict(w.bob.dossier.seals)
        junk = dict(good, version=7)                                              # a charter nobody knows
        with mock.patch("sigil.wallet.request_seal", return_value=junk):
            with self.assertRaises(InvalidDossier):
                w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        weak = dict(good)                                                         # the same weak seal again
        with mock.patch("sigil.wallet.request_seal", return_value=weak):
            with self.assertRaises(InvalidDossier):
                w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(w.bob.dossier.seals, before)
        self.assertEqual(w.bob.balance(w.usd), 0)

    def test_a_constellation_we_do_not_trust_is_never_asked(self):
        """A payment homed in a constellation the payee does not trust is refused before any
        reinforcement: its members receive no request from the payee."""
        net = Network()
        X = net.create_constellation("x")
        Y = net.create_constellation("y", 5, byzantine={0: Equivocator})
        mallory = Wallet("mallory", net, Y)
        bob = Wallet("bob", net, X, trusted=[X])
        usd = mallory.issue("USD", 100)
        refs, outs = mallory.payment_outputs(usd, 10, {"home": Y, **{k: v for k, v in mallory.address(Y).items() if k != "home"}})
        net.down.add(net.all_witnesses(Y)[4].pk)
        tid = mallory.transact(refs, outs)
        net.down.discard(net.all_witnesses(Y)[4].pk)
        self.assertFalse(bob.policy.trusts(Y))
        asked = []
        real = Witness.spend

        def spy(self, req):
            asked.append(self.pk)
            return real(self, req)

        with mock.patch.object(Witness, "spend", spy):
            with self.assertRaisesRegex(InvalidDossier, "untrusted"):
                bob.receive(mallory.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(asked, [])

    def test_a_reinforced_seal_counts_only_charter_members_we_hold(self):
        """What reinforcement stores verifies against OUR registry and OUR convictions."""
        w = World()
        tid = w.weak_payment()
        w.convict(w.bob)
        w.bob.receive(w.alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        stored = w.bob.dossier.seals[model.seal_key(w.sigil, tid)]
        self.assertTrue(verify_seal(stored, w.bob.network.registry, w.bob.policy.convicted))
        others = [v for v in stored["votes"] if v["witness"] != w.byz.pk]
        self.assertGreaterEqual(len(others), 4, "a quorum without the convicted vote")


if __name__ == "__main__":
    unittest.main()
