"""Every way a wallet can drop, forget or lose a pledge, and what a witness may already hold then.

``Wallet.pledged`` is written by ``authorise`` (adds), and shrunk only by: ``unpledge_if_unbound`` (the
sweep of rule 3, SPEC §4), ``abort`` (a death proof, Lemma 2), ``finalise`` (the input is sealed away),
and ``wallet_store.load`` (a spent input). A pledge can also be *forgotten* by a stale file or a crash.
``test_pledge_release_currency`` pins the sweep against stale views; these pin the other paths:

* a pledge renewed while its release sweep is in flight is not dropped (the one hole found by reading);
* a pledge restored from a file keeps gating the release, a legacy one included;
* a stale backup that lacks the pledge still refuses to sign a second transition once a member shows a vote;
* a failed save of a pledge means no unlock was ever returned;
* a crash after an in-memory release leaves the pledge in the file (the safe direction);
* ``abort`` frees nothing without a death proof, and a sealed transition has none;
* ``finalise`` of one coin and ``represent_releases`` never touch another coin's pledge.
"""

import json
import os
import shutil
import tempfile
import unittest

from sigil import Network, Wallet, model, wallet_store
from sigil.wallet import find_death_proof, request_seal
from tests.test_pledge_release_currency import authorised, expired
from tests.test_security import manual_spend


class Base(unittest.TestCase):
    def setUp(self):
        self.net = Network()
        self.X = self.net.create_constellation("orion")
        self.dir = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.dir, True)

    def saved(self, wallet, name="w"):
        path = os.path.join(self.dir, name)
        wallet_store.save(wallet, path)
        return path


class RenewalDuringTheSweep(Base):
    def test_a_pledge_renewed_while_the_sweep_runs_is_not_dropped(self):
        alice, req, s = authorised(self.net, self.X)
        header = req["header"]
        tid = model.transition_id(header)
        body = alice.pending[tid]["body"]
        expired(self.net, alice)
        before = alice.pledged[s]
        w0 = self.net.members[self.X][0]
        real, fired = w0.status, []

        def status(sigil):
            out = real(sigil)
            if not fired:
                fired.append(1)
                alice.authorise(header, body)       # renewed: new unlocks may now be on the wire
            return out

        w0.status = status
        self.assertFalse(alice.unpledge_if_unbound(s))
        self.assertIn(s, alice.pledged)
        self.assertGreater(alice.pledged[s][2], before[2])
        del w0.status

    def test_control_without_a_renewal_the_same_sweep_frees_it(self):
        alice, _req, s = authorised(self.net, self.X)
        expired(self.net, alice)
        self.assertTrue(alice.unpledge_if_unbound(s))


class RestoredFromFile(Base):
    def test_a_restored_pledge_still_waits_for_the_members(self):
        alice, req, s = authorised(self.net, self.X)
        self.net.members[self.X][1].spend(req)
        loaded = wallet_store.load(self.saved(alice), self.net)
        expired(self.net, loaded)
        self.assertEqual(loaded.pledged[s], alice.pledged[s])
        self.assertFalse(loaded.unpledge_if_unbound(s))
        self.assertIn(s, loaded.pledged)

    def test_a_legacy_pledge_without_expiry_still_waits_for_the_members(self):
        alice, req, s = authorised(self.net, self.X)
        self.net.members[self.X][1].spend(req)
        path = self.saved(alice)
        with open(os.path.join(path, "state.json")) as f:
            state = json.load(f)
        state["pledged"][s] = state["pledged"][s][:2]
        with open(os.path.join(path, "state.json"), "w") as f:
            json.dump(state, f)
        loaded = wallet_store.load(path, self.net)
        self.assertEqual(loaded.pledged[s][2], 0)
        self.assertFalse(loaded.unpledge_if_unbound(s))
        # control: nothing voted, so the same legacy pledge may go
        net2 = Network()
        X2 = net2.create_constellation("orion")
        a2, _r, s2 = authorised(net2, X2)
        p2 = self.saved(a2, "legacy2")
        with open(os.path.join(p2, "state.json")) as f:
            st = json.load(f)
        st["pledged"][s2] = st["pledged"][s2][:2]
        with open(os.path.join(p2, "state.json"), "w") as f:
            json.dump(st, f)
        self.assertTrue(wallet_store.load(p2, net2).unpledge_if_unbound(s2))

    def test_a_crash_after_an_in_memory_release_leaves_the_pledge_in_the_file(self):
        alice, _req, s = authorised(self.net, self.X)
        path = self.saved(alice)                   # the last save: the pledge is in it
        expired(self.net, alice)
        self.assertTrue(alice.unpledge_if_unbound(s))   # released in memory only, then the process dies
        again = wallet_store.load(path, self.net)
        self.assertIn(s, again.pledged)            # forgetting a release is the safe direction

    def test_a_stale_backup_without_the_pledge_refuses_once_a_member_shows_the_vote(self):
        alice = Wallet("alice", self.net, self.X)
        bob = Wallet("bob", self.net, self.X)
        usd = alice.issue("USD", 100)
        backup = self.saved(alice)                 # taken before any authorisation
        refs, outs = alice.payment_outputs(usd, 100, bob.address())
        header, body, _tid = alice.prepare(refs, outs)
        unl = alice.authorise(header, body)
        (s, _g), = header["inputs"]
        p = alice.dossier.output(refs[0])
        self.net.members[self.X][2].spend({"sigil": s, "header": header, "home": self.X, "lock": p["lock"],
                                           "salt": p["salt"], "unlock": unl[s]})
        restored = wallet_store.load(backup, self.net)
        self.assertNotIn(s, restored.pledged)      # the pledge is gone with the file
        r2, o2 = restored.payment_outputs(usd, 100, Wallet("carol", self.net, self.X).address())
        h2, b2, _ = restored.prepare(r2, o2)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            restored.authorise(h2, b2)
        self.assertNotIn(s, restored.pledged)

    def test_control_the_same_stale_backup_signs_when_no_member_holds_anything(self):
        alice = Wallet("alice", self.net, self.X)
        bob = Wallet("bob", self.net, self.X)
        usd = alice.issue("USD", 100)
        restored = wallet_store.load(self.saved(alice), self.net)
        refs, outs = restored.payment_outputs(usd, 100, bob.address())
        h, b, _ = restored.prepare(refs, outs)
        restored.authorise(h, b)
        self.assertEqual(len(restored.pledged), 1)


class FailedSave(Base):
    def test_a_pledge_that_cannot_be_saved_returns_no_unlock(self):
        alice = Wallet("alice", self.net, self.X)
        bob = Wallet("bob", self.net, self.X)
        usd = alice.issue("USD", 100)
        refs, outs = alice.payment_outputs(usd, 100, bob.address())
        header, body, _ = alice.prepare(refs, outs)

        def full_disk(_w):
            raise OSError("disk full")

        alice.on_pledge = full_disk
        with self.assertRaises(OSError):
            alice.authorise(header, body)          # nothing returned, so nothing can reach a witness
        for w in self.net.members[self.X]:
            s = header["inputs"][0][0]
            self.assertEqual(w.status(s)["votes"], [])


class AbortPath(Base):
    def split(self):
        """T1 has one vote; a rival transition has the other three (a quorum): T1 can never be sealed."""
        alice, bob, carol = (Wallet(n, self.net, self.X) for n in ("alice", "bob", "carol"))
        usd = alice.issue("USD", 100)
        refs, outs = alice.payment_outputs(usd, 100, bob.address())
        header, body, _t = alice.prepare(refs, outs)
        unl = alice.authorise(header, body)
        (s, _g), = header["inputs"]
        p = alice.dossier.output(refs[0])
        req1 = {"sigil": s, "header": header, "home": self.X, "lock": p["lock"], "salt": p["salt"], "unlock": unl[s]}
        a = carol.address()
        _h2, _b2, _u2, (req2,) = manual_spend(alice, refs, [model.parcel(self.X, usd, 100, a["lock"], a["salt"])])
        return alice, header, s, req1, req2

    def test_without_a_death_proof_abort_frees_nothing(self):
        alice, header, s, req1, _req2 = self.split()
        ws = self.net.members[self.X]
        ws[0].spend(req1)
        with self.assertRaisesRegex(ValueError, "no proof"):
            alice.abort(header)
        self.assertIn(s, alice.pledged)
        self.assertIn(model.transition_id(header), alice.pending)

    def test_a_sealed_transition_has_no_death_proof(self):
        alice, header, s, req1, _req2 = self.split()
        request_seal(self.net, req1)                # sealed, but alice has not finalised yet
        with self.assertRaisesRegex(ValueError, "no proof"):
            alice.abort(header)
        self.assertIn(s, alice.pledged)

    def test_a_death_proof_alone_does_not_free_a_coin_a_quorum_is_still_bound_on(self):
        """T1 is provably dead, yet three members stay bound to the rival: the coin is not spendable at
        g + 1 there, so the pledge and the pending transition stay and abort can be retried."""
        alice, header, s, req1, req2 = self.split()
        ws = self.net.members[self.X]
        ws[0].spend(req1)
        for w in ws[1:]:
            w.spend(req2)
        self.assertEqual(alice.abort(header), [])
        self.assertIn(s, alice.pledged)
        self.assertIn(model.transition_id(header), alice.pending)
        self.assertEqual(ws[0].status(s)["gen"], header["inputs"][0][1] + 1)   # but T1's vote was released there

    def test_representing_a_release_never_touches_the_pledges(self):
        alice, header, s, req1, req2 = self.split()
        ws = self.net.members[self.X]
        ws[0].spend(req1)
        for w in ws[1:]:
            w.spend(req2)
        tid = model.transition_id(header)
        proof = find_death_proof(self.net, header, tid, alice._parcels_for(header))
        self.assertIsNotNone(proof)
        alice.aborted[s] = {"gen": header["inputs"][0][1], "tid": tid, "proof": proof}
        before = dict(alice.pledged)
        alice._represent_release(s, self.X, header["inputs"][0][1] + 1)
        self.assertEqual(alice.pledged, before)


class FinalisePath(Base):
    def test_finalising_one_coin_keeps_the_pledge_of_another(self):
        alice, bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        usd, eur = alice.issue("USD", 100), alice.issue("EUR", 50)
        refs, outs = alice.payment_outputs(usd, 100, bob.address())
        header, body, _ = alice.prepare(refs, outs)
        alice.authorise(header, body)               # the USD coin is pledged, nothing sent
        pledged = dict(alice.pledged)
        r2, o2 = alice.payment_outputs(eur, 50, bob.address())
        alice.transact(r2, o2)                      # the EUR coin is spent and finalised
        self.assertEqual(alice.pledged, pledged)


if __name__ == "__main__":
    unittest.main()
