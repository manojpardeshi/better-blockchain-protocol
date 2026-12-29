"""The size of what an owner signs (SPEC §5.1 step 2a, §5.3 "Reply size"): a wallet never authorises what a
witness would refuse, and STATUS never sends an authorisation larger than a SPEND takes."""

import unittest

from sigil import Network, Wallet, locks, model
from sigil.crypto import KeyPair
from sigil.encoding import canonical
from sigil.witness import MAX_AUTH_BYTES, Rejected
from tests.test_evidence_bounds import Coin

BIG = "s" * MAX_AUTH_BYTES


class TheWalletRefusesAtTheEntrance(unittest.TestCase):
    def setUp(self):
        self.net = Network()
        self.X = self.net.create_constellation("x", 4)
        self.alice, self.bob = Wallet("alice", self.net, self.X), Wallet("bob", self.net, self.X)
        self.usd = self.alice.issue("USD", 100)
        (self.coin,) = self.alice.holdings.values()

    def assert_refused(self, header, body, extra=None):
        with self.assertRaisesRegex(ValueError, "authorisation too large"):
            self.alice.authorise(header, body, extra)
        self.assertEqual((self.alice.pledged, self.alice.pending), ({}, {}))    # nothing signed, nothing stuck

    def payment(self, **header_extra):
        refs, outs = self.alice.payment_outputs(self.usd, 10, self.bob.address())
        header, body, _ = self.alice.prepare(refs, outs)
        return dict(header, **header_extra), body

    def test_a_header_over_the_limit(self):
        self.assert_refused(*self.payment(note=BIG))

    def test_what_another_party_adds_to_the_unlock_counts_too(self):
        header, body = self.payment()
        self.assert_refused(header, body, {self.coin["sigil"]: {"preimages": {"a" * 64: "ab" * MAX_AUTH_BYTES}}})

    def test_a_salt_over_the_limit(self):
        parcel = self.coin["parcel"]
        self.coin["parcel"] = dict(parcel, salt=BIG)
        self.coin["sigil"] = model.sigil_of(self.coin["parcel"])
        header = model.header([[self.coin["sigil"], 0]], {"inputs": [self.coin["ref"]]})
        self.assert_refused(header, {"inputs": [self.coin["ref"]]})

    def test_just_under_the_limit_is_sealed(self):
        header, body = self.payment()
        unlock = locks.empty_unlock(int(self.alice.clock()) + self.alice.pledge_ttl)
        unlock["sigs"][self.coin["parcel"]["lock"]["pk"]] = "0" * 128
        parcel = self.coin["parcel"]
        auth = {"home": parcel["home"], "lock": parcel["lock"], "salt": parcel["salt"], "unlock": unlock,
                "header": dict(header, note="")}
        header["note"] = "n" * (MAX_AUTH_BYTES - len(canonical(auth)))
        unlocks = self.alice.authorise(header, body)
        self.assertEqual(len(self.alice.seal(header, body, unlocks)[0]["votes"]), 4)


class StatusLeavesOutWhatIsTooLarge(unittest.TestCase):
    """A store an earlier build wrote, or a handover: an entry whose signed parts are over the limit."""

    def oversized(self):
        c = Coin()
        header = dict(c.header(0, "1"), note=BIG)
        return c, header, c.auth(header)

    def test_a_record_reports_the_binding_without_the_evidence(self):
        c, header, a = self.oversized()
        w = c.net.witnesses(c.X)[0]
        with self.assertRaisesRegex(Rejected, "authorisation too large"):
            w.spend(c.req(a))
        w.spend(c.req(c.auth(c.header(0, "1"))))
        rec = w.records[c.s]
        rec.tid, rec.votes = model.transition_id(header), []
        rec.log = [{"kind": "bind", "gen": 0, "auth": a}]
        st = w.status(c.s, 0)
        self.assertEqual((st["tid"], st["auths"]), (model.transition_id(header), []))

    def test_an_adopter_keeps_it_and_does_not_send_it(self):
        c, header, a = self.oversized()
        w = c.rotate({c.s: [{"kind": "bind", "gen": 0, "auth": a}]})
        self.assertEqual(w.records[c.s].tid, model.transition_id(header))    # never dropped: it may be sealed
        self.assertEqual(w.status(c.s, 0)["auths"], [])

    def test_a_standby_member_likewise(self):
        net = Network()
        X = net.create_constellation("x", 4, successor={"n": 4, "dead_man": 1000})
        owner = KeyPair.generate()
        lock = locks.sig(owner.pk)
        s = model.sigil_of(model.parcel(X, "a", 1, lock, "s"))
        header = {"inputs": [[s, 0]], "body": "1" * 64, "note": BIG}
        tid = model.transition_id(header)
        u = locks.empty_unlock(int(net.clock()) + 100)
        u["sigs"][owner.pk] = locks.sign_unlock(owner, s, tid, u["expires"])
        m = net.committees[X][0]
        m.mirror[s] = [{"kind": "bind", "gen": 0, "auth": {"home": X, "lock": lock, "salt": "s", "unlock": u,
                                                           "header": header}}]
        m._add_mirrored(s, 0, tid)
        st = m.status(s, 0)
        self.assertEqual((st["bindings"], st["auths"]), ([[0, tid]], []))


if __name__ == "__main__":
    unittest.main()
