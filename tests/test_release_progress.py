"""A release that never becomes final (SPEC §5.8, "What it does not do" 3): seen, resumed, and recovered from.

The veto and the final-only drop are unchanged here. What is under test is the wallet: it keeps the progress of
a release, retries it when members were only silent, reports a coin a replay has left stuck, and completes the
payment (a later authorisation, which no certificate covers) only when asked.
"""

import tempfile
import unittest

from sigil import KeyPair, Network, wallet_store
from sigil.witness import Rejected, Unsupported, Witness
from tests.test_release_certificate import Old, Payment


class NoReceipt(Witness):
    """A daemon from before storage receipts: it keeps a bare certificate and signs no receipt."""

    def receipt(self, sigil, cert):
        raise Unsupported("unknown method 'receipt'")


class Unreachable(Rejected):
    pass


def unreachable(*_args):
    raise Unreachable("no answer")


def replay_after_release(p: Payment):
    """A faulty member hands the released authorisation to the next version."""
    p.members()[3].records[p.sigil].log.append(p.bind_entry())
    silent = p.members()[0].pk       # the faulty member's snapshot is in the freezing quorum
    p.net.down.add(silent)
    p.net.rotate(p.X, [KeyPair.generate() for _ in range(4)])
    p.net.down.clear()


class AStuckCoin(unittest.TestCase):
    def setUp(self):
        self.p = p = Payment(Network(), byzantine={2: NoReceipt, 3: NoReceipt})
        p.expire()
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])      # released on a bare certificate
        replay_after_release(p)

    def spend_elsewhere(self):
        p = self.p
        refs, outs = p.alice.payment_outputs(p.usd, 10, p.bob.address())
        return p.alice.transact(refs, outs)

    def test_it_is_stuck_and_reported(self):
        p = self.p
        for w in p.members():
            self.assertEqual(w.status(p.sigil)["tid"], p.tid)
            with self.assertRaisesRegex(Rejected, "released by a certificate"):
                w.spend(p.req)
        with self.assertRaisesRegex(ValueError, "already bound to another transition"):
            self.spend_elsewhere()
        (entry,) = p.alice.release_report()
        self.assertEqual((entry["state"], entry["tid"], entry["bound"], entry["members"]), ("stuck", p.tid, 4, 4))
        self.assertIn(f"complete-released {p.tid}", entry["remedy"])

    def test_completing_the_payment_recovers_it(self):
        p = self.p
        self.assertEqual(p.alice.complete_released(p.tid), p.tid)
        self.assertEqual(p.alice.balance(p.usd), 90)
        self.assertEqual(p.alice.release_report(), [])
        self.assertIn(p.tid, p.alice.completed)
        self.assertIn(p.tid, p.alice.outgoing_payments)

    def test_it_survives_a_restart(self):
        p = self.p
        with tempfile.TemporaryDirectory() as d:
            wallet_store.save(p.alice, d)
            p.alice = wallet_store.load(d, p.net)
            self.assertEqual(p.alice.release_report()[0]["state"], "stuck")
            p.alice.complete_released(p.tid)
            self.assertEqual(p.alice.balance(p.usd), 90)

    def test_never_a_second_transition_over_a_live_pledge(self):
        p = self.p
        p.alice.pledged[p.sigil] = (0, "ab" * 32, int(p.net.clock()) + 600)
        with self.assertRaisesRegex(ValueError, "refusing to equivocate"):
            p.alice.complete_released(p.tid)
        with self.assertRaisesRegex(ValueError, "no released, unfinished"):
            p.alice.complete_released("cd" * 32)


class AHomeOfOlderDaemonsIsReportedToo(unittest.TestCase):
    def test_a_release_without_a_certificate_can_be_completed(self):
        p = Payment(Network(), byzantine={2: Old, 3: Old})
        p.expire()
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])
        (entry,) = p.alice.release_report()
        self.assertEqual((entry["state"], entry["bound"]), ("released-not-final", 0))
        p.alice.complete_released(p.tid)
        self.assertEqual(p.alice.balance(p.usd), 90)


class AnInterruptedRelease(unittest.TestCase):
    def setUp(self):
        self.p = p = Payment(Network())
        p.expire()
        self.expires = p.req["unlock"]["expires"]
        self.silent = p.members()[3]
        self.asked: list = []
        for w in p.members():
            real = w.unheld
            w.unheld = lambda req, w=w, real=real: self.asked.append(w.pk) or real(req)

    def test_it_resumes_after_a_restart_without_asking_again(self):
        p = self.p
        self.silent.receipt = unreachable
        with tempfile.TemporaryDirectory() as d:
            p.alice.on_pledge = lambda w: wallet_store.save(w, d)
            self.assertFalse(p.alice.unpledge_if_unbound(p.sigil))
            again = wallet_store.load(d, p.net)         # the process died here: only what was saved
        self.assertEqual(again.pledged[p.sigil], (0, p.tid, self.expires))
        prog = again.releasing[p.sigil]
        self.assertEqual((len(prog["cert"]["sigs"]), len(prog["receipts"])), (4, 3))
        (entry,) = again.release_report()
        self.assertEqual((entry["state"], entry["receipts"], entry["needed"]), ("releasing", 3, 4))
        self.assertIn(f"{self.silent.pk[:12]} (silent)", entry["error"])
        del self.silent.receipt
        self.asked.clear()
        for w in p.members()[:3]:
            w.receipt = unreachable                     # their receipts are already in hand
        self.assertTrue(again.unpledge_if_unbound(p.sigil))
        self.assertEqual(self.asked, [])
        self.assertEqual(again.releasing, {})
        self.assertEqual(again.unfinished, {})
        for w in p.members():
            self.assertTrue(any(e.get("stored") is True for e in w.records[p.sigil].log))

    def test_a_silent_member_is_retried_with_backoff_before_the_payment_is_signed_again(self):
        p = self.p
        self.silent.receipt = unreachable
        self.assertEqual(p.alice.release_expired_pledges(), [])
        self.assertEqual(p.alice.pledged[p.sigil], (0, p.tid, self.expires), "signed again at once")
        due = p.alice.releasing[p.sigil]["next_try"]
        p.alice.release_expired_pledges()                 # not due yet: nothing is sent
        self.assertEqual(p.alice.releasing[p.sigil]["attempts"], 1)
        p.net.clock.advance(due - int(p.net.clock()))
        p.alice.release_expired_pledges()
        self.assertEqual(p.alice.releasing[p.sigil]["attempts"], 2)
        self.assertGreater(p.alice.releasing[p.sigil]["next_try"] - due, 5)
        del self.silent.receipt
        p.net.clock.advance(p.alice.releasing[p.sigil]["next_try"] - int(p.net.clock()))
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])

    def test_after_the_window_the_payment_is_completed_as_before(self):
        p = self.p
        self.silent.receipt = unreachable
        p.alice.release_expired_pledges()
        p.net.clock.advance(p.alice.pledge_ttl)
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])
        self.assertEqual(p.alice.balance(p.usd), 90)      # rule 1: the same transaction, signed again
        self.assertEqual(p.alice.releasing, {})

    def test_a_member_that_refuses_does_not_delay_anything(self):
        p = self.p

        def refuse(_sigil, _cert):
            raise Rejected("no")

        self.silent.receipt = refuse
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])
        self.assertEqual(p.alice.balance(p.usd), 90)

    def test_a_rotation_between_the_steps_and_a_replay_are_recovered_from(self):
        """The bare certificate is stored, the final one is not, and the home rotates with the authorisation
        replayed: the pledge is still ours, so the wallet signs the same transaction again (no one else can)."""
        p = self.p

        def store(sigil, cert, real=self.silent.expire):
            if cert.get("stored"):
                raise Unreachable("no answer")
            return real(sigil, cert)

        self.silent.expire = store
        self.assertFalse(p.alice.unpledge_if_unbound(p.sigil))
        p.members()[2].records[p.sigil].log = [e for e in p.members()[2].records[p.sigil].log
                                               if not e.get("stored")] + [p.bind_entry()]
        for w in p.members()[:3]:       # no final certificate survives into the hand-over
            w.records[p.sigil].log = [e for e in w.records[p.sigil].log if not e.get("stored")]
        p.net.down.add(p.members()[3].pk)
        p.net.rotate(p.X, [KeyPair.generate() for _ in range(4)])
        p.net.down.clear()
        self.assertEqual({w.records[p.sigil].tid for w in p.members()}, {p.tid})
        self.assertEqual(p.alice.release_expired_pledges(), [p.sigil])
        self.assertEqual(p.alice.balance(p.usd), 90)


if __name__ == "__main__":
    unittest.main()
