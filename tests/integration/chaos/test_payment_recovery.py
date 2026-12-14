import unittest
from types import SimpleNamespace
from unittest.mock import Mock

from sigil import model
from sigil.wallet import SealFailed
from .payment_recovery import RecoverySealTrace


class RecoverySealTraceTests(unittest.TestCase):
    def test_records_real_call_outcomes_without_changing_them(self):
        trace = RecoverySealTrace()
        header = {"inputs": [["coin", 1], ["other", 2]], "body": "body"}
        tid = model.transition_id(header)
        seals = object()
        failed = SealFailed("other", [], [object()])
        refused = ValueError("details")
        unexpected = RuntimeError("details")
        seal = Mock(side_effect=[seals, failed, refused, unexpected])
        wallet = SimpleNamespace(name="alice", seal=seal)
        body, unlocks = object(), object()
        wallet.release_expired_pledges = release = Mock(side_effect=lambda: wallet.seal(header, body, unlocks))
        with trace.observe_wallet(wallet, {tid}):
            self.assertIs(wallet.release_expired_pledges(), seals)
            for error in (failed, refused, unexpected):
                with self.assertRaises(type(error)) as caught:
                    wallet.release_expired_pledges()
                self.assertIs(caught.exception, error)
        self.assertIs(wallet.seal, seal)
        self.assertIs(wallet.release_expired_pledges, release)
        self.assertEqual(release.call_count, 4)
        self.assertEqual(seal.call_count, 4)
        self.assertTrue(all(call.args == (header, body, unlocks) for call in seal.call_args_list))
        attempts = trace.report("alice", tid)["attempts"]
        self.assertEqual([a["wallet_recovery_pass"] for a in attempts], [1, 2, 3, 4])
        self.assertEqual([a["outcome"] for a in attempts], ["returned", "seal-failed", "value-error", "unexpected-error"])
        self.assertEqual(attempts[1], {"wallet": "alice", "tid": tid, "wallet_recovery_pass": 2,
                                      "outcome": "seal-failed", "failed_sigil": "other",
                                      "verified_votes": 0, "reported_conflict_votes": 1})
        self.assertEqual(trace.report("bob", tid)["attempts"], [])

    def test_retention_across_wallets_and_payments(self):
        trace = RecoverySealTrace()
        header = {"body": "nonpayment"}
        wallet = SimpleNamespace(name="alice", seal=Mock())
        wallet.release_expired_pledges = lambda: wallet.seal(header, {}, {})
        payments = set()
        with trace.observe_wallet(wallet, payments):
            wallet.release_expired_pledges()
            self.assertEqual(trace.total, 0)
            for i in range(65):
                wallet.name = "alice" if i == 0 else "bob"
                header["body"] = str(i)
                tid = model.transition_id(header)
                if i == 0:
                    first = tid
                payments.add(tid)
                wallet.release_expired_pledges()
        self.assertEqual(trace.report("alice", first),
                         {"attempts": [], "older_payment_attempts_omitted_across_wallets": 1})
        self.assertEqual(trace.report("bob", tid)["attempts"], [
            {"wallet": "bob", "tid": tid, "wallet_recovery_pass": 66, "outcome": "returned"}])
