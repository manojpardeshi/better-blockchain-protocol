"""The chaos observer must distinguish a released pledge from a later same-tid pledge."""

import json
import threading
import unittest
from collections import Counter
from types import SimpleNamespace
from unittest.mock import Mock, mock_open, patch

from sigil import model
from sigil.charter import Registry, charter_hash
from sigil.witness import Rejected
from tests.integration.chaos.invariants import Observer, ReleasedPledge, check
from tests.integration.chaos.run import ChaosRun
from tests.integration.chaos.status_trace import ReleaseTraceNetwork


class PledgeEpochChecks(unittest.TestCase):
    def setUp(self):
        self.obs = Observer()
        self.vote = {"constellation": "home", "version": 1, "witness": "honest",
                     "sigil": "coin", "gen": 0, "tid": "payment", "time": 100,
                     "sig": "verified-in-this-unit-test"}

    def check_s6(self, released):
        uncertain = []
        violations = check(self.obs, Registry(), honest={"honest"}, clocked={"honest"},
                           released=released, final_status={}, uncertain=uncertain)
        return violations, uncertain

    def add_vote(self, time=100, version=1):
        with patch("tests.integration.chaos.invariants.verify_vote", return_value=True):
            self.obs.add_vote({**self.vote, "time": time, "version": version})

    def release(self, order, reauthorised=None, start_clock=100, end_clock=100,
                reauthorise_clock=None):
        return [ReleasedPledge("coin", 0, "payment", 1, order, order + 1,
                               start_clock, end_clock, 3, reauthorised, reauthorise_clock)]

    def test_vote_observed_before_release_is_not_post_release(self):
        self.add_vote()
        release = self.obs.mark()
        violations, uncertain = self.check_s6(self.release(release, start_clock=110, end_clock=110))
        self.assertNotIn("S6-vote-after-pledge-release", {v["kind"] for v in violations})
        self.assertIn("S6-release-despite-prior-vote", {v["kind"] for v in violations})
        self.assertEqual(uncertain, [])

    def test_later_version_vote_before_sweep_proves_stale_release(self):
        self.add_vote(version=2)
        release = self.obs.mark()
        violations, uncertain = self.check_s6(self.release(release, start_clock=110, end_clock=110))
        self.assertEqual([v["kind"] for v in violations], ["S6-release-despite-prior-vote"])
        alert, = violations
        self.assertEqual((alert["version"], alert["release_version"]), (2, 1))
        self.assertEqual((alert["vote_seen_order"], alert["sweep_started_order"],
                          alert["released_order"]), (1, release, release + 1))
        self.assertEqual((alert["time"], alert["sweep_started_clock"], alert["released_clock"],
                          alert["max_skew"]), (100, 110, 110, 3))
        self.assertIsNone(alert["reauthorised_order"])
        self.assertIsNone(alert["reauthorised_clock"])
        self.assertEqual(uncertain, [])

    def test_sweep_evidence_uses_only_consumed_status_replies(self):
        net = ReleaseTraceNetwork({})
        reply = {"gen": 0, "votes": [], "version": 1, "frozen": True, "other": "unrecorded"}
        member = SimpleNamespace(pk="alice", version=1, status=Mock(return_value=reply))
        standby_reply = {"bindings": [[0, "other-transaction"]]}
        standby = SimpleNamespace(pk="bob", version=1, status=Mock(return_value=standby_reply))
        original = member.status
        with patch("sigil.server.RemoteWitness", return_value=member), \
             patch("sigil.server.RemoteStandby", return_value=standby):
            self.assertIs(net._client("a"), member)
            self.assertIs(net._client("a"), member)  # reuse cannot duplicate tracing
            self.assertIs(net._standby_client("b"), standby)
            with net.capture_status("coin", (0, "payment", 100)) as sweep:
                self.assertIs(member.status("other-coin"), reply)
                self.assertIs(member.status("coin"), reply)
                self.assertIs(standby.status("coin"), standby_reply)
                error = Rejected("private diagnostic")
                original.side_effect = error
                with self.assertRaises(Rejected) as raised:
                    member.status("coin")
                self.assertIs(raised.exception, error)
            original.side_effect = None
            self.assertIs(member.status("coin"), reply)
        self.assertEqual(original.call_count, 4)
        self.assertEqual(sweep, {"omitted": 0, "replies": [
            {"role": "member", "client_pk": "alice", "client_version": 1, "reply_version": 1,
             "handed_over": True, "record_gen": 0, "has_binding": False, "matching_binding": False, "vote_count": 0, "matching_vote": False},
            {"role": "standby", "client_pk": "bob", "client_version": 1, "reply_version": None,
             "handed_over": None, "binding_count": 1,
             "matching_binding": False},
            {"role": "member", "client_pk": "alice", "client_version": 1, "error": "Rejected"},
        ]})
        self.add_vote()
        releases = self.release(self.obs.mark())
        releases[0].status_sweep = sweep
        violations, _ = self.check_s6(releases)
        self.assertEqual(violations[0]["wallet_status_sweep"], sweep)

    def test_older_version_vote_before_sweep_is_excluded(self):
        self.add_vote(version=0)
        release = self.obs.mark()
        self.assertEqual(self.check_s6(self.release(release, start_clock=110, end_clock=110)), ([], []))

    def test_vote_during_unpledged_interval_is_reported(self):
        release = self.obs.mark()
        self.add_vote(time=110)
        reauthorised = self.obs.mark()
        violations, _ = self.check_s6(self.release(release, reauthorised,
                                                    reauthorise_clock=120))
        self.assertIn("S6-vote-after-pledge-release", {v["kind"] for v in violations})

    def test_later_same_tid_authorisation_permits_later_vote(self):
        release = self.obs.mark()
        reauthorised = self.obs.mark()
        self.add_vote(time=120)
        self.assertEqual(self.check_s6(self.release(release, reauthorised,
                                                    reauthorise_clock=110)), ([], []))

    def test_late_observation_of_old_vote_is_not_post_release(self):
        release = self.obs.mark()
        self.add_vote(time=90)
        violations, uncertain = self.check_s6(self.release(release, start_clock=110, end_clock=110))
        self.assertEqual(violations, [])
        self.assertEqual([x["kind"] for x in uncertain], ["S6-prior-vote-observed-outside-sweep"])

    def test_late_observation_of_gap_vote_still_reports(self):
        release = self.obs.mark()
        reauthorised = self.obs.mark()
        self.add_vote(time=110)
        violations, _ = self.check_s6(self.release(release, reauthorised,
                                                    reauthorise_clock=120))
        self.assertIn("S6-vote-after-pledge-release", {v["kind"] for v in violations})

    def test_ambiguous_delayed_vote_is_diagnostic_not_post_release(self):
        release = self.obs.mark()
        self.add_vote(time=102)  # can have been signed before a release at clock 102
        violations, uncertain = self.check_s6(self.release(release, start_clock=100, end_clock=102))
        self.assertEqual(violations, [])
        self.assertEqual([x["kind"] for x in uncertain], ["S6-vote-order-uncertain"])
        self.assertIsNone(uncertain[0]["operator_registry_broadcast"])

    def test_post_install_registry_broadcast_is_ordered_against_the_release_sweep(self):
        run = object.__new__(ChaosRun)
        run.obs = self.obs
        run.c = Mock(registry="registry.json", witnesses=["member"], retired=set())
        run.dir_lock = threading.Lock()
        run.directory, run.committees, run.wallets = {}, {}, {}
        run.wallet_locks = {"mallory": threading.Lock()}
        run.mallory = SimpleNamespace(network=ReleaseTraceNetwork({}))
        tip = {"version": 1}
        chains = {"home": [{"body": tip}], "other": [{"body": {"version": 2}}]}
        release = self.release(self.obs.mark())
        self.assertEqual(self.obs.mark(), release[0].released_order)
        broadcasts_at_send = []

        def observe_send(_payload):
            broadcasts_at_send.append(dict(self.obs.registry_broadcasts))

        with patch("builtins.open", mock_open(read_data=json.dumps(chains))), \
             patch("tests.integration.chaos.run.RemoteWitness") as member:
            member.return_value.gossip.side_effect = observe_send
            run._gossip_registry()  # ordinary end-of-run gossip also reads this file
            run._publish("home", [], [])
            run._publish("home", [], [])
        marker = {"gossip_started_order": release[0].released_order + 1, "charter_hash": charter_hash(tip)}
        expected = {("home", 1): marker}
        self.assertEqual(broadcasts_at_send, [{}, expected, expected])
        self.add_vote(time=100)
        violations, uncertain = self.check_s6(release)
        self.assertEqual(violations, [])
        event, = uncertain
        self.assertEqual(event["vote_constellation"], "home")
        self.assertEqual(event["operator_registry_broadcast"], marker)
        self.assertGreater(event["vote_seen_order"], marker["gossip_started_order"])

    def test_reauthorised_binding_is_not_called_resurrection(self):
        run = object.__new__(ChaosRun)
        run.released = self.release(1, reauthorised=2, reauthorise_clock=110)
        witness = SimpleNamespace(status=lambda _sigil: {"tid": "payment"})
        wallet = SimpleNamespace(holdings={"coin": {"sigil": "coin", "gen": 0,
                                                     "parcel": {"home": "home"}}},
                                 pledged={"coin": (0, "payment", 200)},
                                 network=SimpleNamespace(all_witnesses=lambda _home: [witness]))
        self.assertEqual(run._resurrected(wallet), [])
        run.released = self.release(1)
        wallet.pledged.clear()
        self.assertEqual(run._resurrected(wallet), ["coin"])

    def test_wallet_release_then_same_tid_authorise_closes_episode(self):
        run = object.__new__(ChaosRun)
        run.cfg = SimpleNamespace(client_timeout=0.01, pledge_ttl=4,
                                  max_skew=3, deep_threshold=200)
        run.directory = {}
        run.committees = {}
        run.wallet_locks = {}
        run.released = []
        run.obs = Observer()
        run.faults = Counter()

        def release_pledge(wallet, sigil):
            return wallet.pledged.pop(sigil, None) is not None

        with patch("tests.integration.chaos.run.Wallet.unpledge_if_unbound", release_pledge):
            wallet = run._wallet("alice", "home")
        addr = wallet.address()
        parcel = model.parcel("home", "asset", 1, addr["lock"], addr["salt"])
        sigil = model.sigil_of(parcel)
        ref = model.ref("source", 0)
        wallet.holdings[model.parcel_id(ref)] = {
            "ref": ref, "parcel": parcel, "sigil": sigil, "gen": 0}
        body = model.body([ref], [])
        header = model.header([[sigil, 0]], body)
        tid = model.transition_id(header)

        wallet.authorise(header, body)
        self.assertTrue(wallet.unpledge_if_unbound(sigil))
        self.assertEqual(len(run.released), 1)
        episode = run.released[0]
        self.assertEqual(episode.status_sweep["wallet"], "alice")
        self.assertEqual(episode.status_sweep["replies"], [])
        self.assertIsNone(episode.reauthorised_order)
        wallet.authorise(header, body)
        self.assertEqual(wallet.pledged[sigil][:2], (0, tid))
        self.assertIsNotNone(episode.reauthorised_order)
        self.assertIsNotNone(episode.reauthorised_clock)
        self.assertGreater(episode.reauthorised_order, episode.released_order)


class ClusterPid(unittest.TestCase):
    def test_pid_of_a_process_that_is_gone(self):
        """A seeded chaos run (seed 8) logged a disk-full episode after the process had gone:
        ``c.procs[i].pid`` raised KeyError in the fault loop. The pid lookup tolerates it."""
        from tests.integration.chaos.cluster import ChaosCluster
        c = SimpleNamespace(procs={1: SimpleNamespace(pid=42)})
        self.assertEqual(ChaosCluster.pid(c, 1), 42)
        self.assertEqual(ChaosCluster.pid(c, 2), "?")


if __name__ == "__main__":
    unittest.main()

