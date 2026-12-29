"""A wallet's stamp pacing and stamp-saving repair against real daemons and real desks (PAID_STAMPS 16, 17).

S is a mixed Rust and Python stamp-requiring home, each member with its own desk; the stamps are bought through
them by the CLI. The wallet is then driven in this process (``RemoteNetwork``), so its pool can be read around
every step, while members of S are killed, stopped and brought back:

* a stamp whose request met a refused connection comes back, one whose request may have arrived does not;
* re-sealing pending payments while members are down costs no stamp on them, and none for a vote that exists;
* once they are back each pays exactly one stamp per payment it had not voted for;
* a payee with no stamps at all repairs a short seal (SPEC §5.1 step 4b), at a Rust and at a Python member.
"""

import signal
import time
import unittest

from sigil import SealFailed, model
from sigil.proofs import verify_seal
from sigil.server import RemoteWitness, Unreachable
from sigil.witness import Rejected
from sigil.witnessd import load_key
from tests.integration.desk_harness import DeskCase
from tests.integration.harness import wait_until

RUST, PYTHON = 0, 1          # indices into S's members (MIXED = rust, python, rust, python)


class StampCase(DeskCase):
    def pool(self, w) -> list:
        return [len(w.stamps.get(self.c.expected_pk(i), ())) for i in self.sidx]

    def spent(self, before: list, w) -> list:
        return [b - a for b, a in zip(before, self.pool(w))]

    def funded(self, who: str, coins: int, stamps: int = 12, name: str = "bob"):
        """``who`` holds ``coins`` separate parcels at S and ``stamps`` stamps per member; ``name`` lives at S."""
        self.cli(name, "init", "--home", self.S, "--name", name)
        out = self.cli(who, "buy-stamps", self.S, str(stamps))
        self.assertEqual(out["errors"], [], out)
        for _ in range(coins):
            self.move_to_stamped(who, 100)


class StampPacingTests(StampCase):
    def test_pool_accounting_across_members_going_down_and_coming_back(self):
        self.build()
        self.funded("alice", 3)
        alice, bob = self.load_wallet("alice"), self.load_wallet("bob")
        alice.pledge_ttl, alice.max_skew = 2, 0
        net = alice.network
        members = net.witnesses(self.S)
        self.assertEqual([m.pk for m in members], [self.c.expected_pk(i) for i in self.sidx])

        def pay():      # spend one of the parcels at S (the rest of alice's money lives at H)
            coin = next(h for h in alice.holdings.values()
                        if h["parcel"]["home"] == self.S and h["sigil"] not in alice.pledged)
            return alice.payment_outputs_many(self.usd, [(bob.address(), 10)], refs=[coin["ref"]])

        # One member stopped: it takes the connection and never answers, so its stamp may have arrived.
        stopped = self.sidx[RUST]
        for m in members:
            m.timeout = 1.0
        self.c.procs[stopped].send_signal(signal.SIGSTOP)
        try:
            before = self.pool(alice)
            # Start just after a second begins. Expiry is in whole seconds, so these 2 s of authorisation last
            # until 3 s after the start of the current second, and 2 s of that go on waiting out the stopped
            # member (STATUS while authorising, then SPEND) before any other member is asked to vote. Started
            # late in a second, the authorisation was already expired by then: 0 votes.
            wait_until(int(time.time()) + 1, "a fresh second")
            alice.transact(*pay())
            self.assertEqual(self.spent(before, alice), [1, 1, 1, 1])
        finally:
            self.c.procs[stopped].send_signal(signal.SIGCONT)
        # Let that authorisation end: while it is live the next payment first tops up the short seal, and whether
        # the resumed member has answered the request it was stopped on by then (else a second stamp goes to it)
        # is a race. The wallet fixes the expiry after STATUS, so it is still live just after the waits above.
        wait_until(int(time.time()) + alice.pledge_ttl + 1, "the first authorisation to expire")

        # One member killed: the connection is refused, nothing left this machine, the stamp comes back.
        self.c.kill(self.sidx[PYTHON], signal.SIGKILL)
        before = self.pool(alice)
        alice.transact(*pay())
        self.assertEqual(self.spent(before, alice), [1, 0, 1, 1])

        # Two killed: the payment stays pending. The live ones voted and were paid.
        self.c.kill(self.sidx[RUST], signal.SIGKILL)
        before = self.pool(alice)
        with self.assertRaises(SealFailed):
            alice.transact(*pay())
        self.assertEqual(self.spent(before, alice), [0, 0, 1, 1])
        (tid,) = alice.pending

        # Recovery passes while they stay down cost nothing: the live members' votes are read with STATUS,
        # and a member that does not answer STATUS is sent no stamp.
        wait_until(alice.pledged[next(s for s, p in alice.pledged.items() if p[1] == tid)][2] + 1,
                   "the authorisation to expire")
        before = self.pool(alice)
        for _ in range(3):
            alice.release_expired_pledges()
        self.assertEqual(self.spent(before, alice), [0, 0, 0, 0])
        self.assertIn(tid, alice.pending)

        # Back up: the next pass completes the payment for one stamp at each member that had not voted.
        for i in (RUST, PYTHON):
            self.c.start(self.sidx[i])
            self.c.wait_ready(self.sidx[i])
        wait_until(max(p[2] for p in alice.pledged.values()) + 1, "the pledge to expire")
        before = self.pool(alice)
        alice.release_expired_pledges()
        self.assertNotIn(tid, alice.pending)
        self.assertEqual(self.spent(before, alice), [1, 1, 0, 0])
        before = self.pool(alice)
        alice.top_up_seals()                            # every member voted: nothing left to ask for
        self.assertEqual(self.spent(before, alice), [0, 0, 0, 0])


class StamplessRepairTests(StampCase):
    def run_case(self, away: int, convict: int):
        self.build()
        for i in self.sidx:     # the per-client limits are on only with a rate limit (off by default on loopback)
            self.c.witnesses[i]["args"] += ["--rate-limit", "1000", "--rate-burst", "1000"]
            self.c.restart(i)
        self.funded("alice", 1)
        alice, bob = self.load_wallet("alice"), self.load_wallet("bob")
        self.assertEqual(sum(self.pool(bob)), 0)
        coin = next(h for h in alice.holdings.values() if h["parcel"]["home"] == self.S)
        self.c.kill(self.sidx[away], signal.SIGKILL)
        refs, outs = alice.payment_outputs_many(self.usd, [(bob.address(), 10)], refs=[coin["ref"]])
        header, body, tid = alice.prepare(refs, outs)
        unlocks = alice.authorise(header, body)
        (seal,) = alice.seal(header, body, unlocks)
        alice.finalise(header, body, unlocks)
        self.assertEqual(len(seal["votes"]), 3)
        self.c.start(self.sidx[away])
        self.c.wait_ready(self.sidx[away])
        sigil = coin["sigil"]
        member = RemoteWitness(self.c.url(self.sidx[away]))
        parcel = alice.dossier.output(body["inputs"][0])
        req = {"sigil": sigil, "header": header, "home": self.S, "lock": parcel["lock"], "salt": parcel["salt"],
               "unlock": unlocks[sigil]}

        # The door takes nothing else: no seal, a short one, a forged one.
        forged = dict(seal, votes=[dict(v, sig="00" * 64) for v in seal["votes"]])
        for bad in (req, dict(req, seal=dict(seal, votes=seal["votes"][:2])), dict(req, seal=forged)):
            with self.assertRaisesRegex(Rejected, "missing or spent stamp"):
                member.spend(bad)
        self.assertIsNone(member.status(sigil)["tid"])

        voter = self.c.expected_pk(self.sidx[convict])
        mine = next(v for v in model.votes_of_seal(seal) if v["witness"] == voter)
        kp = load_key(self.c.witnesses[self.sidx[convict]]["key"])
        other = {k: mine[k] for k in ("constellation", "version", "witness", "sigil", "gen", "time")}
        other["tid"] = "cd" * 32
        other["sig"] = kp.sign("vote", model.vote_payload(other))
        self.assertTrue(bob.add_proof({"a": mine, "b": other}))

        bob.receive(alice.dossier.ancestry([tid]), [model.ref(tid, 0)])
        self.assertEqual(bob.balance(self.usd), 10)
        self.assertTrue(verify_seal(bob.dossier.seals[model.seal_key(sigil, tid)], bob.network.registry,
                                    bob.policy.convicted))
        self.assertEqual(member.status(sigil)["tid"], tid)

        # A client that keeps asking the door is throttled, per client, before any seal is checked.
        messages = []
        for _ in range(12):
            try:
                member.spend(dict(req, seal=forged))
            except Unreachable:
                raise
            except Rejected as e:
                messages.append(str(e))
        self.assertIn("rate limited", messages)
        self.assertEqual(set(messages), {"rate limited", "missing or spent stamp"})

    def test_at_a_rust_member(self):
        self.run_case(away=2, convict=0)

    def test_at_a_python_member(self):
        self.run_case(away=3, convict=1)


if __name__ == "__main__":
    unittest.main()
