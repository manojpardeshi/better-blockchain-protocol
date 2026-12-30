"""A member that does not answer must not use up an authorisation's lifetime (SPEC §4 rule 6).

The expiry is in whole seconds on the holder's clock and is signed; it used to be fixed before the members
were asked STATUS, and members were asked to vote one after the other, so each silent one ate into it. Both
tests wait on a simulated clock (``SimClock``): no test here depends on when in a second it starts.
"""

import threading
import unittest

from sigil import Network, Wallet
from sigil.server import RemoteWitness, Unreachable

TTL = 4
TIMEOUT = 5     # what waiting out a silent member costs: longer than the authorisation lives


class Member:
    """An in-process member (witness or standby member) as a wallet sees one over the network."""

    def __init__(self, inner):
        self.inner = inner

    def __getattr__(self, name):
        return getattr(self.inner, name)


class Silent(Member):
    """Answers neither STATUS nor SPEND: each call waits out the client's timeout."""

    def __init__(self, inner, clock):
        super().__init__(inner)
        self.clock = clock

    def _wait(self):
        self.clock.advance(TIMEOUT)
        raise Unreachable("timed out")

    def status(self, sigil, gen=None):
        self._wait()

    def spend(self, req):
        self._wait()


def paying(net, X):
    alice, bob = Wallet("alice", net, X, pledge_ttl=TTL), Wallet("bob", net, X)
    usd = alice.issue("USD", 100)
    return alice, bob, usd


class ASilentMember(unittest.TestCase):
    def test_waiting_for_its_status_costs_no_part_of_the_lifetime(self):
        net = Network()
        X = net.create_constellation("x", 4)
        alice, bob, usd = paying(net, X)
        ws = net.members[X]
        net.members[X] = [*ws[:3], Silent(ws[3], net.clock)]     # asked last: only the STATUS wait precedes the votes
        start = int(net.clock())
        tid = alice.pay(bob, usd, 10)
        self.assertEqual(bob.balance(usd), 10)
        self.assertGreaterEqual(alice.clock() - start, TIMEOUT)
        self.assertEqual(sum(1 for w in ws if any(r.tid == tid for r in w.records.values())), 3)


class MembersReachedOverTheNetworkAreAskedAtOnce(unittest.TestCase):
    """A member that answers STATUS and then stalls on its vote, listed first. The others are asked while it
    stalls: it gives up (moving the clock past the expiry) only once their votes are cast. Asked one after the
    other, they would be asked only after that, and find the authorisation expired."""

    def test_the_vote_of_a_stalled_member_is_not_waited_for_first(self):
        net = Network()
        X = net.create_constellation("x", 4)
        alice, bob, usd = paying(net, X)
        voted = threading.Semaphore(0)

        class Stalled(Member):
            concurrent = True

            def spend(self, req):
                all(voted.acquire(timeout=3) for _ in range(3))
                net.clock.advance(TIMEOUT)
                raise Unreachable("timed out")

        class Prompt(Member):
            concurrent = True

            def spend(self, req):
                try:
                    return self.inner.spend(req)
                finally:
                    voted.release()

        ws = net.members[X]
        net.members[X] = [Stalled(ws[0]), *map(Prompt, ws[1:])]
        alice.pay(bob, usd, 10)
        self.assertEqual(bob.balance(usd), 10)

    def test_neither_is_a_stalled_standby_members_mirror_ack(self):
        net = Network()
        X = net.create_constellation("x", 4, successor={"n": 4, "dead_man": 1000})
        alice, bob, usd = paying(net, X)
        acked = threading.Semaphore(0)
        meanwhile = []      # did the others' acks arrive while the stalled one was still waiting?

        class Stalled(Member):
            concurrent = True

            def mirror_bind(self, req):
                meanwhile.append(all(acked.acquire(timeout=3) for _ in range(3)))
                raise Unreachable("timed out")

        class Prompt(Member):
            concurrent = True

            def mirror_bind(self, req):
                try:
                    return self.inner.mirror_bind(req)
                finally:
                    acked.release()

        ms = net.committees[X]
        net.committees[X] = [Stalled(ms[0]), *map(Prompt, ms[1:])]
        alice.pay(bob, usd, 10)
        self.assertEqual(bob.balance(usd), 10)
        self.assertEqual(meanwhile, [True])

    def test_a_remote_witness_is_one_of_them(self):
        self.assertIs(RemoteWitness.concurrent, True)


if __name__ == "__main__":
    unittest.main()
