"""Unstamped repairs under a flood of forged seals, the same on both daemons (SPEC §5.1 step 4b, PAID_STAMPS 17).

A client that has had a request refused is served only while more than ``STAMPLESS_CHECK_RESERVE`` checks are left, so
a flood from addresses that keep sending leaves the reserve to a client with no refusal to its name. Both daemons are the
last member of a mixed constellation in turn, behind ``--trusted-proxy`` so that the test can name the clients.
"""

import os
import sys
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor

from tests.integration.harness import ROOT, common, require_rust

sys.path.insert(0, os.path.join(ROOT, "bench"))
from stampless_delay import TOKEN, Member, address, forge, sealed_without_the_last  # noqa: E402

# Each marked by one refusal (that many checks of the 256), then sending more: 3 checked requests each, which is far
# more than what is above the reserve of 64, and 8 attempts each, the daemon's per-client burst.
CLIENTS = 200
ROUNDS = 3
REFUSED = (403, "missing or spent stamp")
# Checked requests a second the flood must have reached for the marked client's refusal to be asked: the budget
# refills 32 a second, so a flood slowed below that by a loaded machine leaves checks above the reserve.
FAST_ENOUGH = 100


class Standing(unittest.TestCase):
    def outcome(self, last: str) -> tuple:
        other = "rust" if last == "python" else "python"
        with tempfile.TemporaryDirectory() as d:
            token = os.path.join(d, "token")
            with open(token, "w") as f:
                f.write(TOKEN + "\n")
            os.chmod(token, 0o600)
            args = ["--stamps", "--admin-token", token, "--trusted-proxy", "127.0.0.1/32", "--rate-limit", "1000",
                    "--rate-burst", "5000"]
            cluster = common.Cluster(os.path.join(d, "c"))
            cid = cluster.create("x", [other, last, other, last], extra_args={"rust": args, "python": args})
            self.addCleanup(cluster.stop_all)
            try:
                cluster.start_all()
                requests = sealed_without_the_last(cluster, cid, 2 * ROUNDS + 1)
                member = Member(cluster.witnesses[cluster.indices(cid)[-1]]["port"])
                self.addCleanup(member.close)
                forged_from = requests.pop()

                def answer(client: str, request: dict):
                    status, reply = member.spend(client, request)
                    return "vote" if "ok" in reply else (status, reply.get("message"))

                # The client that will have a refusal to its name, then every flooding client's first.
                marked = answer("198.51.100.200", forge(forged_from, 1))
                for n in range(CLIENTS):
                    answer(address(n), forge(forged_from, 2 + n))
                stop, sent = threading.Event(), [0]

                def flood(start: int) -> None:
                    for n in range(start, 7 * CLIENTS, 4):     # within every client's attempt burst
                        if stop.is_set():
                            return
                        sent[0] += 1
                        answer(address(n % CLIENTS), forge(forged_from, 1000 + n))

                refused, honest = [], []
                with ThreadPoolExecutor(4) as pool:
                    begun = time.monotonic()
                    futures = [pool.submit(flood, i) for i in range(4)]
                    try:
                        # Until the checks above the reserve are used up, with much of the flood still to come.
                        while sent[0] < 120 and not any(f.done() for f in futures):
                            stop.wait(0.01)
                        for i in range(ROUNDS):
                            refused.append(answer("198.51.100.200", requests[2 * i]))
                            honest.append(answer(f"198.51.100.{i + 1}", requests[2 * i + 1]))
                        rate = sent[0] / (time.monotonic() - begun)
                    finally:
                        stop.set()
                    for f in futures:
                        f.result()
                return marked, refused, honest, rate
            finally:
                cluster.stop_all()

    def test_both_daemons_keep_the_reserve_for_clients_without_a_refusal(self):
        require_rust()
        for last in ("python", "rust"):
            with self.subTest(last=last):
                marked, refused, honest, rate = self.outcome(last)
                self.assertEqual(marked, REFUSED)
                self.assertEqual(honest, ["vote"] * ROUNDS)
                if rate < FAST_ENOUGH:
                    print(f"\n{last}: the flood reached {rate:.0f}/s only; the marked client's refusal is not asked",
                          file=sys.stderr)
                    continue
                self.assertIn(REFUSED, refused, rate)


if __name__ == "__main__":
    unittest.main()
