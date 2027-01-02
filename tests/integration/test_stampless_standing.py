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
# more than what is above the reserve of 64, and 8 attempts each, the daemon's per-client burst. All the marking must
# fit in the burst of 256: a client asking an empty budget is not marked (nothing is checked for it).
CLIENTS = 240
ROUNDS = 3
MARKED = 6                  # clients with a refusal, asked one by one until one is refused
REFUSED = (403, "missing or spent stamp")
CHECK_RATE, CHECK_BURST, CHECK_RESERVE = 32, 256, 64    # of the daemons (witness.STAMPLESS_CHECK_*)
# The marked clients are asked once the flood has sent this many more requests than the budget can have refilled
# since it began: what is above the reserve is then gone, however much of the budget the flood found. 3 checked
# requests from each of CLIENTS get there at about 50 requests a second; a machine below that fails the test.
DRAINED = CHECK_BURST - CHECK_RESERVE + 2 * CHECK_RATE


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
                requests = sealed_without_the_last(cluster, cid, ROUNDS + MARKED + 1)
                member = Member(cluster.witnesses[cluster.indices(cid)[-1]]["port"])
                self.addCleanup(member.close)
                forged_from = requests.pop()

                def answer(client: str, request: dict):
                    status, reply = member.spend(client, request)
                    return "vote" if "ok" in reply else (status, reply.get("message"))

                # The clients that will have a refusal to their name, then every flooding client's first.
                marked = [answer(f"198.51.100.{200 + i}", forge(forged_from, 10 ** 6 + i)) for i in range(MARKED)]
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

                    def surplus() -> float:
                        return sent[0] - CHECK_RATE * (time.monotonic() - begun)

                    try:
                        while surplus() < DRAINED and not all(f.done() for f in futures):
                            stop.wait(0.005)
                        drained = surplus()
                        # A marked client is refused while the flood keeps what is above the reserve used up. One
                        # asked in the instant after a check was refilled, before the flood took it, is served:
                        # ask the next. Honest clients, with no refusal, are served from the reserve.
                        for i in range(MARKED):
                            refused.append(answer(f"198.51.100.{200 + i}", requests[i]))
                            if i < ROUNDS:
                                honest.append(answer(f"198.51.100.{i + 1}", requests[MARKED + i]))
                            if refused[-1] != "vote" and i >= ROUNDS - 1:
                                break
                        still = not all(f.done() for f in futures)
                    finally:
                        stop.set()
                    for f in futures:
                        f.result()
                return marked, refused, honest, drained, still
            finally:
                cluster.stop_all()

    def test_both_daemons_keep_the_reserve_for_clients_without_a_refusal(self):
        require_rust()
        for last in ("python", "rust"):
            with self.subTest(last=last):
                marked, refused, honest, drained, still = self.outcome(last)
                self.assertEqual(marked, [REFUSED] * MARKED)
                self.assertGreaterEqual(drained, DRAINED, "this machine sends too slowly to use the budget up")
                self.assertTrue(still, "the flood ended before the marked clients were asked")
                self.assertEqual(honest, ["vote"] * ROUNDS)
                self.assertIn(REFUSED, refused)


if __name__ == "__main__":
    unittest.main()
