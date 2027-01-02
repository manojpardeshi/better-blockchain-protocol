"""The cost suite (bench/costs.py, bench/bench_costs.py, bench/economics_report.py).

Nothing here asserts a timing: it checks that the suite runs, that its JSON has the shape the documents
cite, and that the helpers it is built from are right.
"""

import argparse
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

from bench import bench_costs, economics_report, run_all
from bench.common import ROOT
from sigil.stamps import full_domain_hash
from tests.integration.compat_harness import requires_rust


def _can_pin() -> bool:
    return (shutil.which("taskset") is not None and hasattr(os, "sched_getaffinity")
            and {0, 1, 2, 3} <= os.sched_getaffinity(0)
            and os.path.isfile(run_all.BENCH_BIN))


def finite_numbers(x):
    """Every number anywhere in ``x`` is finite and not negative."""
    if isinstance(x, dict):
        for v in x.values():
            yield from finite_numbers(v)
    elif isinstance(x, list):
        for v in x:
            yield from finite_numbers(v)
    elif isinstance(x, (int, float)) and not isinstance(x, bool):
        yield x



def _load(path):
    with open(path) as f:
        return json.load(f)


def _lines(path):
    with open(path) as f:
        return f.read().splitlines()


class HelperTests(unittest.TestCase):
    def test_stats_reports_the_spread_and_keeps_the_samples(self):
        s = bench_costs.stats([5.0, 1.0, 4.0, 2.0, 3.0])
        self.assertEqual((s["n"], s["median"], s["min"], s["max"]), (5, 3.0, 1.0, 5.0))
        self.assertEqual(sorted(s["samples"]), [1.0, 2.0, 3.0, 4.0, 5.0])
        big = bench_costs.stats([float(i) for i in range(1000)])
        self.assertEqual(len(big["samples"]), bench_costs.SAMPLE_CAP)
        self.assertEqual(bench_costs.stats([]), {"n": 0})

    def test_crt_signing_equals_the_plain_private_exponent(self):
        nums = bench_costs._rsa_with_crt(1024)
        n, d = nums.public_numbers.n, nums.d
        sign = bench_costs._crt_signer(nums)
        for m in (2, 12345678901234567890, n - 2):
            self.assertEqual(sign(m), pow(m, d, n))

    def test_stamp_corpus_has_each_class_and_valid_stamps(self):
        with tempfile.TemporaryDirectory() as d:
            out = bench_costs.cmd_stampkey(argparse.Namespace(out=d, pool_size=8, bits=1024))
            self.assertEqual(out["pool"], 8)
            side = _load(os.path.join(d, "stamps.json"))
            n, e = int(side["n"], 16), int(side["e"], 16)
            pool = _load(os.path.join(d, "pool.json"))
            for stamp in pool:
                self.assertEqual(pow(int(stamp["sig"], 16), e, n), full_domain_hash(n, stamp["serial"]))
            self.assertEqual(oct(os.stat(os.path.join(d, "stamps.json")).st_mode & 0o777), "0o600")
            bench_costs.cmd_corpus(argparse.Namespace(dir=d, cid="c" * 64, n=4, pool=os.path.join(d, "pool.json")))
            for cls in ("ok_stamped", "no_stamp", "bad_stamp", "burn", "garbage"):
                lines = _lines(os.path.join(d, cls + ".jsonl"))
                self.assertEqual(len(lines), 4, cls)
            ok = [json.loads(line)["request"] for line in _lines(os.path.join(d, "ok_stamped.jsonl"))]
            burn = [json.loads(line)["request"] for line in _lines(os.path.join(d, "burn.jsonl"))]
            self.assertTrue(all("stamp" in r for r in ok + burn))
            self.assertTrue(all(r["home"] == "c" * 64 for r in ok))
            self.assertTrue(all(r["home"] != "c" * 64 for r in burn))
            # accepted and burned requests never share a stamp
            self.assertFalse({r["stamp"]["serial"] for r in ok} & {r["stamp"]["serial"] for r in burn})
            with self.assertRaises(SystemExit):  # a pool too small for the request counts is refused
                bench_costs.cmd_corpus(argparse.Namespace(dir=d, cid="c" * 64, n=5, pool=os.path.join(d, "pool.json")))

    def test_proc_cpu_reads_this_process(self):
        from bench import costs
        self.assertGreaterEqual(costs.proc_cpu_seconds(os.getpid()), 0.0)
        self.assertGreater(costs.proc_rss_kib(os.getpid()), 0)


class EconomicsReportTests(unittest.TestCase):
    @staticmethod
    def fake():
        def runs(**kw):
            return {"runs": [dict({"requests_per_s": 1000.0, "witness_cpu_us_per_request": 100.0, "bytes_out_per_request": 1000.0,
                                   "bytes_in_per_request": 500.0, "statuses": {"403": 10}}, **kw)]}
        rej = {}
        for kind in ("rust", "python"):
            for tls in ("http", "tls"):
                for cls in ("ok_stamped", "replay", "no_stamp", "bad_stamp", "burn", "garbage", "rate_limited", "no_stamp_newconn"):
                    rej[f"{kind}_{tls}_{cls}"] = runs()
        order = {"desk_process_cpu_ms": {"median": 64.0}}
        return {"reject_http": rej,
                "store_growth": {"rust_redb": {"bytes_per_input": 3000.0},
                                 "python_sqlite": {"rows": [{"stamps": False, "bytes_per_input": 2000.0},
                                                            {"stamps": True, "bytes_per_input": 4000.0}]}},
                "stamp_primitives": {"rust_us": {"stamp_sign_blinded_us": 4000.0},
                                     "python_us": {"stamp_sign_blinded_us": {"median": 20000.0}}},
                "desk": {"rust": {"orders": {"1": order, "64": order}}, "python": {"orders": {"64": order}}}}

    def test_report_follows_from_its_inputs(self):
        a = dict(economics_report.ASSUMPTIONS)
        r = economics_report.report({"costs": self.fake()}, a)
        d = r["desk"]["rust"]
        cpu = a["vcpu_hour_usd"] / 3600 / 1e6
        self.assertAlmostEqual(d["sell_usd"], 4000.0 * cpu)
        self.assertAlmostEqual(d["desk_usd_per_stamp"], 64.0 / 64 / 1e3 * a["vcpu_hour_usd"] / 3600)
        self.assertAlmostEqual(d["break_even_stamp_usd"], d["sell_usd"] + d["desk_usd_per_stamp"] + d["honour_usd"])
        self.assertAlmostEqual(d["stamps_signed_per_s_per_core"], 250.0)
        ok = r["classes"]["rust_http"]["ok_stamped"]
        self.assertGreater(ok["durable_bytes"], 0)
        self.assertEqual(r["classes"]["rust_http"]["no_stamp"]["durable_bytes"], 0)
        # a request that spends no stamp costs the attacker only the bytes it sends
        ns = r["classes"]["rust_http"]["no_stamp"]
        self.assertAlmostEqual(ns["attacker_usd"], 500.0 / 1e9 * a["attacker_gb_usd"])
        self.assertAlmostEqual(r["classes"]["rust_http"]["ok_stamped"]["attacker_usd"],
                               500.0 / 1e9 * a["attacker_gb_usd"] + a["price"] * a["asset_usd"])
        row = r["starter"]["rust"]["rows"][0]
        self.assertEqual(row["free_stamps_per_day"], row["identities"] * a["starter_count"])
        self.assertTrue(all(x >= 0 and math.isfinite(x) for x in finite_numbers(r)))

    def test_a_flag_changes_only_what_it_names(self):
        base = economics_report.report({"costs": self.fake()}, dict(economics_report.ASSUMPTIONS))
        dearer = economics_report.report({"costs": self.fake()}, dict(economics_report.ASSUMPTIONS, vcpu_hour_usd=0.08))
        self.assertAlmostEqual(dearer["desk"]["rust"]["sell_usd"], 2 * base["desk"]["rust"]["sell_usd"])
        self.assertEqual(dearer["capacity"]["rust"]["stamps_sold_per_s_per_core"],
                         base["capacity"]["rust"]["stamps_sold_per_s_per_core"])


@requires_rust
@unittest.skipUnless(_can_pin(), "needs taskset, CPUs 0-3 and the release sigil-bench (cargo build --release)")
class QuickSuiteTests(unittest.TestCase):
    """``bench/run_all.py --quick --suite costs`` runs, and its JSON has the shape docs/BENCHMARKS.md reads."""

    SECTIONS = ("environment", "calibration", "spend_http", "reject_http", "stamp_primitives", "desk", "cold_start",
                "spend_committee", "dossier", "payment_latency", "store_growth", "auditor", "timing_seconds")

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp(prefix="sigil-costs-test-")
        cls.out = os.path.join(cls.tmp, "results.json")
        proc = subprocess.run([sys.executable, os.path.join(ROOT, "bench", "run_all.py"), "--quick", "--suite", "costs",
                               "--out", cls.out], capture_output=True, text=True, cwd=ROOT, timeout=900)
        if proc.returncode:
            raise AssertionError(f"run_all --quick --suite costs failed:\n{proc.stdout[-1500:]}\n{proc.stderr[-3000:]}")
        with open(cls.out) as f:
            cls.res = json.load(f)
        cls.costs = cls.res["costs"]

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_every_section_is_present_and_numbers_are_sane(self):
        for name in self.SECTIONS:
            self.assertIn(name, self.costs)
        self.assertNotIn("inproc", self.res)  # --suite costs leaves the classic suite out
        self.assertTrue(all(x >= 0 and math.isfinite(x) for x in finite_numbers(self.costs)))

    def test_machine_description(self):
        env = self.costs["environment"]
        for key in ("cpu", "cores", "kernel", "python", "rustc", "commit", "cargo_lock", "loadavg_start", "loadavg_end",
                    "cpu_times_start", "cpu_times_end", "during_run", "date"):
            self.assertIn(key, env)
        self.assertEqual(len(env["loadavg_start"]), 3)
        self.assertIn("ed25519-dalek", env["cargo_lock"])
        self.assertEqual(len(self.costs["calibration"]), 3)
        self.assertIn("commit", self.res["machine"])

    def test_spend_matrix_covers_both_daemons_and_both_transports(self):
        for name in ("rust_http_c16", "rust_tls_c16", "rust_batch_verify_http_c16", "python_http_c16", "python_tls_c16"):
            cell = self.costs["spend_http"][name]
            self.assertEqual(set(cell) >= {"median", "min", "max", "runs"}, True, name)
            run = cell["runs"][0]
            for key in ("votes_per_s", "p50_ms", "p99_ms", "witness_cpu_us_per_request", "bytes_out_per_request"):
                self.assertIn(key, run, name)
        self.assertTrue(self.costs["spend_http"]["rust_tls_c16"]["runs"][0]["bytes_out_per_request"]
                        > self.costs["spend_http"]["rust_http_c16"]["runs"][0]["bytes_out_per_request"])  # TLS framing costs bytes
        for n in (4, 7):
            self.assertIn(f"rust_n{n}", self.costs["spend_committee"])

    def test_reject_classes_are_answered_as_documented(self):
        expect = {"ok_stamped": "200", "replay": "403", "no_stamp": "403", "bad_stamp": "403", "burn": "403",
                  "garbage": "400", "rate_limited": "429"}
        for kind in ("rust", "python"):
            for tls in ("http", "tls"):
                for cls, status in expect.items():
                    cell = self.costs["reject_http"][f"{kind}_{tls}_{cls}"]
                    statuses = cell["runs"][0]["statuses"]
                    if cls == "rate_limited":  # the first request of the burst may pass
                        self.assertGreater(statuses.get(status, 0), 0, (kind, tls, cls))
                    else:
                        self.assertEqual(set(statuses), {status}, (kind, tls, cls))

    def test_desk_stamp_and_store_sections(self):
        desk = self.costs["desk"]["rust"]
        for key in ("quote_ms", "orders", "by_payment_depth", "starter_3_ms", "quote_scaling", "cheap_rejections_ms", "stamp_bytes"):
            self.assertIn(key, desk)
        row = desk["by_payment_depth"][0]
        for key in ("wrong_amount", "wrong_amount_second_attempt_same_history", "accepted", "payment_bytes"):
            self.assertIn(key, row)
        self.assertIn("stamp_sign_blinded_us", self.costs["stamp_primitives"]["rust_us"])
        self.assertIn("stamp_verify_invalid_us", self.costs["stamp_primitives"]["python_us"])
        self.assertGreater(self.costs["store_growth"]["rust_redb"]["bytes_per_input"], 0)
        self.assertEqual([r["stamps"] for r in self.costs["store_growth"]["python_sqlite"]["rows"]], [False, True])
        for kind in ("rust", "python"):
            self.assertEqual([p["records"] for p in self.costs["cold_start"][kind]], [100, 1000])
        rows = self.costs["dossier"]["n4"]["rows"]
        self.assertEqual([r["history"] for r in rows], [1, 10])
        self.assertTrue(all("peak_alloc_bytes" in r and "spend_request_bytes" in r for r in rows))
        self.assertIn("sign_cpu_ms", self.costs["auditor"])

    def test_the_report_script_reads_the_results(self):
        out = subprocess.run([sys.executable, os.path.join(ROOT, "bench", "economics_report.py"), self.out],
                             capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(out.returncode, 0, out.stderr)
        report = json.loads(out.stdout)
        self.assertIn("assumptions", report)
        self.assertIn("break_even_stamp_usd", report["desk"]["rust"])


if __name__ == "__main__":
    unittest.main()
