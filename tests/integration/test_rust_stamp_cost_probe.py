"""Small end-to-end check of the optional Rust HTTP stamp resource probe."""

import math
import unittest

from research.rust_stamp_cost_probe import run
from tests.integration.compat_harness import RUST_BIN, requires_rust


class RustStampCostProbeTests(unittest.TestCase):
    def test_invalid_parameters(self):
        with self.assertRaisesRegex(ValueError, "count and concurrency"):
            run(count=0, rust_bin=RUST_BIN)
        with self.assertRaisesRegex(ValueError, "stamp_bits"):
            run(stamp_bits=999, rust_bin=RUST_BIN)

    @requires_rust
    def test_real_rust_http_paths(self):
        result = run(count=2, stamp_bits=1024, concurrency=2, rust_bin=RUST_BIN)
        self.assertEqual(result["transport"], "loopback_http")
        self.assertEqual(result["outcomes"], {
            "sale_signed": 4,
            "spend_accepted": 2,
            "spend_rejected_valid_stamp": 2,
            "spend_rejected_replay": 2,
        })
        self.assertEqual({name: phase["operations"] for name, phase in result["phases"].items()}, {
            "sale_sign": 4,
            "spend_accepted": 2,
            "spend_rejected_valid_stamp": 2,
            "spend_rejected_replay": 2,
        })
        for phase in result["phases"].values():
            self.assertTrue(math.isfinite(phase["wall_seconds"]))
            self.assertGreaterEqual(phase["wall_seconds"], 0)
            self.assertIsInstance(phase["redb_file_bytes_delta"], int)
            latency = phase["request_latency_ms"]
            self.assertEqual(latency["count"], phase["operations"])
            self.assertLessEqual(latency["min"], latency["p50"])
            self.assertLessEqual(latency["p50"], latency["p95"])
            self.assertLessEqual(latency["p95"], latency["max"])
            self.assertTrue(math.isfinite(latency["max"]))
            self.assertGreaterEqual(latency["min"], 0)
            self.assertNotIn("cpu_seconds", phase)
            self.assertNotIn("rows_by_kind", phase)


if __name__ == "__main__":
    unittest.main()
