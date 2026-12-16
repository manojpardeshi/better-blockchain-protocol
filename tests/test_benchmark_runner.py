"""Failure paths for the reproducible benchmark runner."""

import io
import os
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from bench import run_all


SLEEPING_CHILD = [sys.executable, "-c", "import time; time.sleep(60)"]


class BenchmarkRunnerTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.output = os.path.join(self.tmp.name, "results.json")

    def test_preflight_rejects_unsupported_host(self):
        with mock.patch.object(run_all.sys, "platform", "darwin"):
            with self.assertRaisesRegex(RuntimeError, "requires Linux"):
                run_all.preflight(1, self.output)

    def test_preflight_rejects_invalid_repetitions_even_in_quick_mode(self):
        with self.assertRaisesRegex(ValueError, "--reps must be at least 1"):
            run_all.preflight(0, self.output)

    def test_cpu_description_keeps_x86_model_name(self):
        cpuinfo = "processor: 0\nmodel name\t: Intel(R) Xeon(R) Processor @ 2.10GHz\n"
        self.assertEqual(run_all.cpu_description(cpuinfo), "Intel(R) Xeon(R) Processor @ 2.10GHz")

    def test_cpu_description_reports_distinct_arm_records(self):
        first = "CPU implementer: 0x61\nCPU part: 0x000\nCPU architecture: 8\nCPU variant: 0x0\nCPU revision: 0"
        second = "CPU implementer: 0x61\nCPU part: 0x001"
        cpuinfo = f"processor: 0\n{first}\n\nprocessor: 1\n{first}\n\nprocessor: 2\n{second}\n\nHardware: board"
        self.assertEqual(run_all.cpu_description(cpuinfo),
                         "ARM implementer=0x61, part=0x000, architecture=8, variant=0x0, revision=0; "
                         "ARM implementer=0x61, part=0x001")

    def test_cpu_description_rejects_incomplete_processor_records(self):
        for cpuinfo in ("Hardware: board", "model name: ", "CPU implementer: 0x61\n\nCPU part: 0x000",
                        "processor: 0\nCPU implementer: 0x61\nCPU part: 0x000\n\nprocessor: 1"):
            with self.subTest(cpuinfo=cpuinfo), self.assertRaisesRegex(RuntimeError, "CPU model name or ARM"):
                run_all.cpu_description(cpuinfo)

    def test_generic_arm_model_name_does_not_hide_distinct_parts(self):
        common = "model name: ARMv8 Processor rev 1 (v8l)\nCPU implementer: 0x41"
        cpuinfo = f"processor: 0\n{common}\nCPU part: 0xd03\n\nprocessor: 1\n{common}\nCPU part: 0xd07"
        self.assertEqual(run_all.cpu_description(cpuinfo),
                         "ARM implementer=0x41, part=0xd03; ARM implementer=0x41, part=0xd07")

    def test_python_benchmarks_reject_invalid_counts_before_measuring(self):
        for cmd, option, value in (
            ("inproc", "--n", "-1"), ("inproc", "--n", "0"),
            ("latency", "--n", "0"), ("latency", "--witnesses", "-1"),
            ("seal", "--sizes", "4,0"), ("dossier", "--lengths", "0"),
            ("dossier", "--lengths", "1,invalid"), ("seal", "--sizes", ""),
        ):
            with self.subTest(cmd=cmd, option=option, value=value):
                result = subprocess.run([*run_all.PY, cmd, option, value], capture_output=True, text=True)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn(f"{option}: expected a positive integer", result.stderr)

    def test_preflight_rejects_missing_pinned_cpu(self):
        with (mock.patch.object(run_all.sys, "platform", "linux"),
              mock.patch("builtins.open", mock.mock_open(read_data="model name: test CPU\n")),
              mock.patch.object(run_all.shutil, "which", return_value="/usr/bin/taskset"),
              mock.patch.object(run_all.os, "sched_getaffinity", return_value={1, 2, 3, 4}, create=True)):
            with self.assertRaisesRegex(RuntimeError, "CPUs 0-3 must be available"):
                run_all.preflight(1, self.output)

    def test_preflight_rejects_missing_rust_executable(self):
        with (mock.patch.object(run_all.sys, "platform", "linux"),
              mock.patch("builtins.open", mock.mock_open(read_data="model name: test CPU\n")),
              mock.patch.object(run_all.shutil, "which", return_value="/usr/bin/taskset"),
              mock.patch.object(run_all.os, "sched_getaffinity", return_value={0, 1, 2, 3}, create=True),
              mock.patch.object(run_all.os.path, "isfile", return_value=False)):
            with self.assertRaisesRegex(RuntimeError, "Rust witness executable missing"):
                run_all.preflight(1, self.output)

    def test_preflight_rejects_unusable_taskset(self):
        failed = subprocess.CompletedProcess([], 1, "", "operation not permitted")
        with (mock.patch.object(run_all.sys, "platform", "linux"),
              mock.patch("builtins.open", mock.mock_open(read_data="model name: test CPU\n")),
              mock.patch.object(run_all.shutil, "which", return_value="/usr/bin/taskset"),
              mock.patch.object(run_all.os, "sched_getaffinity", return_value={0, 1, 2, 3}, create=True),
              mock.patch.object(run_all.os.path, "isfile", return_value=True),
              mock.patch.object(run_all.os, "access", return_value=True),
              mock.patch.object(run_all.subprocess, "run", return_value=failed)):
            with self.assertRaisesRegex(RuntimeError, "taskset cannot pin to CPUs 0: operation not permitted"):
                run_all.preflight(1, self.output)

    def test_preflight_rejects_unwritable_output_directory(self):
        succeeded = subprocess.CompletedProcess([], 0, "", "")
        with (mock.patch.object(run_all.sys, "platform", "linux"),
              mock.patch("builtins.open", mock.mock_open(read_data="model name: test CPU\n")),
              mock.patch.object(run_all.shutil, "which", return_value="/usr/bin/taskset"),
              mock.patch.object(run_all.os, "sched_getaffinity", return_value={0, 1, 2, 3}, create=True),
              mock.patch.object(run_all.os.path, "isfile", return_value=True),
              mock.patch.object(run_all.os, "access", return_value=True),
              mock.patch.object(run_all.subprocess, "run", return_value=succeeded),
              mock.patch.object(run_all.tempfile, "mkstemp", side_effect=PermissionError("read only"))):
            with self.assertRaisesRegex(RuntimeError, "cannot create a temporary file in output directory"):
                run_all.preflight(1, self.output)

    def test_atomic_write_preserves_old_result_on_serialization_failure(self):
        with open(self.output, "w") as f:
            f.write("old result")
        with self.assertRaises(TypeError):
            run_all.write_results(self.output, {"partial": object()})
        with open(self.output) as f:
            self.assertEqual(f.read(), "old result")
        self.assertEqual(os.listdir(self.tmp.name), ["results.json"])

    def test_atomic_write_preserves_old_result_on_interrupt(self):
        with open(self.output, "w") as f:
            f.write("old result")
        with mock.patch.object(run_all.json, "dump", side_effect=KeyboardInterrupt):
            with self.assertRaises(KeyboardInterrupt):
                run_all.write_results(self.output, {"complete": True})
        with open(self.output) as f:
            self.assertEqual(f.read(), "old result")
        self.assertEqual(os.listdir(self.tmp.name), ["results.json"])

    def test_atomic_write_replaces_complete_result(self):
        with open(self.output, "w") as f:
            f.write("old result")
        run_all.write_results(self.output, {"complete": True})
        with open(self.output) as f:
            self.assertEqual(f.read(), '{\n "complete": true\n}\n')
        self.assertEqual(os.listdir(self.tmp.name), ["results.json"])

    def test_measurement_failure_leaves_old_result(self):
        with open(self.output, "w") as f:
            f.write("old result")
        with (mock.patch.object(run_all, "preflight"),
              mock.patch.object(run_all, "machine", return_value={}),
              mock.patch.object(run_all, "rust", side_effect=RuntimeError("measurement failed")),
              mock.patch.object(run_all.sys, "argv", ["run_all.py", "--quick", "--out", self.output])):
            with self.assertRaisesRegex(RuntimeError, "measurement failed"):
                run_all.main()
        with open(self.output) as f:
            self.assertEqual(f.read(), "old result")

    def test_quick_run_uses_the_same_temp_directory_for_stores_and_probes(self):
        measurements = {"votes_per_s": 1, "pay_p50_ms": 1}
        with (mock.patch.object(tempfile, "tempdir", self.tmp.name),
              mock.patch.object(run_all.sys, "argv", ["run_all.py", "--quick", "--out", self.output]),
              mock.patch.object(run_all, "preflight", return_value="test CPU"),
              mock.patch.object(subprocess, "run") as machine_command,
              mock.patch.object(run_all, "rust", return_value=measurements) as rust,
              mock.patch.object(run_all, "sh", return_value=measurements) as python_child,
              mock.patch.object(run_all, "http_server"),
              mock.patch.object(run_all, "cost_suite", return_value={}),
              mock.patch.object(run_all, "write_results"),
              mock.patch.object(sys, "stdout", new_callable=io.StringIO)):
            run_all.main()
        machine_command.assert_any_call(("df", "-T", self.tmp.name), capture_output=True, text=True)
        probes = [call.args for call in rust.call_args_list if call.args[0] == "fsync"]
        durable = [call.args for call in rust.call_args_list if "redb" in call.args]
        self.assertEqual(len(probes), 2)
        self.assertEqual(len(durable), 2)
        for args in probes + durable:
            self.assertEqual(args[args.index("--dir") + 1], self.tmp.name)
        self.assertTrue(python_child.call_count)
        for call in python_child.call_args_list:
            self.assertEqual(call.kwargs["env"]["TMPDIR"], self.tmp.name)

    def test_http_server_reaps_witness_on_readiness_failure(self):
        startup_error = TimeoutError("test readiness timeout")
        started = []

        def fail_readiness(cluster, i):
            process = cluster.procs[i]
            self.addCleanup(cluster.stop_all)
            self.assertIsNone(process.poll())
            started.append((cluster.dir, process))
            with open(cluster.witnesses[i]["log"], "wb") as log:
                log.write(b"dropped prefix" + b" " * 4096 + b"startup detail")
            raise startup_error

        with (mock.patch.object(run_all.Cluster, "command", return_value=SLEEPING_CHILD),
              mock.patch.object(run_all.Cluster, "wait_ready", autospec=True, side_effect=fail_readiness),
              mock.patch.object(sys, "stderr", new_callable=io.StringIO) as stderr,
              self.assertRaises(TimeoutError) as raised):
            with run_all.http_server("python", [], "0"):
                self.fail("unready witness entered the benchmark")
        self.assertIs(raised.exception, startup_error)
        (directory, process), = started
        self.assertIsNotNone(process.returncode)
        self.assertFalse(os.path.exists(directory))
        self.assertIn("startup detail", stderr.getvalue())
        self.assertNotIn("dropped prefix", stderr.getvalue())

    def test_http_server_keeps_witness_until_measurement_finishes(self):
        with (mock.patch.object(run_all.Cluster, "command", return_value=SLEEPING_CHILD),
              mock.patch.object(run_all.Cluster, "wait_ready"),
              run_all.http_server("python", [], "0") as cluster):
            self.addCleanup(cluster.stop_all)
            process = cluster.procs[0]
            self.assertIsNone(process.poll())
            self.assertTrue(os.path.isdir(cluster.dir))
        self.assertIsNotNone(process.returncode)
        self.assertFalse(os.path.exists(cluster.dir))

    def test_http_run_rejects_partial_success(self):
        result = {"bench": "http_spend", "n": 4, "ok": 3, "errors": 1, "votes_per_s": 100}
        with mock.patch.object(run_all, "sh", return_value=result):
            with self.assertRaisesRegex(RuntimeError, "incomplete HTTP benchmark: requested 4"):
                run_all.rust("http", "--url", "http://localhost:7000", "--n", "4")

    def test_http_run_rejects_missing_or_inconsistent_counts(self):
        for result in (
            {"bench": "http_spend", "n": 4, "ok": 4},
            {"bench": "http_spend", "n": 5, "ok": 4, "errors": 0},
            {"bench": "http_spend", "n": 4, "ok": True, "errors": 0},
        ):
            with self.subTest(result=result), mock.patch.object(run_all, "sh", return_value=result):
                with self.assertRaisesRegex(RuntimeError, "incomplete HTTP benchmark"):
                    run_all.rust("http", "--n", "4")

    def test_http_run_accepts_complete_measurement(self):
        result = {"bench": "http_spend", "n": 4, "ok": 4, "errors": 0, "votes_per_s": 100}
        with mock.patch.object(run_all, "sh", return_value=result):
            self.assertEqual(run_all.rust("http", "--n", "4"), result)


if __name__ == "__main__":
    unittest.main()
