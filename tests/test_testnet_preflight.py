"""Read-only operator preflight checks against real local witness endpoints."""

import copy
from datetime import datetime
import hashlib
import io
import json
import signal
import os
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

from sigil import Network
from sigil.charter import (Registry, charter_body, charter_hash, checkpoint_hash,
                           constellation_id, sign_charter, successor_clause)
from sigil.crypto import KeyPair
from sigil.witnessd import load_registry
from sigil.server import RemoteWitness, WitnessServer
from sigil.stampdesk_client import DeskClient, DeskRefusal
from testnet.launcher import Testnet
from tests.tls_pki import Pki
from testnet.preflight import _report_error, check, main


class TestnetPreflightArgumentTests(unittest.TestCase):
    def test_timeout_must_be_finite(self):
        for value in ("nan", "inf", "-inf", "1e309", "0", "-1"):
            with self.subTest(value=value), redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as raised:
                    main(["--registry", "unused.json", "--directory", "unused.json",
                          "--timeout", value])
                self.assertEqual(raised.exception.code, 2)


class TestnetPreflightTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="sigil-preflight-")
        cls.tn = Testnet(cls.tmp.name)
        cls.tn.create(constellations=1, witnesses=2)
        cls.tn.start_all()
        cls.registry = load_registry(cls.tn.path("registry.json"))
        with open(cls.tn.path("directory.json")) as stream:
            cls.directory = json.load(stream)
        cls.cid = next(iter(cls.directory["constellations"]))

    @classmethod
    def tearDownClass(cls):
        cls.tn.stop_all(signal.SIGKILL)
        cls.tmp.cleanup()

    def test_live_endpoints_match_registry(self):
        self.assertEqual(check(self.directory, self.registry, allow_http=True), [])
        self.assertEqual(main(["--registry", self.tn.path("registry.json"),
                               "--directory", self.tn.path("directory.json"), "--allow-http"]), 0)

    def test_down_witness_is_reported_and_recovery_passes(self):
        victim = 1
        url = self.tn.url(victim)
        self.tn.kill(victim, signal.SIGKILL)
        try:
            errors = check(self.directory, self.registry, allow_http=True, timeout=1)
            self.assertTrue(any(url in error and "unreachable or malformed reply" in error
                                for error in errors), errors)
            self.assertTrue(any("endpoint keys do not match current charter" in error
                                for error in errors), errors)
            output = io.StringIO()
            with redirect_stdout(output):
                self.assertEqual(main(["--registry", self.tn.path("registry.json"),
                                       "--directory", self.tn.path("directory.json"),
                                       "--allow-http", "--timeout", "1"]), 1)
            self.assertIn(url, output.getvalue())
        finally:
            self.tn.start(victim)
            self.tn.wait_ready(victim)
        self.assertEqual(check(self.directory, self.registry, allow_http=True), [])

    def test_json_report_records_live_success_and_input_hashes(self):
        report_path = self.tn.path("preflight-success.json")
        self.assertEqual(main(["--registry", self.tn.path("registry.json"),
                               "--directory", self.tn.path("directory.json"),
                               "--allow-http", "--report-json", report_path]), 0)
        with open(report_path) as stream:
            report = json.load(stream)
        self.assertEqual(report["schema_version"], 1)
        self.assertTrue(report["success"])
        self.assertEqual(report["errors"], [])
        self.assertIsNotNone(datetime.fromisoformat(report["checked_at_utc"].replace("Z", "+00:00")).tzinfo)
        for name in ("registry", "directory"):
            with open(self.tn.path(f"{name}.json"), "rb") as stream:
                expected_hash = hashlib.sha256(stream.read()).hexdigest()
            self.assertEqual(report[f"{name}_sha256"], expected_hash)

    def test_json_report_redacts_live_outage(self):
        report_path = self.tn.path("preflight-outage.json")
        self.tn.kill(0)
        try:
            self.assertEqual(main(["--registry", self.tn.path("registry.json"),
                                   "--directory", self.tn.path("directory.json"),
                                   "--allow-http", "--timeout", "0.5",
                                   "--report-json", report_path]), 1)
            with open(report_path) as stream:
                contents = stream.read()
            report = json.loads(contents)
            self.assertFalse(report["success"])
            self.assertIn("endpoint_unreachable_or_malformed", report["errors"])
            for url in self.directory["constellations"][self.cid]:
                self.assertNotIn(url, contents)
            for key in self.registry.latest(self.cid)["witnesses"]:
                self.assertNotIn(key, contents)
        finally:
            self.tn.start(0)
            self.tn.wait_ready(0)

    def test_json_report_records_malformed_registry(self):
        registry_path = self.tn.path("invalid-registry.json")
        report_path = self.tn.path("preflight-invalid.json")
        with open(registry_path, "wb") as stream:
            stream.write(b"{invalid")
        self.assertEqual(main(["--registry", registry_path,
                               "--directory", self.tn.path("directory.json"),
                               "--report-json", report_path]), 1)
        with open(report_path) as stream:
            report = json.load(stream)
        self.assertFalse(report["success"])
        self.assertEqual(report["errors"], ["invalid_input"])
        self.assertEqual(report["registry_sha256"], hashlib.sha256(b"{invalid").hexdigest())
        self.assertIsNotNone(report["directory_sha256"])

    def test_duplicate_input_keys_are_rejected_in_both_modes(self):
        for kind, data in (("registry", b'{"same":[],"same":[]}'),
                           ("directory", b'{"constellations":{"same":[],"same":[]}}')):
            path = self.tn.path(f"duplicate-{kind}.json")
            with open(path, "wb") as stream:
                stream.write(data)
            for report_enabled in (False, True):
                with self.subTest(kind=kind, report=report_enabled):
                    report_path = self.tn.path(f"duplicate-{kind}-report.json")
                    args = ["--registry", path if kind == "registry" else self.tn.path("registry.json"),
                            "--directory", path if kind == "directory" else self.tn.path("directory.json")]
                    if report_enabled:
                        args += ["--report-json", report_path]
                    output = io.StringIO()
                    with redirect_stdout(output):
                        self.assertEqual(main(args), 1)
                    self.assertIn("duplicate JSON key", output.getvalue())
                    if report_enabled:
                        with open(report_path) as stream:
                            report = json.load(stream)
                        self.assertFalse(report["success"])
                        self.assertEqual(report["errors"], ["invalid_input"])
                        self.assertEqual(report[f"{kind}_sha256"], hashlib.sha256(data).hexdigest())

    def test_json_report_cannot_overwrite_an_input(self):
        registry_path = self.tn.path("registry.json")
        with open(registry_path, "rb") as stream:
            original = stream.read()
        with self.assertRaises(SystemExit) as raised:
            main(["--registry", registry_path, "--directory", self.tn.path("directory.json"),
                  "--report-json", registry_path])
        self.assertEqual(raised.exception.code, 2)
        with open(registry_path, "rb") as stream:
            self.assertEqual(stream.read(), original)

    def test_json_report_marks_unreadable_input_hash_null(self):
        report_path = self.tn.path("preflight-missing.json")
        self.assertEqual(main(["--registry", self.tn.path("missing-registry.json"),
                               "--directory", self.tn.path("directory.json"),
                               "--report-json", report_path]), 1)
        with open(report_path) as stream:
            report = json.load(stream)
        self.assertEqual(report["errors"], ["invalid_input"])
        self.assertIsNone(report["registry_sha256"])
        self.assertIsNotNone(report["directory_sha256"])

    def test_requires_explicit_http_flag(self):
        errors = check(self.directory, self.registry)
        self.assertTrue(any("must use HTTPS" in error for error in errors), errors)

    def test_reused_url_does_not_count_as_second_member(self):
        for suffix in ("", "/"):
            with self.subTest(suffix=suffix):
                directory = copy.deepcopy(self.directory)
                urls = directory["constellations"][self.cid]
                urls[1] = urls[0] + suffix
                errors = check(directory, self.registry, allow_http=True)
                self.assertTrue(any("URL reused" in error for error in errors), errors)
                self.assertTrue(any("endpoint keys do not match" in error for error in errors), errors)

    def test_reused_https_url_with_case_and_default_port_is_rejected(self):
        directory = copy.deepcopy(self.directory)
        directory["constellations"][self.cid] = [
            "https://Node.Example", "https://node.example:443/"]
        first_key = self.registry.latest(self.cid)["witnesses"][0]
        chain = self.registry.chain(self.cid)

        class Fake:
            pk = first_key
            features = []

            def __init__(self, url, timeout):
                pass

            def _info(self):
                return {"pk": self.pk, "constellation": self_cid,
                        "version": 0, "frozen": False, "features": []}

            def chain(self, cid):
                return chain

        self_cid = self.cid
        with patch("testnet.preflight.RemoteWitness", Fake):
            errors = check(directory, self.registry)
        self.assertTrue(any("URL reused" in error for error in errors), errors)

    def test_rejects_stale_or_spoofed_endpoint(self):
        class Fake:
            pk = "wrong-key"

            def __init__(self, url, timeout):
                pass

            def _info(self):
                return {"pk": self.pk, "constellation": "wrong-cid", "version": 9, "frozen": True}

            def chain(self, cid):
                return []

        with patch("testnet.preflight.RemoteWitness", Fake):
            errors = check(self.directory, self.registry, allow_http=True)
        self.assertTrue(any("constellation/version" in error for error in errors), errors)
        self.assertTrue(any("public key is not" in error for error in errors), errors)
        self.assertTrue(any("served charter chain differs" in error for error in errors), errors)
        self.assertTrue(any("frozen or fenced" in error for error in errors), errors)

    def test_rejects_missing_committee_and_bad_url(self):
        directory = copy.deepcopy(self.directory)
        directory["constellations"][self.cid][0] = "https://user@node.example/v0/info"
        directory["committees"] = {"unknown": ["https://node.example"]}
        errors = check(directory, self.registry, allow_http=True)
        self.assertTrue(any("credentials, path" in error for error in errors), errors)
        self.assertTrue(any("committee has no constellation" in error for error in errors), errors)

    def test_committee_membership_and_role(self):
        body = charter_body("operator", 0, ["w1", "w2"], None,
                            successor_clause(["s1", "s2"], 60))
        cid = constellation_id(body)
        chain = [{"body": body, "sigs": {}}]
        registry = Registry()
        registry.add_chain(cid, chain)
        directory = {"constellations": {cid: ["https://w1.example", "https://w2.example"]},
                     "committees": {cid: ["https://s1.example", "https://s2.example"]}}

        class Fake:
            def __init__(self, url, timeout):
                self.pk = url.split("//")[1].split(".")[0]
                self.role = "standby" if self.pk.startswith("s") else "witness"

            def _info(self):
                return {"pk": self.pk, "role": self.role, "constellation": cid,
                        "version": 0, "frozen": False}

            def chain(self, asked):
                return chain

        with patch("testnet.preflight.RemoteWitness", Fake), patch("testnet.preflight.RemoteStandby", Fake):
            self.assertEqual(check(directory, registry), [])
            del directory["committees"]
            errors = check(directory, registry)
            self.assertTrue(any("expected 2 URLs, got 0" in error for error in errors), errors)
            directory["committees"] = {cid: ["https://w3.example", "https://w4.example"]}
            errors = check(directory, registry)
            self.assertTrue(any("wrong daemon role" in error for error in errors), errors)

    def test_checkpointed_charter_requires_checkpoint_feature(self):
        key = KeyPair.generate()
        standby = KeyPair.generate()
        genesis = charter_body("checkpointed", 0, [key.pk], None)
        cid = constellation_id(genesis)
        current = charter_body("checkpointed", 1, [key.pk], charter_hash(genesis),
                               successor_clause([standby.pk], 60),
                               checkpoint=checkpoint_hash([["a" * 64, 0, "b" * 64]]))
        chain = [{"body": genesis, "sigs": {}},
                 {"body": current, "sigs": {key.pk: sign_charter(key, current)}}]
        registry = Registry()
        registry.add_chain(cid, chain)
        directory = {"constellations": {cid: ["https://witness.example"]},
                     "committees": {cid: ["https://standby.example"]}}

        class Fake:
            def __init__(self, url, timeout):
                self.role = "standby" if "standby" in url else "witness"
                self.pk = standby.pk if self.role == "standby" else key.pk
                self.features = Fake.first_features[self.role]

            def _info(self):
                return {"pk": self.pk, "constellation": cid, "version": 1,
                        "role": self.role, "frozen": False, "features": Fake.second_features[self.role]}

            def chain(self, asked):
                return chain

        with patch("testnet.preflight.RemoteWitness", Fake), patch("testnet.preflight.RemoteStandby", Fake):
            # The first INFO is cached by the client constructor; a later INFO
            # must not hide an old daemon's lack of checkpoint support.
            Fake.first_features = {"witness": [], "standby": ["checkpoint"]}
            Fake.second_features = {"witness": ["checkpoint"], "standby": ["checkpoint"]}
            errors = check(directory, registry)
            self.assertTrue(any("witness" in error and "checkpoint" in error for error in errors), errors)
            Fake.first_features = {"witness": ["checkpoint"], "standby": ["checkpoint"]}
            Fake.second_features = {"witness": ["checkpoint"], "standby": []}
            errors = check(directory, registry)
            self.assertTrue(any("standby" in error and "checkpoint" in error for error in errors), errors)
            Fake.second_features["standby"] = ["checkpoint"]
            self.assertEqual(check(directory, registry), [])


if __name__ == "__main__":
    unittest.main()


class StampGatePreflightTests(unittest.TestCase):
    """A witness that advertises stamps must refuse a tokenless sell_stamp (docs/design/PAID_STAMPS.md)."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="sigil-preflight-stamps-")
        cls.tn = Testnet(cls.tmp.name)
        cls.tn.create(constellations=1, witnesses=1, stamps=True)
        cls.tn.start_all()
        cls.registry = load_registry(cls.tn.path("registry.json"))
        with open(cls.tn.path("directory.json")) as stream:
            cls.directory = json.load(stream)

    @classmethod
    def tearDownClass(cls):
        cls.tn.stop_all(signal.SIGKILL)
        cls.tmp.cleanup()

    def test_a_gated_stamp_seller_passes(self):
        self.assertEqual(check(self.directory, self.registry, allow_http=True), [])

    def test_an_open_stamp_seller_fails(self):
        with patch("sigil.server.RemoteWitness.sell_stamp", return_value=5):
            errors = check(self.directory, self.registry, allow_http=True)
        self.assertEqual(len(errors), 1)
        self.assertIn("sells stamps without a token", errors[0])

    def test_a_seller_refusing_for_another_reason_fails(self):
        from sigil.witness import Rejected
        with patch("sigil.server.RemoteWitness.sell_stamp", side_effect=Rejected("stamps are not sold here")):
            errors = check(self.directory, self.registry, allow_http=True)
        self.assertTrue(any("another reason than the token" in e for e in errors), errors)


class DeskPreflightTests(unittest.TestCase):
    """A witness that advertises a stamp desk: the desk must be reachable, agree and quote (docs/design/PAID_STAMPS.md)."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="sigil-preflight-desks-")
        cls.tn = Testnet(cls.tmp.name)
        cls.tn.create(constellations=2, witnesses=1, stamps=True)   # a payment home and one stamped witness with a desk
        cls.tn.start_all()
        cls.registry = load_registry(cls.tn.path("registry.json"))
        with open(cls.tn.path("directory.json")) as stream:
            cls.directory = json.load(stream)

    @classmethod
    def tearDownClass(cls):
        cls.tn.stop_all(signal.SIGKILL)
        cls.tmp.cleanup()

    def check(self, **kw):
        return check(self.directory, self.registry, allow_http=True, **kw)

    def test_a_working_desk_passes(self):
        self.assertEqual(self.check(), [])

    def test_a_desk_that_is_down_fails(self):
        (i,) = self.tn.desks()
        self.tn.kill_desk(i, signal.SIGKILL)
        try:
            errors = self.check()
            self.assertEqual(len(errors), 1, errors)
            self.assertIn("desk unreachable", errors[0])
            self.assertEqual(_report_error(errors[0]), "desk_unreachable")
        finally:
            self.tn.start_desk(i)
            self.tn.wait_desk_ready(i)
        self.assertEqual(self.check(), [])

    def test_a_desk_that_disagrees_with_its_witness_fails(self):
        real = DeskClient.info

        def other(client):
            return dict(real(client), pk="00" * 32)
        with patch.object(DeskClient, "info", other):
            errors = self.check()
        self.assertEqual([_report_error(e) for e in errors], ["desk_advertisement_mismatch"])

    def test_a_desk_that_will_not_quote_fails_and_the_quote_can_be_skipped(self):
        def refuse(client, method, body):
            raise DeskRefusal(403, "rejected", "too many open quotes")
        with patch.object(DeskClient, "call", refuse):
            errors = self.check()
            self.assertEqual([_report_error(e) for e in errors], ["desk_quote_failed"])
            self.assertEqual(self.check(desk_quote=False), [])

    def test_a_quote_at_another_price_fails(self):
        real = DeskClient.call

        def dear(client, method, body):
            q = real(client, method, body)
            return dict(q, amount=q["amount"] + 1)
        with patch.object(DeskClient, "call", dear):
            errors = self.check()
        self.assertEqual([_report_error(e) for e in errors], ["desk_quote_failed"])

    def test_a_malformed_advertisement_fails(self):
        real = RemoteWitness._info

        def bad(client):
            return dict(real(client), desk={"url": 5})
        with patch.object(RemoteWitness, "_info", bad):
            errors = self.check()
        self.assertEqual({_report_error(e) for e in errors}, {"desk_advertisement_malformed"})   # both witnesses are patched


class TestnetPreflightRequireTlsTests(unittest.TestCase):
    """``--require-tls``: https endpoints with verifying certificates that refuse operator calls."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="sigil-preflight-tls-")
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name
        self.pki = Pki(self.dir, "good")
        self.cert, self.key = self.pki.issue()
        self.sim = Network()
        self.cid = self.sim.create_constellation("tlsnet", n=1)
        self.witness = self.sim.all_witnesses(self.cid)[0]

    def serve(self, **kw):
        server = WitnessServer(self.witness, **kw).start()
        self.addCleanup(server.stop)
        return server

    def directory(self, url, **extra):
        return {"constellations": {self.cid: [url]}, **extra}

    def check(self, url, **kw):
        return check(self.directory(url), self.sim.registry, timeout=2, require_tls=True, **kw)

    def test_verified_https_with_refused_operator_calls_passes(self):
        for kw in ({"admin_token": "tok"}, {"admin_token": "tok", "admin_port": 0}, {}):
            with self.subTest(kw=kw):
                server = self.serve(tls_cert=self.cert, tls_key=self.key, **kw)
                self.assertEqual(self.check(server.url, cafile=self.pki.ca_file), [])

    def test_plain_http_is_a_failure(self):
        server = self.serve(admin_token="tok")
        errors = self.check(server.url)  # no --allow-http: already refused as a public URL
        self.assertTrue(any("must use HTTPS" in e for e in errors), errors)
        errors = self.check(server.url, allow_http=True)  # as a library call that allows http
        self.assertTrue(any("TLS required" in e for e in errors), errors)

    def test_untrusted_certificate_is_a_failure(self):
        server = self.serve(tls_cert=self.cert, tls_key=self.key, admin_token="tok")
        other = Pki(self.dir, "other")
        for cafile in (None, other.ca_file):  # system trust does not know the test CA either
            errors = self.check(server.url, cafile=cafile)
            self.assertTrue(any("certificate does not verify" in e for e in errors), errors)

    def test_certificate_for_another_host_is_a_failure(self):
        cert, key = self.pki.issue("elsewhere", dns=("elsewhere.example",), ips=("10.1.2.3",))
        server = self.serve(tls_cert=cert, tls_key=key, admin_token="tok")
        errors = self.check(server.url, cafile=self.pki.ca_file)
        self.assertTrue(any("certificate does not verify" in e for e in errors), errors)

    def test_accepted_operator_call_is_a_failure(self):
        server = self.serve(tls_cert=self.cert, tls_key=self.key, admin_token="tok")
        server.check_admin = lambda header, method="": None  # a misconfigured server: no authentication
        errors = self.check(server.url, cafile=self.pki.ca_file)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("unauthenticated operator call", errors[0])
        self.assertIn("HTTP 200", errors[0])

    def test_without_the_flag_nothing_is_required(self):
        server = self.serve(admin_token="tok")
        self.assertEqual(check(self.directory(server.url), self.sim.registry, timeout=2, allow_http=True), [])

    def test_main_reads_the_directory_ca_and_reports_codes(self):
        server = self.serve(tls_cert=self.cert, tls_key=self.key, admin_token="tok")
        registry_path = os.path.join(self.dir, "registry.json")
        directory_path = os.path.join(self.dir, "directory.json")
        report = os.path.join(self.dir, "report.json")
        with open(registry_path, "w") as f:
            json.dump({cid: self.sim.registry.chain(cid) for cid in self.sim.registry.ids()}, f)
        args = ["--registry", registry_path, "--directory", directory_path, "--require-tls",
                "--timeout", "2", "--report-json", report]
        with open(directory_path, "w") as f:
            json.dump(self.directory(server.url, ca="missing-ca.pem"), f)
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(main(args), 1, out.getvalue())
        self.assertIn("no such file", out.getvalue())
        with open(directory_path, "w") as f:  # a relative path is relative to the directory file
            json.dump(self.directory(server.url, ca=os.path.basename(self.pki.ca_file)), f)
        with redirect_stdout(io.StringIO()):
            self.assertEqual(main(args), 0)
        with open(directory_path, "w") as f:
            json.dump(self.directory(server.url, ca=self.pki.ca_pem), f)
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(main(args), 0, out.getvalue())
        with open(report) as f:
            self.assertEqual(json.load(f)["errors"], [])
        with open(directory_path, "w") as f:
            json.dump(self.directory(server.url), f)  # no "ca": system trust rejects the test CA
        with redirect_stdout(io.StringIO()):
            self.assertEqual(main(args), 1)
        with open(report) as f:
            self.assertIn("certificate_not_verified", json.load(f)["errors"])

    def test_require_tls_contradicts_allow_http(self):
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            main(["--registry", "r.json", "--directory", "d.json", "--require-tls", "--allow-http"])
