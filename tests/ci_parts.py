"""How CI splits ``tests/integration`` into parallel jobs (``integration`` in .github/workflows/test.yml).

The whole suite no longer fits one job's time limit, so the workflow runs a matrix over ``PARTS``:

    python -m unittest -v $(python tests/ci_parts.py modules <part>)

``tests/test_ci_parts.py`` fails if a test module under ``tests/integration`` is in no part or in two,
or if the workflow's matrix and ``PARTS`` disagree, so a new test file cannot silently drop out of CI.
Add a new module to the part with the most headroom (see the expected times in the workflow).
"""

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INTEGRATION = os.path.join(ROOT, "tests", "integration")

PARTS = {
    # The chaos harness self-tests, the big module alone (about 22 min locally).
    "chaos-core": [
        "tests.integration.chaos.test_chaos",
    ],
    # The other chaos harness self-tests: desk, refunds, stamps, Byzantine standby (about 14 min locally).
    "chaos-rest": [
        "tests.integration.chaos.test_byzantine_standby",
        "tests.integration.chaos.test_deep_confirmation",
        "tests.integration.chaos.test_payment_recovery",
        "tests.integration.chaos.test_port_conflict",
        "tests.integration.chaos.test_product_defects",
        "tests.integration.chaos.test_refunds",
        "tests.integration.chaos.test_s6_ordering",
        "tests.integration.chaos.test_settle_gave_up",
        "tests.integration.chaos.test_stamps_settle",
        "tests.integration.chaos.test_supply",
        "tests.integration.chaos.test_undelivered_class",
    ],
    # The end-to-end flows, soak (180 s) and compatibility tests (about 18 min locally).
    "e2e": [
        "tests.integration.test_admission",
        "tests.integration.test_admission_load",
        "tests.integration.test_bond_claim",
        "tests.integration.test_bond_claim_daemons",
        "tests.integration.test_bugs_found",
        "tests.integration.test_crash_burst",
        "tests.integration.test_daemon_ops",
        "tests.integration.test_desk_crash",
        "tests.integration.test_deskd",
        "tests.integration.test_disk_full",
        "tests.integration.test_double_spend",
        "tests.integration.test_evidence_charter",
        "tests.integration.test_gossip",
        "tests.integration.test_handover_adversary",
        "tests.integration.test_handover_daemons",
        "tests.integration.test_incomplete_rotation_daemons",
        "tests.integration.test_late_bind_daemons",
        "tests.integration.test_late_standby_daemons",
        "tests.integration.test_release_certificate_daemons",
        "tests.integration.test_release_progress_daemons",
        "tests.integration.test_listener_redteam",
        "tests.integration.test_operator_cli_smoke",
        "tests.integration.test_payments_cli",
        "tests.integration.test_persistence",
        "tests.integration.test_port_hold",
        "tests.integration.test_recovery",
        "tests.integration.test_reply_bounds",
        "tests.integration.test_released_replay_daemons",
        "tests.integration.test_reverse_proxy",
        "tests.integration.test_rotation",
        "tests.integration.test_rust_stamp_cost_probe",
        "tests.integration.test_soak",
        "tests.integration.test_stamp_desk",
        "tests.integration.test_stamp_key_restart",
        "tests.integration.test_stamp_pacing",
        "tests.integration.test_stampless_standing",
        "tests.integration.test_status_bounds",
        "tests.integration.test_status_truncation",
        "tests.integration.test_store_compat",
        "tests.integration.test_store_init",
        "tests.integration.test_succession",
        "tests.integration.test_swap",
        "tests.integration.test_tls_files_daemons",
        "tests.integration.test_tls_interop",
        "tests.integration.test_top_up_daemons",
        "tests.integration.test_trusted_proxy",
        "tests.integration.test_wallet_kill",
        "tests.integration.test_wire_compat",
        "tests.integration.test_wire_framing",
        "tests.integration.test_wire_strict",
    ],
}

# Builds of the Rust witness from before a protocol change, which some tests run beside the current one to show
# that old and new daemons still work together. Each entry is the commit of this repository a binary is built
# from and the tests that need *that* build. These tests are skipped in the matrix run above (which does not set
# SIGIL_OLD_WITNESS_BIN); the `e2e` job then builds each pin once and runs its tests with tests/old_witness.py,
# which fails if any of them is skipped.
#
# This is the one place the commits are recorded. A pin is the last build from before the change its tests are
# about, so it does NOT move forward with main. Change it only when (a) a new protocol change needs a
# "daemon from just before it" test (add an entry), (b) support for daemons that old is dropped (delete the
# entry together with its tests), or (c) the pinned source no longer builds with the current stable Rust
# (move to a later commit that still predates the change). Use full 40-character hashes: CI fetches by hash.
OLD_WITNESS = {
    # Before release certificates (SPEC 5.8).
    "36cfa65bf31d1428d540b7ee03ac44e042ad2e61": [
        "tests.integration.test_release_certificate_daemons.AHomeOfOlderDaemons",
    ],
    # Before storage receipts and the final form of a release certificate (SPEC 5.8).
    "2a7a2d8b1d0ab0e8e4626de3c5f2087dcb3e4ae3": [
        "tests.integration.test_release_certificate_daemons.AHomeOfDaemonsWithoutReceipts",
    ],
    # Before the charter's evidence flag.
    "9bf00b432e90247e98dbe8c286e1f90475c4c666": [
        "tests.integration.test_evidence_charter.AgainstAnOlderDaemon",
    ],
    # Before a member refused to certify a binding its log ever held (SPEC 5.8).
    "f5ddf572bab64fc5c5c2efe52eb60c8ed25e85a6": [
        "tests.integration.test_release_certificate_daemons.AHomeFromBeforeTheHistoryRule",
    ],
    # Before hand-overs in pages (docs/WIRE.md "Hand-over in pages"), before a final certificate stopped
    # dropping bindings at versions not later than its own, and before a frozen or fenced member signed
    # release statements (SPEC 5.8).
    "5972adc6d41d5b9d3cdce00cfb7348c6df995b43": [
        "tests.integration.test_handover_daemons.AHomeFromBeforePagedHandover",
        "tests.integration.test_release_certificate_daemons.AHomeFromBeforeCertificateVersions",
        "tests.integration.test_incomplete_rotation_daemons.AFrozenOlderMember",
    ],
}


def modules_on_disk() -> list:
    """Every test module (``test*.py``) under tests/integration, as dotted names."""
    found = []
    for dirpath, dirnames, filenames in os.walk(INTEGRATION):
        dirnames[:] = [d for d in dirnames if d != "__pycache__"]
        for name in filenames:
            if name.startswith("test") and name.endswith(".py"):
                rel = os.path.relpath(os.path.join(dirpath, name[:-3]), ROOT)
                found.append(rel.replace(os.sep, "."))
    return sorted(found)


def problems() -> list:
    """Modules in no part, in two parts, or named by a part but absent from disk."""
    disk = set(modules_on_disk())
    where = {}
    for part, mods in PARTS.items():
        for m in mods:
            where.setdefault(m, []).append(part)
    out = []
    for m in sorted(disk - set(where)):
        out.append(f"{m}: in no CI part")
    for m, parts in sorted(where.items()):
        if len(parts) > 1:
            out.append(f"{m}: in several CI parts {parts}")
        if m not in disk:
            out.append(f"{m}: listed in part {parts[0]} but no such test module")
    return out


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "modules" and sys.argv[2] in PARTS:
        print(" ".join(PARTS[sys.argv[2]]))
    elif len(sys.argv) == 2 and sys.argv[1] == "check":
        bad = problems()
        print("\n".join(bad) or "ok")
        sys.exit(1 if bad else 0)
    else:
        sys.exit("usage: ci_parts.py modules <%s> | check" % "|".join(PARTS))
