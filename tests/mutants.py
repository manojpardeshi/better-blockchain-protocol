"""Mutation check of the regression tests of the first red-team pass (docs/AI_THREAT_MODEL.md section 3.2).

Each mutant switches one fix off in memory (``mutate_source`` rewrites a function's source, as
``tests/crash_sweep.py`` does for the store) and names the regression test that must then FAIL.
``python -m tests.mutants NAME TEST_ID`` applies the mutant and runs that test; the exit status is the
test's: a mutant is caught when it is non-zero. ``tests/test_mutants.py`` runs every one in a child process.
Nothing on disk is changed.
"""

import sys
import unittest

from tests.crash_sweep import mutate_source


def _desk():
    from sigil.desk import Desk
    return Desk


def _m(cls_path: str, method: str, old: str, new: str):
    def apply():
        mod, name = cls_path.rsplit(".", 1)
        cls = getattr(__import__(mod, fromlist=[name]), name)
        mutate_source(cls, method, old, new)
    return apply


def _module_function(mod: str, fn: str, old: str, new: str):
    import importlib
    import inspect
    import textwrap

    def apply():
        m = importlib.import_module(mod)
        src = textwrap.dedent(inspect.getsource(getattr(m, fn)))
        if src.count(old) != 1:
            raise SystemExit(f"mutant: {old!r} occurs {src.count(old)} times in {mod}.{fn}")
        ns: dict = {}
        exec(compile(src.replace(old, new), m.__file__, "exec"), vars(m), ns)
        setattr(m, fn, ns[fn])
    return apply


def _both(*mutations):
    def apply():
        for m in mutations:
            m()
    return apply


def _admin_without_paging():
    from sigil import paging, server
    server.WitnessServer.admin_methods = tuple(m for m in server.ADMIN_METHODS if m not in paging.METHODS)


def _m2(cls_path: str, method: str, edits: list):
    """Several replacements in one method (``mutate_source`` re-reads the original file, so they go in one step)."""
    def apply():
        import inspect
        import sys
        import textwrap
        mod, name = cls_path.rsplit(".", 1)
        cls = getattr(__import__(mod, fromlist=[name]), name)
        src = textwrap.dedent(inspect.getsource(getattr(cls, method)))
        for old, new in edits:
            if src.count(old) != 1:
                raise SystemExit(f"mutant: {old!r} occurs {src.count(old)} times in {name}.{method}")
            src = src.replace(old, new)
        ns: dict = {}
        exec(compile(src, sys.modules[cls.__module__].__file__, "exec"), vars(sys.modules[cls.__module__]), ns)
        setattr(cls, method, ns[method])
    return apply


M = "tests.test_stamp_multidesk."
A = "tests.test_desk_advert."
RF = "tests.test_desk_refund."
R = "tests.redteam."
PAGED = "tests.test_paged_handover."
CERT = "tests.test_certificate_double_seal.ADeadTransitionIsNeverCertified."
LATER = "tests.test_certificate_double_seal.ACertificateOfALaterVersion."
INC = "tests.test_incomplete_rotation_release."
MUTANTS = {
    # name: (finding, mutation, test that must fail)
    "desk1_no_quote_lock": ("DESK-1", _m("sigil.desk.Desk", "quote", "with self._quote_lock:", "if True:"),
                            R + "test_desk_redteam.Desk1QuoteCapRace"),
    "desk3_learn_every_charter": ("DESK-3", _m(
        "sigil.desk.Desk", "_take_payment",
        "dossier.charters = {c: ch for c, ch in dossier.charters.items() if c in trusted}", "pass"),
        R + "test_desk_redteam.Desk3RegistryGrowth"),
    "desk4_keep_unpaid_keys": ("DESK-4", _m("sigil.desk.Desk", "_forget_stale_quotes",
                                           "stale = self.store.stale_unpaid(now)", "stale = []"),
                               R + "test_desk_redteam.Desk4QuoteKeyGrowth"),
    "desk5_no_prechecks": ("DESK-5", _m("sigil.desk.Desk", "_within_limits",
                                        "    lim = self.wallet.policy.limits\n",
                                        "    return True\n    lim = self.wallet.policy.limits\n"),
                           R + "test_desk_redteam.Desk5LimitsReconciled"),
    "desk5_charter_chains_unbounded": ("DESK-5", _m("sigil.desk.Desk", "_within_limits",
                                                    "len(dossier.charters) > lim.max_charter_chains", "False"),
                                       R + "test_desk_redteam.Desk5LimitsReconciled"),
    "desk6_no_body_budget": ("DESK-6", _m("sigil.desk.DeskServer", "__init__", "if not server.budget.take(n):",
                                          "if False:"),
                             R + "test_desk_redteam.Desk6BodyBudget"),
    "multidesk_output_pays_two_orders": ("C9", _m2("sigil.desk.Desk", "_take_payment", [
        ('if model.sigil_of(dossier.output(r)) == row["sigil"] and r not in mine:', "if r not in mine:"),
        ('or parcel["lock"] != address["lock"] or model.sigil_of(parcel) != row["sigil"]):', "):")]),
        M + "DeskSideTests.test_an_output_cannot_pay_two_orders"),
    "multidesk_replay_signs_other_values": ("C9", _m(
        "sigil.desk.Desk", "purchase",
        'if row["blinded_hash"] != bound:', "if False:"),
        M + "DeskSideTests.test_the_same_payment_replayed_to_the_same_desk_returns_the_same_stamps"),
    "multidesk_paid_replay_not_bound": ("C9", _m(
        "sigil.desk.Desk", "purchase", 'if row["state"] == "paid" and row["blinded_hash"] != bound:', "if False:"),
        M + "DeskSideTests.test_the_same_payment_replayed_before_delivery_completes_never_signs_fresh_values"),
    "multidesk_pay_before_recording_intent": ("C9", _m(
        "sigil.stampdesk_client.Buyer", "_pay_group",
        "self.save()  # the orders, the pledge and the transaction ID are durable before any witness sees it", "pass"),
        M + "DurabilityTests.test_crash_after_the_witnesses_bound_the_payment_before_it_was_finalised"),
    "multidesk_history_released_after_first_desk": ("C9", _m(
        "sigil.stampdesk_client.Buyer", "_finish", "release = tid is not None and not self._unfinished(tid)",
        "release = tid is not None"),
        M + "PartialDeliveryTests.test_one_desk_does_not_answer_and_resumes_alone_without_a_second_payment"),
    "multidesk_no_pay_grace": ("C9", _m("sigil.desk.Desk", "_take_payment", 'now > row["expires"] + self.pay_grace',
                                        'now > row["expires"]'),
                               M + "PartialDeliveryTests.test_a_quote_that_expired_before_the_desk_saw_the_payment_is_honoured_within_the_grace_period"),
    "commit1_memo_not_checked": ("COMMIT-1", _m("sigil.desk.Desk", "_take_payment",
                                                "self._check_commitment(dossier, ref, bound, commitments)", "pass"),
                                 "tests.test_desk_commit.FrontRun.test_a_purchase_seen_on_the_wire_cannot_be_sold_again_with_other_values"),
    "advert1_signature_not_checked": ("ADVERT-1", _m("sigil.stampdesk_client.Buyer", "advert_problem",
                                                     "why = problem(int(self.w.clock()))", "why = None"),
                                      A + "Forged.test_a_swapped_desk_under_the_genuine_signature_is_refused"),
    "advert2_unsigned_always_taken": ("ADVERT-2", _m("sigil.stampdesk_client.Buyer", "advert_problem",
                                                     "if self.allow_unsigned_desk or witness.unsigned_ok:", "if True:"),
                                      A + "Downgrade.test_a_stripped_signature_is_refused_off_loopback_and_over_plain_http"),
    "advert3_expiry_ignored": ("ADVERT-3", _module_function("sigil.advert", "check_advert",
                                                            "if now >= expires:", "if False:"),
                               A + "Replay.test_a_captured_advert_is_refused_once_it_has_expired"),
    "advert4_desk_of_the_constellation_the_witness_names": ("ADVERT-1", _m(
        "sigil.stampdesk_client.Buyer", "advert_problem",
        "want = cid if cid is not None else witness.info_cid", "want = witness.info_cid"),
        "tests.test_desk_constellation.OtherConstellation.test_a_signed_desk_of_another_constellation_is_not_paid"),
    "refund1_delivered_refundable": ("REFUND-1", _m("sigil.desk.Desk", "refund", 'if row["state"] == "delivered":',
                                                    "if False:"),
                                     RF + "Refunds.test_a_delivered_purchase_is_not_refunded_and_still_re_delivers"),
    "refund2_refunded_still_signs": ("REFUND-2", _m("sigil.desk.Desk", "purchase",
                                                    'if row["state"] in ("refunding", "refunded"):', "if False:"),
                                     RF + "Refunds.test_a_paid_unserved_order_is_refunded_in_full_and_signs_nothing_afterwards"),
    "refund3_second_address_accepted": ("REFUND-3", _m("sigil.desk.Desk", "refund",
                                                       'if self.store.get_refund(purchase_id)["address"] != addr_json:',
                                                       "if False:"),
                                        RF + "Refunds.test_the_refund_is_idempotent_and_only_ever_goes_to_the_first_address"),
    "wal1_unbounded_archive": ("WAL-1", _module_function("sigil.cli", "_read_archive",
                                                         "if m.issparse() or m.size > MAX_ARCHIVE_BYTES or claimed > MAX_ARCHIVE_BYTES:",
                                                         "if False:"),
                               R + "test_wallet_redteam.Wal1HugeArchiveMember"),
    "wal5_plaintext_keys_accepted": ("WAL-5", _module_function(
        "sigil.wallet_store", "_restore", 'if state.get("keys_encrypted") is True and not is_envelope(seeds):',
        "if False:"), R + "test_wallet_redteam.Wal5KeysSwap"),
    "wal5_stale_keys_accepted": ("WAL-5", _module_function("sigil.wallet_store", "_restore", "        if lost:",
                                                           "        if False:"),
                                 R + "test_wallet_redteam.Wal5KeysSwap"),
    "wal6_leaky_utf8_error": ("WAL-6", _module_function(
        "sigil.cli", "_read_secret_file", 'raise CliError(f"{path} is not valid UTF-8") from None',
        'raise CliError(f"{path}: {sys.exc_info()[1]}") from None'),
        R + "test_wallet_redteam.Wal6PassphraseHygiene"),
    "dos1_no_size_check": ("DOS-1", _module_function("sigil.cli", "_load_entry",
                                                     "limits.check_size_of(os.path.getsize(path))", "pass"),
                           R + "test_wallet_redteam.Dos1BondFileLimits"),
    "dos1_no_shape_limits": ("DOS-1", _module_function("sigil.cli", "_load_entry",
                                                       'Dossier.from_json(json.dumps(obj["dossier"]), limits)',
                                                       'Dossier.from_json(json.dumps(obj["dossier"]))'),
                             R + "test_wallet_redteam.Dos1BondFileLimits"),
    "bond4_signs_one_claim_for_ever": ("BOND-4", _m("sigil.auditor.Auditor", "_sign",
                                                    "elif row[1] is not None and now > row[1] + self.max_skew:",
                                                    "elif False:"),
                                       R + "test_bonds_redteam.Bond4WithheldClaim"),
    # Release certificates of a dead transition (SPEC §5.8, formal/MC_lrotm_anyhistory*_mutant.cfg): the rule
    # before, under which a member signed once it held nothing.
    # A later version's certificate read by an earlier one (SPEC §5.8, formal/MC_lroth_anyversion_mutant.cfg).
    "certver_any_version_drops": ("CERT-2", _module_function(
        "sigil.witness", "classify_evidence",
        'elif below is None or e["version"] < below:', "elif True:"),
        LATER + "test_through_a_succession"),
    "certver_own_version_drops": ("CERT-2", _module_function(
        "sigil.witness", "classify_evidence",
        'e["version"] < below:', 'e["version"] <= below:'),
        LATER + "test_versions_lower_equal_and_higher"),
    "certver_adopt_ignores_version": ("CERT-2", _m("sigil.witness.Witness", "_inherit",
        "voter=self.pk, below=version)", "voter=self.pk)"), LATER + "test_through_a_succession"),
    "certver_standby_ignores_version": ("CERT-2", _m("sigil.succession.Standby", "enter",
        "members=members, below=version)", "members=members)"), LATER + "test_through_a_succession"),
    "certver_contested_ignores_version": ("CERT-2", _m("sigil.witness.Witness", "_lone_survivor",
        "self.registry, below=self.version)", "self.registry)"),
        LATER + "test_a_contested_record_is_read_at_its_own_version"),
    "certver_later_certificate_covers": ("CERT-2", _module_function(
        "sigil.witness", "covered", 'e.get("version", version + 1) <= version', "True"),
        LATER + "test_versions_lower_equal_and_higher"),
    "certver_one_later_final_stands_for_all": ("CERT-2", _module_function(
        "sigil.witness", "classify_evidence", '(*k[:2], e["version"])', "(*k[:2], 0)"),
        LATER + "test_a_later_final_one_is_not_lost_behind_an_earlier_ones_expiry"),
    "cert1_unheld_ignores_history": ("CERT-1", _m("sigil.witness.Witness", "unheld",
                                                  "or ever_bound(sigil, rec.log, gen, tid)", "or False"),
                                     CERT + "test_by_rotation_to_members_that_cannot_verify_its_death"),
    "cert1_unheld_ignores_history_takeover": ("CERT-1", _m("sigil.witness.Witness", "unheld",
                                                           "or ever_bound(sigil, rec.log, gen, tid)", "or False"),
                                              CERT + "test_by_takeover_from_a_committee_that_cannot_verify_its_death"),
    # ... and both statements signed as before: the sealed binding is dropped and the coin sealed twice.
    "cert1_no_history_rule": ("CERT-1", _both(
        _m("sigil.witness.Witness", "unheld", "or ever_bound(sigil, rec.log, gen, tid)", "or False"),
        _m("sigil.witness.Witness", "receipt",
           'if ever_bound(sigil, self.records[sigil].log, cert["gen"], cert["tid"]):', "if False:")),
        CERT + "test_by_rotation_to_members_that_cannot_verify_its_death"),
    "cert1_receipt_ignores_history": ("CERT-1", _m(
        "sigil.witness.Witness", "receipt",
        'if ever_bound(sigil, self.records[sigil].log, cert["gen"], cert["tid"]):', "if False:"),
        CERT + "test_no_receipt_either_for_statements_an_older_build_signed"),
    # A hand-over in pages (docs/WIRE.md): staged whole or not at all, bound to one hand-over.
    "paged_any_page": ("HANDOVER-PAGES", _m("sigil.paging.Staging", "page",
                                            'if page_digest(data) != held["digests"][index]:', "if False:"),
                       PAGED + "AllOrNothing.test_a_page_at_another_index_an_altered_page_and_a_truncated_page"),
    "paged_commits_incomplete": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "complete", 'if len(held["pages"]) != n:', 'n = len(held["pages"])\n    if False:'),
        PAGED + "AllOrNothing.test_a_missing_page"),
    "paged_size_not_checked": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "complete", 'if held["staged"] != held["bytes"]:', "if False:"),
        PAGED + "AllOrNothing.test_a_handover_says_its_size_and_is_held_to_it"),
    "paged_stages_past_its_size": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "page", 'if held["staged"] + len(data) > held["bytes"]:', "if False:"),
        PAGED + "AllOrNothing.test_a_handover_says_its_size_and_is_held_to_it"),
    "paged_page_of_any_size": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "page", "if len(data) > MAX_PAGE_BYTES:", "if False:"),
        PAGED + "AllOrNothing.test_the_limits"),
    "paged_total_unbounded": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "begin", "0 < size <= MAX_HANDOVER_BYTES", "0 < size"),
        PAGED + "AllOrNothing.test_the_limits"),
    "paged_keeps_the_first_handover": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "begin", 'if held is None or held["id"] != name:', "if held is None:"),
        PAGED + "AllOrNothing.test_pages_of_two_handovers_do_not_mix"),
    "paged_any_handover_name": ("HANDOVER-PAGES", _m(
        "sigil.paging.Staging", "_held", 'if held is None or held["id"] != name:', "if held is None:"),
        PAGED + "AllOrNothing.test_pages_of_two_handovers_do_not_mix"),
    "paged_staging_never_expires": ("HANDOVER-PAGES", _m(
        "sigil.paging.Slot", "_expire", "self.value is not None and (", "False and ("),
        PAGED + "AllOrNothing.test_an_abandoned_handover_is_dropped"),
    "paged_any_order": ("HANDOVER-PAGES", _m(
        "sigil.paging.Pages", "groups", "if top is not None and low < top:", "if False:"),
        PAGED + "SameState.test_pages_out_of_sigil_order_are_not_committed"),
    "paged_splits_a_sigil": ("HANDOVER-PAGES", _m(
        "sigil.paging.Pages", "groups", "if s < high)", "if s <= high)"),
        PAGED + "SameState.test_adopt_in_pages_stores_the_same_bytes_as_one_request"),
    "paged_charter_not_checked": ("HANDOVER-PAGES", _m(
        "sigil.server.WitnessServer", "_check_named", "if charter_hash(body) != charter:", "if False:"),
        PAGED + "AllOrNothing.test_the_charter_and_the_membership_are_checked_before_anything_is_staged"),
    "paged_without_the_token": ("HANDOVER-PAGES", _admin_without_paging,
                                PAGED + "AllOrNothing.test_the_operator_token_is_needed"),
    "paged_serves_a_stale_snapshot": ("HANDOVER-PAGES", _m(
        "sigil.server.WitnessServer", "_paged", 'if held is not None and held["rev"] != member.rev:', "if False:"),
        PAGED + "SnapshotPages.test_nothing_is_served_from_before_a_change"),
    "paged_to_a_member_that_cannot": ("HANDOVER-PAGES", _m(
        "sigil.server.RemoteNetwork", "_install",
        'and all(paging.FEATURE in getattr(m, "features", []) for m, _ in joiners))', ")"),
        PAGED + "Driver.test_in_one_request_if_any_new_member_does_not"),
    "paged_limit_for_any_adopter": ("HANDOVER-PAGES", _module_function(
        "sigil.handover", "preflight", "adopters and paged(adopters):", "adopters:"),
        PAGED + "OldBuilds.test_the_limit_is_the_pages_only_if_every_adopter_takes_them"),
    "cited_chains_not_given": ("CITED-CHAINS", _m(
        "sigil.server.RemoteNetwork", "_charters_first", "self._give_chains(", "(lambda *a: None)("),
        PAGED + "Driver.test_nothing_is_frozen_if_a_new_member_cannot_be_given_a_cited_chain"),
    "paged_skips_a_signers_last_page": ("HANDOVER-PAGES", _m(
        "sigil.server.RemoteWitness", "_fetch_pages", "for index in range(n):", "for index in range(n - 1):"),
        PAGED + "EveryPageIsTaken.test_every_page_of_a_signers_snapshot_is_taken"),
    "rotate_keeps_compaction_after_a_takeover": ("HANDOVER-BODY", _m(
        "sigil.server.RemoteNetwork", "rotate", "if blocked and compact:", "if False:"),
        PAGED + "AfterAHalfSignedTakeover.test_rotate_completes_the_body_the_standbys_signed"),
    "rotate_freezes_past_a_fenced_committee": ("HANDOVER-BODY", _m(
        "sigil.server.RemoteNetwork", "rotate", "if blocked:\n", "if False:\n"),
        PAGED + "AfterAHalfSignedTakeover.test_rotate_to_another_body_freezes_nobody"),
    # A release while a rotation or takeover is incomplete (SPEC §5.8, formal/MC_lrotz*.cfg).
    "frz1_any_number_frozen": ("FRZ-1", _m("sigil.wallet.Wallet", "unpledge_if_unbound",
                                           "if len(frozen) > faults(len(keys)):", "if False:"),
                               INC + "AFrozenMember.test_two_frozen_members_keep_the_pledge"),
    "frz1_any_number_fenced": ("FRZ-1", _m("sigil.wallet.Wallet", "unpledge_if_unbound",
                                           'if len(fenced) > faults(len(committee["committee"])):', "if False:"),
                               INC + "AFencedStandbyMember.test_two_fenced_keep_the_pledge"),
    "frz1_anyone_excused_from_storing": ("FRZ-1", _m("sigil.wallet.Wallet", "_certify",
                                                     "for pk in failed if pk in retired}", "for pk in failed}"),
                                         INC + "AFrozenMember.test_a_silent_member_beside_a_frozen_one_keeps_the_pledge"),
    "frz1_frozen_not_excused": ("FRZ-1", _m("sigil.wallet.Wallet", "_certify",
                                            "for pk in failed if pk in retired}", "for pk in ()}"),
                                INC + "AFrozenMember.test_the_rotation_completes_after_the_release_and_the_coin_moves"),
    "frz1_retired_since_status_ignored": ("FRZ-1", _m(
        "sigil.wallet.Wallet", "unpledge_if_unbound",
        "if said is None or (said and w.pk not in counted):", "if said is None:"),
        "tests.test_pledge_release_currency.InconsistentAnswers.test_a_member_that_says_it_is_retired_stops_the_release"),
    "frz1_frozen_signs_unasked": ("FRZ-1", _m("sigil.witness.Witness", "unheld",
                                              "(self.frozen and not _retired_ok(req))", "False"),
                                  INC + "AFrozenMember.test_statements_are_signed_only_when_asked_for"),
    "frz1_fenced_signs_unasked": ("FRZ-1", _m("sigil.succession.Standby", "unheld",
                                              "if self.cid is None or not _retired_ok(req):",
                                              "if self.cid is None:"),
                                  INC + "AFencedStandbyMember.test_release_then_the_succession_completes"),
    "frz2_lost_pledge_never_aborted": ("FRZ-2", _m("sigil.wallet.Wallet", "_release_expired_pledges",
                                                   "elif self._abort_unrecorded(s):", "elif False:"),
                                       INC + "ADeadPledgeWithNoPendingEntry.test_it_is_aborted_by_the_death_proof"),
}


def main(name: str, test_id: str) -> int:
    MUTANTS[name][1]()
    suite = unittest.defaultTestLoader.loadTestsFromName(test_id)
    result = unittest.TextTestRunner(verbosity=0, stream=open("/dev/null", "w")).run(suite)
    print(f"{name}: ran {result.testsRun}, failures {len(result.failures)}, errors {len(result.errors)}")
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
