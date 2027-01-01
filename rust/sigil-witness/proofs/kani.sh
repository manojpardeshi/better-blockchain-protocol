#!/usr/bin/env bash
# Run Kani harnesses one at a time, each under a wall-clock limit, and print one line per harness.
#
#   proofs/kani.sh [-t SECONDS] harness...     run these harnesses
#   proofs/kani.sh [-t SECONDS] --completing   the harnesses docs/VERIFY_RUST.md section 2 records as completing
#   proofs/kani.sh [-t SECONDS] --stretch      the harnesses that do not complete ("stretch")
#   proofs/kani.sh [-t SECONDS] --all          both
#
# Exit status is 1 if any harness FAILED (except the bug-1 documentation harness) or errored, or
# if a harness expected to complete timed out or ran out of memory.
# The `stretch` harnesses (votes_of_seal over `Json`, the whole parser in one run) did not finish in
# 400-1200 s when last tried (docs/VERIFY_RUST.md section 2.3; the compositional harnesses of
# sections 2.1 and 2.2 and exhaustive tests stand in for them). They are kept to see whether a newer
# Kani gets through them: a timeout or running out of memory does not fail the run, a FAILED or
# broken one does. `parse_unicode_escape_finds_bug_1` documents
# bug 1 (fixed), so a run that finishes is now SUCCESSFUL. Logs go to kani-logs/.
set -uo pipefail
cd "$(dirname "$0")"
limit=1200
if [ "${1:-}" = "-t" ]; then limit="$2"; shift 2; fi
completing=(quorum_intersection_all_n quorum_of_empty_charter_is_one init_satisfies_invariant
            spend_refines_tla_and_preserves_invariant release_refines_tla_and_preserves_invariant
            lone_top_is_lone_local votes_not_above_is_resolve_ok abstains_at_is_spec_abst
            after_kills_composes_release_cand contested_release_unbound_gen_is_release_cand
            seal_top_is_resolve_top_and_ok lone_survivor_binding_never_equivocates
            time_leaves_are_monotone lock_eval_monotone_in_time_all lock_eval_monotone_in_time_any
            select_evidence_is_retention_rule_1 select_evidence_is_retention_rule_2
            select_evidence_is_retention_rule_3 select_evidence_is_retention_rule_4
            lone_choice_is_lone_local release_outcome_chooses seal_names_only_the_exact_binding
            status_evidence_is_of_what_it_names_1
            status_evidence_is_of_what_it_names_2
            seal_entry_never_overrides_a_seal_field verify_seal_counts_exactly_the_validly_signed
            lock_eval_monotone_induction_step classify_entry_needs_every_check
            status_reported_votes_2 status_reported_binding_vote_1
            status_reported_candidate_1_votes_2 status_reported_candidate_1_binding_vote_1
            status_reported_candidates_2_vote_1 status_reported_candidates_2_binding
            hex_quad_is_four_hex_digits surrogate_pair_is_utf16 plain_run_end_stops_at_an_ascii_byte
            collect_votes_is_every_step_in_order ballot_needs_membership_and_no_conviction
            group_votes_groups_eligible_votes_by_signer seal_verdict_needs_a_quorum
            verify_seal_composition_1 verify_seal_composition_2 verify_seal_composition_3
            verify_seal_composition_4 verify_seal_composition_5 verify_seal_composition_6
            verify_seal_composition_7 verify_seal_composition_8
            valid_signers_counts_exactly_for_fewer_signers
            json_number_end_stays_in_bounds json_escape_never_panics_or_splits_a_character
            json_string_body_ends_after_a_quote json_step_advances_and_keeps_the_invariant
            json_number_end_of_any_length json_escape_of_any_length json_string_body_of_any_length
            json_step_of_any_length json_drive_of_any_length
            votes_of_seal_whole_entries_0 votes_of_seal_whole_entries_1 votes_of_seal_whole_entries_2
            utf8_fact_holds_across_any_two_chars utf8_fact_holds_for_every_str_of_up_to_6_bytes
            tree_is_a_sink_with_0_open tree_is_a_sink_with_1_open tree_is_a_sink_with_2_open
            tree_is_a_sink_with_3_open seal_value_of_json_is_the_model_s
            fields_of_map_reads_a_seal fields_of_map_reads_a_short_seal fields_of_map_reads_an_entry
            fields_of_map_reads_a_short_entry fields_of_map_reads_an_override
            map_set_is_a_sorted_insert_0 map_set_is_a_sorted_insert_1 map_set_is_a_sorted_insert_2
            map_lookup_of_up_to_1024_members map_insert_of_up_to_32_members
            tree_any_depth_reads tree_any_depth_opens
            tree_any_depth_closes tree_any_depth_takes_a_scalar tree_any_depth_takes_a_string
            tree_number_takes_a_text_of_any_length
            parse_of_any_length)
stretch=(votes_of_seal_shapes_own_none votes_of_seal_shapes_own_w votes_of_seal_shapes_own_t
      votes_of_seal_shapes_own_wt votes_of_seal_shapes_own_s votes_of_seal_shapes_own_ws
      votes_of_seal_shapes_own_ts votes_of_seal_shapes_own_wts
      parse_no_panic_4 parse_unicode_escape_finds_bug_1)
case "${1:-}" in
    --completing) set -- "${completing[@]}" ;;
    --stretch) set -- "${stretch[@]}" ;;
    --all) set -- "${completing[@]}" "${stretch[@]}" ;;
    "") echo "usage: $0 [-t SECONDS] --completing | --stretch | --all | harness..." >&2; exit 2 ;;
esac
# Flags some harnesses need (docs/VERIFY_RUST.md section 2; mutants.py has the same table). CBMC's
# default of 16 object bits makes it run out of memory on these; with too few it says so and fails.
flags_for() {
    case "$1" in
        json_*_of_any_length) echo "-Z loop-contracts --cbmc-args --object-bits 8" ;;
        tree_is_a_sink_*|tree_number_*|map_set_*|parse_of_any_length) echo "--cbmc-args --object-bits 12 --max-field-sensitivity-array-size 4096" ;;
        tree_any_depth_*) echo "--cbmc-args --object-bits 12 --max-field-sensitivity-array-size 4096" ;;
        votes_of_seal_whole_*) echo "--cbmc-args --object-bits 12 --max-field-sensitivity-array-size 4096" ;;
    esac
}
mkdir -p kani-logs
status=0
for h in "$@"; do
    log="kani-logs/$h.log"
    start=$(date +%s)
    # shellcheck disable=SC2046  # the flags are words
    timeout "$limit" cargo kani --harness "kani_proofs::$h" --exact $(flags_for "$h") >"$log" 2>&1
    code=$?
    secs=$(( $(date +%s) - start ))
    if [ $code -eq 124 ]; then
        verdict="TIMEOUT (> ${limit} s)"
        # Only a harness that is expected to complete turns a timeout into a failure.
        case " ${completing[*]} " in *" $h "*) status=1 ;; esac
    elif grep -qE "^Out of memory|r[au]n out of memory" "$log"; then
        # CBMC ran out of memory ("CBMC failed with status 6"): no verdict on the property.
        verdict="OUT OF MEMORY (no verdict)"
        case " ${completing[*]} " in *" $h "*) status=1 ;; esac
    elif grep -q "VERIFICATION:- SUCCESSFUL" "$log"; then
        verdict="SUCCESSFUL"
    elif grep -q "VERIFICATION:- FAILED" "$log"; then
        verdict="FAILED"
        [ "$h" = parse_unicode_escape_finds_bug_1 ] || status=1
    else
        verdict="ERROR (exit $code, see $log)"
        status=1
    fi
    echo "kani $h: $verdict in ${secs} s"
done
exit $status
