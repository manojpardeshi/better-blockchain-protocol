#!/usr/bin/env python3
"""Mutation testing of the verification harness: is the bounded refinement check able to
catch real bugs in the witness?

    python3 rust/sigil-witness/proofs/mutants.py [--work DIR] [names...]

For each mutant, copies rust/ to a scratch directory, applies one source edit to
sigil-witness/src (the original tree is never touched), and runs one test of the copied proofs
crate against it: tests/refinement_bfs.rs (reduced alphabet) unless the mutant names another. A mutant is
"killed" when the run fails, and the first violation message is reported. Exit status 1 if
any mutant survives.

A test named `kani:HARNESS` is a Kani harness: killed only when Kani reports a failed check (running
out of memory is not a kill). These need cargo-kani and minutes each, so they run only when named or
with --kani.
"""

import argparse
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RUST = os.path.normpath(os.path.join(HERE, "..", ".."))

# name -> (file under sigil-witness/src, old, new, what it breaks)
MUTANTS = {
    "release-any-proof": (
        "witness.rs",
        "if proves_dead(&header, &tid, proof, &registry, self.batch_verify) {",
        "if true || proves_dead(&header, &tid, proof, &registry, self.batch_verify) {",
        "RELEASE accepts any death proof (TLA+ mutant AnyProof)",
    ),
    "proof-any-constellation": (
        "proofs.rs",
        '                    && str_is(seal, "constellation", home)\n',
        "",
        "seal-kind death proofs from any constellation (TLA+ mutant AnyConstellationProof)",
    ),
    "votes-proof-any-constellation": (
        "proofs.rs",
        '                    && other_tid(v)\n                    && str_is(v, "constellation", home))',
        "                    && other_tid(v))",
        "votes-kind death proofs from any constellation",
    ),
    "proof-same-tid": (
        "proofs.rs",
        "            .is_some_and(|t| t != tid)\n    };\n    match proof.get(\"kind\")",
        "            .is_some_and(|t| t == t)\n    };\n    match proof.get(\"kind\")",
        "death proofs may consist of votes FOR the bound transition",
    ),
    "jump-while-bound": (
        "witness.rs",
        "            if rec.tid.is_some() {\n                return rejected(\"bound at an earlier generation; release it first\");",
        "            if false {\n                return rejected(\"bound at an earlier generation; release it first\");",
        "SPEND jumps generations while bound (re-binds without RELEASE)",
    ),
    "stale-accepted": (
        "witness.rs",
        "        if gen < rec.gen {\n            return rejected(\"stale generation\");",
        "        if gen + 1 < rec.gen {\n            return rejected(\"stale generation\");",
        "SPEND accepts the generation just below the record's",
    ),
    # Equivalent mutant: the slow-path Conflict branch is unreachable (the fast path answers
    # Conflict whenever a record exists at the request's generation with another tid; every
    # other way into the slow path rejects first or arrives unbound). Expected to survive.
    "conflict-revotes": (
        "witness.rs",
        "        if rec.tid.as_deref() != Some(tid.as_str()) {\n            return Err(Error::Conflict(rec.vote.clone()));\n        }",
        "        if rec.tid.as_deref() != Some(tid.as_str()) {\n            rec.tid = Some(tid.clone());\n            rec.vote = None;\n        }",
        "slow path re-binds instead of answering Conflict (only reachable when the fast path is skipped)",
    ),
    "fastpath-wrong-vote": (
        "witness.rs",
        "                    (Some(_), Some(v)) => return Ok(v.clone()),",
        "                    (Some(_), Some(_)) => return Ok(fresh),",
        "a repeated request gets a freshly signed vote instead of the stored one",
    ),
    "expiry-ignored": (
        "witness.rs",
        "            if needs_seal && !late_ok {",
        "            if false && needs_seal && !late_ok {",
        "binds on an expired authorisation (SPEC 5.1)",
    ),
    "late-bind-no-evidence": (
        "witness.rs",
        "        let late_ok =\n            (needs_seal || holds_cert) && self.sealed_for(req, &cid, version, sigil, gen, &tid);",
        "        let late_ok = needs_seal;",
        "binds on an expired authorisation without a seal (SPEC 5.1 step 4a); a transcription (MODEL) mismatch: the TLA+ Spend has no expiry",
    ),
    "late-bind-seal-ignored": (
        "witness.rs",
        "            if needs_seal && !late_ok {",
        "            if needs_seal {",
        "never binds on an expired authorisation, seal or not (the old rule: the repair of a short seal is lost)",
    ),
    "release-keeps-vote": (
        "witness.rs",
        "            rec.vote = None;\n            rec.abstain = false;",
        "            rec.abstain = false;",
        "RELEASE forgets to clear the stored vote",
    ),
    "home-ignored": (
        "witness.rs",
        "        if req.get(\"home\").and_then(Json::as_str) != Some(cid.as_str()) {",
        "        if req.get(\"home\").and_then(Json::as_str).is_none() {",
        "votes on sigils homed at other constellations",
    ),
    "f1-report-omits-votes": (
        "witness.rs",
        '                ("votes", Json::Arr(r.votes.clone())),',
        '                ("votes", Json::Arr(r.votes.iter().skip(1).cloned().collect())),',
        "F1: STATUS leaves out the oldest vote of a record",
        "wallet_assumptions",
    ),
    "f2-evidence-of-another": (
        "witness.rs",
        "wanted.iter().position(|(wg, wt)| *wg == g && *wt == t)",
        "wanted.iter().position(|_| true)",
        "F2: STATUS attaches the authorisation of whatever bind it reads first",
        "wallet_assumptions",
    ),
    "f3-evidence-missing": (
        "witness.rs",
        '.filter(|e| e.get("kind").and_then(Json::as_str) == Some("bind"))\n        .filter_map(',
        '.filter(|e| e.get("kind").and_then(Json::as_str) == Some("bind"))\n        .take(1)\n        .filter_map(',
        "F3: STATUS reads only the first bind of the log, so later bindings lack evidence",
        "wallet_assumptions",
    ),
    "f4-silent-when-released": (
        "witness.rs",
        "        if st.member.is_none() {\n            return (Err(",
        "        if st.member.is_none()\n            || sigil.as_str().is_some_and(|s| st.records.get(s).is_some_and(|r| r.tid.is_none()))\n        {\n            return (Err(",
        "F4: an active member does not answer STATUS for a released sigil",
        "wallet_assumptions",
    ),
    "unbound-report": (
        "witness.rs",
        '                ("tid", r.tid.clone().into()),',
        '                ("tid", r.tid.clone().or_else(|| r.votes.last().and_then(|v| v.get("tid").and_then(Json::as_str).map(str::to_string))).into()),',
        "a released record still reports the old transition, at a generation where it never bound it",
        "wallet_assumptions",
    ),
    # the late-bind guard (tests/late_bind_guard.rs)
    "late-bind-any-tid": (
        "witness.rs",
        '        && seal.get("tid").and_then(Json::as_str) == Some(tid)\n}',
        "}",
        "a seal of another transition lets an expired authorisation bind",
        "late_bind_guard",
    ),
    # one per new Kani harness group (docs/VERIFY_RUST.md section 2)
    "seal-entry-overrides": (
        "proofs.rs",
        "    if entry.count() != 3\n",
        "    if entry.count() < 3\n",
        "a seal entry with extra keys overrides the seal's own fields",
        "kani:seal_entry_never_overrides_a_seal_field",
    ),
    "tally-counts-without-a-valid-vote": (
        "proofs.rs",
        "                .any(|v| prepare(v).is_some_and(&verify_one))",
        "                .all(|v| prepare(v).is_some_and(&verify_one))",
        "verify_seal counts a member none of whose signatures verify",
        "kani:verify_seal_counts_exactly_the_validly_signed",
    ),
    "before-leaf-not-monotone": (
        "locks.rs",
        "        Node::Before(t) => time_before(now, t),",
        "        Node::Before(t) => !time_after(now, t),",
        "a `before` lock fails when the clock is ignored",
        "kani:lock_eval_monotone_induction_step",
    ),
    "vote-of-another-sigil-is-evidence": (
        "witness.rs",
        "(e.signer_accepted() && e.names_this_sigil_here() && e.vote_verifies())",
        "(e.signer_accepted() && e.vote_verifies())",
        "a handover counts a vote for another sigil or constellation",
        "kani:classify_entry_needs_every_check",
    ),
    "status-lists-twice": (
        "witness.rs",
        "        if !wanted.contains(&(g, t)) {",
        "        if true {",
        "STATUS reports a transition twice",
        "kani:status_reported_candidate_1_votes_2",
    ),
    "hex-digits-base-ten": (
        "json.rs",
        "n = n * 16 + d,",
        "n = n * 10 + d,",
        "\\uXXXX escapes decode to the wrong character",
        "kani:hex_quad_is_four_hex_digits",
    ),
    "surrogate-shift": (
        "json.rs",
        "<< 10) + (lo - 0xdc00)",
        "<< 9) + (lo - 0xdc00)",
        "surrogate pairs decode to the wrong character",
        "kani:surrogate_pair_is_utf16",
    ),
    "run-swallows-control-bytes": (
        "json.rs",
        " && s[i] >= 0x20 {",
        " {",
        "control characters accepted unescaped in strings",
        "kani:plain_run_end_stops_at_an_ascii_byte",
    ),
    "collect-skips-refused-entry": (
        "proofs.rs",
        "        push(step(e)?);",
        "        if let Some(v) = step(e) {\n            push(v);\n        }",
        "votes_of_seal passes over an entry it should refuse the seal for",
        "kani:collect_votes_is_every_step_in_order",
    ),
    "convicted-signer-eligible": (
        "proofs.rs",
        "            if member(pk) && !convicted(pk) {",
        "            if member(pk) {",
        "the vote of a convicted member counts",
        "kani:ballot_needs_membership_and_no_conviction",
    ),
    "inconsistent-vote-passed-over": (
        "proofs.rs",
        "            Ballot::Inconsistent => return false,",
        "            Ballot::Inconsistent => {}",
        "a set with a vote of another charter version is tallied anyway",
        "kani:group_votes_groups_eligible_votes_by_signer",
    ),
    "quorum-one-short": (
        "proofs.rs",
        "counted >= quorum(members))",
        "counted >= quorum(members) - 1)",
        "a seal one signature short of a quorum verifies",
        "kani:seal_verdict_needs_a_quorum",
    ),
    "tally-counts-unverified": (
        "proofs.rs",
        "        if ok\n",
        "        if true\n",
        "a member counts whatever its signature",
        "kani:verify_seal_composition_1",
    ),
    "number-skips-past-the-point": (
        "json.rs",
        "        let end = digits_end(s, i + 1);",
        "        let end = digits_end(s, i + 2);",
        "the number scanner steps over the byte after '.'",
        "kani:json_number_end_stays_in_bounds",
    ),
    "bug1-str-slice-in-hex4": (
        "json.rs",
        "hex_quad(&s[i..i + 4])",
        "hex_quad(src[i..i + 4].as_bytes())",
        "bug 1 put back: the \\u digits are sliced out of the str, which panics inside a character",
        "kani:json_escape_never_panics_or_splits_a_character",
    ),
    "string-ends-past-the-quote": (
        "json.rs",
        "Some(b'\"') => return Ok(i + 1),",
        "Some(b'\"') => return Ok(i + 2),",
        "the string scanner takes the byte after the closing quote",
        "kani:json_string_body_ends_after_a_quote",
    ),
    "one-level-too-deep": (
        "json.rs",
        "            if out.depth() > max_depth {",
        "            if out.depth() > max_depth + 1 {",
        "the parser opens one container more than the limit",
        "kani:json_step_advances_and_keeps_the_invariant",
    ),
    "exponent-without-digits": (
        "json.rs",
        "        if end == i + 1 + sign {",
        "        if end == 0 {",
        "the number scanner accepts an exponent with no digits",
        "kani:json_number_end_of_any_length",
    ),
    "hex4-length-check-short": (
        "json.rs",
        "if i + 4 > s.len() {",
        "if i + 3 > s.len() {",
        "the length check before the \\u digits is one byte short",
        "kani:json_escape_of_any_length",
    ),
    "byte-skipped-after-an-escape": (
        "json.rs",
        "                out.escaped(c);\n                i = end;",
        "                out.escaped(c);\n                i = end + 1;",
        "the string scanner drops the byte after an escape, which may be inside a character",
        "kani:json_string_body_of_any_length",
    ),
    "literal-takes-one-more": (
        "json.rs",
        "return Ok(Some((i + word.len(), Expect::AfterValue)));",
        "return Ok(Some((i + word.len() + 1, Expect::AfterValue)));",
        "null, true and false take the byte after them, which may be past the input",
        "kani:json_step_of_any_length",
    ),
    "loop-overshoots": (
        "json.rs",
        "        (i, expect) = next;",
        "        (i, expect) = (next.0 + 1, next.1);",
        "the parser loop goes on one byte after where the step ended",
        "kani:json_drive_of_any_length",
    ),
    "seal-without-a-list-is-empty": (
        "proofs.rs",
        'let entries = V::list(s, "votes")?;',
        'let entries = V::list(s, "votes").unwrap_or(&[]);',
        "a seal with no list of votes reads as a seal of no votes",
        "kani:votes_of_seal_whole_entries_0",
    ),
    "seal-vote-ignores-the-entry": (
        "proofs.rs",
        "|e| Some(V::of(seal_entry_vote(&common, e.object()?)?)),",
        "|e| e.object().map(|_| V::of(common.clone())),",
        "any object is read as a vote of the seal's fields alone",
        "kani:votes_of_seal_whole_entries_1",
    ),
    "seal-reads-one-entry": (
        "proofs.rs",
        "        entries,\n        |e| Some(V::of(",
        "        &entries[..entries.len().min(1)],\n        |e| Some(V::of(",
        "only the first entry of a seal is read",
        "kani:votes_of_seal_whole_entries_2",
    ),
    "utf8-fact-too-strong-chars": (
        "../proofs/src/kani_proofs.rs",
        "!(i > 0 && i < s.len() && s[i - 1] < 0x80) || s[i] & 0xc0 != 0x80",
        "!(i > 0 && i < s.len() && s[i - 1] < 0xe0) || s[i] & 0xc0 != 0x80",
        "the UTF-8 fact the parser proofs assume, claimed after lead bytes too",
        "kani:utf8_fact_holds_across_any_two_chars",
    ),
    "utf8-fact-too-strong-str": (
        "../proofs/src/kani_proofs.rs",
        "!(i > 0 && i < s.len() && s[i - 1] < 0x80) || s[i] & 0xc0 != 0x80",
        "!(i > 0 && i < s.len() && s[i - 1] < 0xe0) || s[i] & 0xc0 != 0x80",
        "the same, against from_utf8",
        "kani:utf8_fact_holds_for_every_str_of_up_to_6_bytes",
    ),
    "seal-value-of-drops-the-object": (
        "proofs.rs",
        "        Json::Obj(object)\n",
        "        Json::Obj({\n            drop(object);\n            Map::new()\n        })\n",
        "SealValue::of for Json loses the members",
        "kani:seal_value_of_json_is_the_model_s",
    ),
    "map-count-capped-seal": (
        "proofs.rs",
        "        self.len()\n    }\n    fn set",
        "        self.len().min(1)\n    }\n    fn set",
        "an object counts at most one member",
        "kani:fields_of_map_reads_a_seal",
    ),
    "map-count-capped-short-seal": (
        "proofs.rs",
        "        self.len()\n    }\n    fn set",
        "        self.len().min(1)\n    }\n    fn set",
        "an object counts at most one member",
        "kani:fields_of_map_reads_a_short_seal",
    ),
    "map-count-capped-entry": (
        "proofs.rs",
        "        self.len()\n    }\n    fn set",
        "        self.len().min(1)\n    }\n    fn set",
        "an object counts at most one member",
        "kani:fields_of_map_reads_an_entry",
    ),
    "map-count-capped-short-entry": (
        "proofs.rs",
        "        self.len()\n    }\n    fn set",
        "        self.len().min(1)\n    }\n    fn set",
        "an object counts at most one member",
        "kani:fields_of_map_reads_a_short_entry",
    ),
    "map-count-capped-override": (
        "proofs.rs",
        "        self.len()\n    }\n    fn set",
        "        self.len().min(1)\n    }\n    fn set",
        "an object counts at most one member",
        "kani:fields_of_map_reads_an_override",
    ),
    "map-insert-drops-the-member-0": (
        "json.rs",
        "            members.insert(i, (k, v));\n",
        "            let _ = (i, k, v);\n",
        "inserting a new key keeps nothing",
        "kani:map_set_is_a_sorted_insert_0",
    ),
    "map-insert-drops-the-member-1": (
        "json.rs",
        "            members.insert(i, (k, v));\n",
        "            let _ = (i, k, v);\n",
        "inserting a new key keeps nothing",
        "kani:map_set_is_a_sorted_insert_1",
    ),
    "map-insert-drops-the-member-2": (
        "json.rs",
        "            members.insert(i, (k, v));\n",
        "            let _ = (i, k, v);\n",
        "inserting a new key keeps nothing",
        "kani:map_set_is_a_sorted_insert_2",
    ),
    "tree-array-opens-as-object-0": (
        "json.rs",
        "        } else {\n            Frame::Arr(Vec::new())\n        });",
        "        } else {\n            Frame::Obj(Vec::new(), String::new())\n        });",
        "the sink of parse takes an array for an object",
        "kani:tree_is_a_sink_with_0_open",
    ),
    "tree-array-opens-as-object-1": (
        "json.rs",
        "        } else {\n            Frame::Arr(Vec::new())\n        });",
        "        } else {\n            Frame::Obj(Vec::new(), String::new())\n        });",
        "the sink of parse takes an array for an object",
        "kani:tree_is_a_sink_with_1_open",
    ),
    "tree-array-opens-as-object-2": (
        "json.rs",
        "        } else {\n            Frame::Arr(Vec::new())\n        });",
        "        } else {\n            Frame::Obj(Vec::new(), String::new())\n        });",
        "the sink of parse takes an array for an object",
        "kani:tree_is_a_sink_with_2_open",
    ),
    "tree-array-opens-as-object-3": (
        "json.rs",
        "        } else {\n            Frame::Arr(Vec::new())\n        });",
        "        } else {\n            Frame::Obj(Vec::new(), String::new())\n        });",
        "the sink of parse takes an array for an object",
        "kani:tree_is_a_sink_with_3_open",
    ),
    "map-lookup-reads-the-member-before": (
        "json.rs",
        'position(members, cmp).ok().map(|i| &members[i].1)',
        'position(members, cmp).ok().map(|i| &members[i.saturating_sub(1)].1)',
        "a lookup answers with the member before the key's",
        "kani:map_lookup_of_up_to_1024_members",
    ),
    "map-new-member-goes-last": (
        "json.rs",
        'members.insert(i, (k, v));',
        'members.push((k, v));',
        "a new member goes at the end, not at its place",
        "kani:map_insert_of_up_to_32_members",
    ),
    "tree-kind-read-from-too-low": (
        "json.rs",
        'matches!(self.open.last(), Some(Frame::Obj(..)))',
        'matches!(\n            self.open.get(self.open.len().wrapping_sub(1).min(3)),\n            Some(Frame::Obj(..))\n        )',
        "past four open containers the kind of the fourth is reported",
        "kani:tree_any_depth_reads",
    ),
    "tree-open-stops-at-eight": (
        "json.rs",
        '        self.open.push(if object {',
        '        if self.open.len() >= 8 {\n            return;\n        }\n        self.open.push(if object {',
        "no ninth container is opened",
        "kani:tree_any_depth_opens",
    ),
    "tree-close-drops-to-four": (
        "json.rs",
        '        match self.open.pop() {\n            Some(Frame::Arr(a)) => self.value(Json::Arr(a)),',
        '        if self.open.len() > 8 {\n            self.open.truncate(4);\n        }\n        match self.open.pop() {\n            Some(Frame::Arr(a)) => self.value(Json::Arr(a)),',
        "closing deep inside drops containers",
        "kani:tree_any_depth_closes",
    ),
    "tree-deep-scalar-closes": (
        "json.rs",
        '        self.value(v.into());',
        '        self.value(v.into());\n        if self.open.len() > 8 {\n            self.open.pop();\n        }',
        "a literal deep inside closes a container",
        "kani:tree_any_depth_takes_a_scalar",
    ),
    "tree-deep-key-closes": (
        "json.rs",
        '    fn escaped(&mut self, c: char) {\n',
        '    fn escaped(&mut self, c: char) {\n        if self.open.len() > 8 {\n            self.open.pop();\n        }\n',
        "an escape deep inside closes a container",
        "kani:tree_any_depth_takes_a_string",
    ),
    "integer-out-of-range-panics": (
        "json.rs",
        'let n = text.parse::<i128>().map_err(|_| "integer out of range")?;',
        'let n = text.parse::<i128>().unwrap();',
        "an integer past i128 panics",
        "kani:tree_number_takes_a_text_of_any_length",
    ),
    "error-position-underflows": (
        "json.rs",
        'drive(text, max_depth, &mut tree).map_err(|e| error(e.what, e.at))?;',
        'drive(text, max_depth, &mut tree).map_err(|e| error(e.what, e.at - 1))?;',
        "a failure at the first byte panics",
        "kani:parse_of_any_length",
    ),
    "string-opens-a-container": (
        "json.rs",
        '                out.escaped(c);\n',
        '                out.escaped(c);\n                out.open(false);\n',
        "an escape opens a container, which the model of the string scanner rules out",
        "kani:json_string_body_of_any_length",
    ),
}


EQUIVALENT = {"conflict-revotes"}


def kani_flags(harness):
    """The flags kani.sh gives some harnesses (flags_for there)."""
    if harness.startswith("json_") and harness.endswith("_of_any_length"):
        return ["-Z", "loop-contracts", "--cbmc-args", "--object-bits", "8"]
    if harness.startswith("tree_any_depth_"):
        return ["--cbmc-args", "--object-bits", "12", "--max-field-sensitivity-array-size", "4096"]
    if harness.startswith(("tree_is_a_sink_", "tree_number_", "map_set_", "parse_of_")):
        return ["--cbmc-args", "--object-bits", "12", "--max-field-sensitivity-array-size", "4096"]
    if harness.startswith("votes_of_seal_whole_"):
        return ["--cbmc-args", "--object-bits", "12", "--max-field-sensitivity-array-size", "4096"]
    return []


def run(name, work, target_dir, no_model=False):
    path, old, new, what, *test = MUTANTS[name]
    dst = os.path.join(work, name)
    if os.path.exists(dst):
        shutil.rmtree(dst)
    shutil.copytree(RUST, dst, ignore=shutil.ignore_patterns("target", "corpus", "artifacts", "logs", "coverage"))
    f = os.path.join(dst, "sigil-witness", "src", path)
    src = open(f).read()
    if src.count(old) != 1:
        return name, "NOT-APPLIED", f"pattern found {src.count(old)} times", 0.0
    open(f, "w").write(src.replace(old, new))
    t = time.time()
    kani = test[0].removeprefix("kani:") if test and test[0].startswith("kani:") else None
    command = (
        ["cargo", "kani", "--harness", f"kani_proofs::{kani}", "--exact", *kani_flags(kani)]
        if kani
        else ["cargo", "test", "--release", "--test", test[0] if test else "refinement_bfs", "--", "--nocapture"]
    )
    p = subprocess.run(
        command,
        cwd=os.path.join(dst, "sigil-witness", "proofs"),
        env=dict(os.environ, CARGO_TARGET_DIR=target_dir, **({"SIGIL_NO_MODEL": "1"} if no_model else {})),
        capture_output=True, text=True,
    )
    dt = time.time() - t
    out = p.stdout + p.stderr
    msg = next((l.strip() for l in out.splitlines()
                if any(k in l for k in ("SAFETY:", "REFINEMENT:", "MODEL:", "LIVENESS:", "F1:", "F2:", "F3:", "F4:",
                                        "UNBOUND:", "bound late on", "assertion"))), "")
    if "error[" in out:
        return name, "BUILD-ERROR", next(l for l in out.splitlines() if "error[" in l), dt
    if kani:
        lines = out.splitlines()
        failed = next((i for i, l in enumerate(lines) if "Status: FAILURE" in l), None)
        if failed is None:
            status = "SURVIVED" if "VERIFICATION:- SUCCESSFUL" in out else "NO-VERDICT"
            return name, status, what, dt
        return name, "killed", " ".join(l.strip() for l in lines[failed + 1:failed + 3])[:220], dt
    return name, "killed" if p.returncode != 0 else "SURVIVED", msg[:220] or what, dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default=os.environ.get("TMPDIR", "/tmp") + "/sigil-mutants")
    ap.add_argument("--no-model", action="store_true", help="turn the transcription checks off (SIGIL_NO_MODEL=1)")
    ap.add_argument("--kani", action="store_true", help="also run the mutants that a Kani harness kills")
    ap.add_argument("names", nargs="*")
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    target_dir = os.path.join(args.work, "target")
    survived = 0
    default = [n for n, m in MUTANTS.items() if args.kani or not m[-1].startswith("kani:")]
    for name in args.names or default:
        name, status, msg, dt = run(name, args.work, target_dir, args.no_model)
        survived += status != "killed" and name not in EQUIVALENT
        print(f"{name:32} {status:12} {dt:6.1f}s  {MUTANTS[name][3]}\n{'':32} -> {msg}", flush=True)
    sys.exit(1 if survived else 0)


if __name__ == "__main__":
    main()
