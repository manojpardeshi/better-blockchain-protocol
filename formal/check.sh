#!/usr/bin/env bash
# Machine-check the Sigil witness protocol.
#
#   formal/check.sh                 run the TLAPS proof + every default config
#   formal/check.sh MC.cfg ...      run only the given TLC configs (no TLAPS)
#   SIGIL_SKIP_TLAPS=1 formal/check.sh      skip the TLAPS proof
#   SIGIL_TLC_EXTRA="MC_proofs.cfg" formal/check.sh   add slow opt-in configs
#     (late bind: MC_lrot_forge.cfg MC_lrot_promote.cfg MC_lrot_witness_revived.cfg
#      MC_lrotp_2t.cfg)
#   SIGIL_ROT_PROOF=1 formal/check.sh       only the rotation proof and its TLC instances
#   SIGIL_SUCC_PROOF=1 formal/check.sh      only the succession proof and its TLC instances
#   SIGIL_WALLET_PROOF=1 formal/check.sh    only the wallet-guard proof and its TLC instances
#   SIGIL_LATE_PROOF=1 formal/check.sh      only the late-bind-under-rotation proofs and their TLC instances
#   SIGIL_CERT_CHECK=1 formal/check.sh      only the further release-certificate TLC instances (no proof)
#   SIGIL_CERT_PROOF=1 formal/check.sh      only the one-seal-per-sigil proof with certificates and its TLC instances
# The default run and the six opt-in modes share no proof and no TLC config: CI runs each in its own job
# (formal, rotation-proof, succession-proof, wallet-proof, late-bind-proof, certificate-check,
# certificate-proof), and all seven together are the whole check. Every run ends with the time each step took, longest first.
#
# Two tools:
#   * TLAPS (tlapm) machine-checks formal/SigilProofs.tla: an UNBOUNDED proof
#     of the SPEC Section 8 safety theorem and both lemmas (Spec => []Safety)
#     for arbitrary numbers of witnesses, sigils, transitions, generations and
#     constellations. This is the real safety result. SigilRotProofs.tla
#     (SIGIL_ROT_PROOF=1) proves it under charter rotation, and
#     SigilSuccProofs.tla (SIGIL_SUCC_PROOF=1) under rotation and constellation
#     succession (dead-man takeover, SPEC 5.5). SigilWalletProofs.tla
#     (SIGIL_WALLET_PROOF=1) proves, for arbitrary n and f, the wallet guard of
#     SPEC 4 rules 3a/3b (GuardSound, GuardNoLive, UnpledgeSound).
#     SigilLateRotProofs.tla (SIGIL_LATE_PROOF=1, about a minute) proves the late
#     bind of SPEC 5.1 step 4a under rotation and succession on top of
#     SigilSuccProofs.tla, whose own obligations only SIGIL_SUCC_PROOF=1 checks.
#     SigilLateRotAll.tla (SIGIL_LATE_PROOF=1, under ten minutes) proves, for every
#     number of versions, that a pledge released by expiry is never sealed by
#     any version (under the guards its header lists).
#     SigilCertVeto.tla (SIGIL_LATE_PROOF=1, seconds) proves, for every size, that a release certificate
#     stored by every honest member and standby of its version is never followed by a seal (the veto).
#     SigilCertHistory.tla (same mode, seconds) proves, for every size, that such a certificate never names a
#     transition that any version sealed, given that nobody signs for a binding its log ever held.
#     SigilCertSafety{,Votes,Handover,Proofs}.tla (SIGIL_CERT_PROOF=1, about 20 minutes) prove, for every size and number of versions, one seal per
#     sigil for the succession machine with release certificates and the three rules of SPEC 5.8 (history,
#     frozen statements, certificate versions); what it leaves out is listed in its header.
#   * TLC exhaustively checks the bounded models (the original witness model,
#     the proof's own non-vacuity instance, charter rotation, owner-signed
#     expiry, deep confirmation and the wallet state machine) on small
#     instances, with mutation tests.
#
# Module per config:
#   MC_late*   -> MC_late.tla (SigilLate: late bind on a seal, SPEC 5.1 step 4a)
#   MC_lrotp_witness* -> MC_lrotpw.tla   MC_lrotp* -> MC_lrotp.tla
#              (SigilLateRotAll: the proved restricted machine, three versions)
#   MC_lrotc*  -> MC_lrotc.tla (certificates with a holder that follows no release rule)
#   MC_lrotd*  -> MC_lrotd.tla (certificates with late adopters, three versions, partial or late store)
#   MC_lrote*  -> MC_lrote.tla   MC_lrotf* -> MC_lrotf.tla (old daemons)   MC_lrotg* -> MC_lrotg.tla (stuck coin)
#   MC_lrotm*  -> MC_lrotm.tla (a dead two-input transition)   MC_lrote_big.cfg is opt-in (SIGIL_TLC_EXTRA)
#   MC_certsafe* -> MC_certsafe.tla (SigilCertSafety, needs TLAPS libs)
#   MC_certh*  -> MC_certh.tla (SigilCertHistory: the signers' history rule)
#   MC_lroth*  -> MC_lroth.tla (a certificate of a later version than an adopter's; SigilCertBlock.tla)
#   MC_certh_block* -> MC_certh_block.tla (SigilCertBlock on two ids)
#   MC_lrot*   -> SigilLateRot.tla (the late bind with rotation and succession)
#   MC_multi*  -> MC_multi.tla      MC_proofs* -> MC_proofs.tla (needs TLAPS libs)
#   MC_rot*    -> MC_rot.tla        MC_expiry* -> SigilExpiry.tla
#   MC_deep*   -> SigilDeep.tla     MC_wallet* -> MC_wallet.tla (SigilWallet)
#   MC_walletp* -> MC_walletp.tla (SigilWalletProofs, needs TLAPS libs)
#   MC_walletrot* -> MC_walletrot.tla (SigilWalletRot: a stale view across a rotation)
#   MC_rotp_witness* -> MC_rotpw.tla   MC_rotp* -> MC_rotp.tla (SigilRotProofs)
#   MC_ckpt*   -> MC_ckpt.tla (compaction on SigilRotProofs, three versions)
#   MC_succ_witness* -> MC_succw.tla   MC_succ_c* -> MC_succ3.tla
#   MC_succ*   -> MC_succ.tla (SigilSuccProofs)
#   everything else -> MC.tla
#
# Configs named *mutant* or *witness* are EXPECTED to report an invariant
# violation; all others must pass. Exit status is non-zero if any expectation
# is unmet. Downloads tla2tools.jar and (for the proof) tlapm, both pinned by
# SHA-256, into a cache directory; neither is committed. Requires java >= 11
# and curl. TLS is always verified (system CA bundle / CURL_CA_BUNDLE).
set -euo pipefail

# v1.7.4 is an immutable release. The v1.8.0 "release" is a rolling
# pre-release whose jar is rebuilt in place, so it cannot be pinned by hash.
TLA_VERSION="1.7.4"
TLA_SHA256="936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
TLA_URL="https://github.com/tlaplus/tlaplus/releases/download/v${TLA_VERSION}/tla2tools.jar"

# tlapm 1.6.0-pre, linux x86_64 (bundles Zenon, Z3 and Isabelle/TLA+). Upstream
# publishes it only as a rolling pre-release whose tarball is rebuilt in place
# (tlapm has no immutable 1.6 release), so this repo VENDORS one exact build as
# a release asset of its own and pins it by SHA-256. The vendored copy is the
# primary source; upstream is a fallback that only helps while it still serves
# the same bytes. Every candidate must match TLAPM_SHA256 or it is discarded, so
# nothing unverified ever runs, and if none matches the run FAILS (it never
# silently skips the proofs). This build was fetched from upstream on
# 2026-11-21 and is the one every proof was checked with; later upstream builds
# fail some obligations (docs/VERIFICATION.md §6). To re-vendor, follow §6:
# re-check every proof (SigilProofs, SigilRotProofs, SigilSuccProofs) and the
# MC_proofs*/MC_ckpt* configs with the new build, upload it as a new release
# asset, then update the tag/hash here and the cache keys in
# .github/workflows/test.yml.
TLAPM_VERSION="1.6.0-pre"
TLAPM_SHA256="99db29f119cb6f43ffed653b212ba2d005e5bf8e242c53468876cb0d08da6bcc"
TLAPM_ASSET="tlapm-${TLAPM_VERSION}-x86_64-linux-gnu.tar.gz"
TLAPM_VENDOR_TAG="tlapm-${TLAPM_VERSION}-${TLAPM_SHA256:0:12}"
TLAPM_URLS=(
    "https://github.com/manojpardeshi/better-blockchain-protocol/releases/download/${TLAPM_VENDOR_TAG}/${TLAPM_ASSET}"
    "https://github.com/tlaplus/tlapm/releases/download/${TLAPM_VERSION}/${TLAPM_ASSET}"
)

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CACHE="${TLA_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/sigil-tla}"
JAR="$CACHE/tla2tools-${TLA_VERSION}.jar"
TLAPM_DIR="$CACHE/tlapm-${TLAPM_VERSION}-${TLAPM_SHA256:0:12}"
TLAPM="$TLAPM_DIR/tlapm/bin/tlapm"
STDLIB="$TLAPM_DIR/tlapm/lib/tlapm/stdlib"

sha256() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
    else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

mkdir -p "$CACHE"
if [[ ! -f "$JAR" ]] || [[ "$(sha256 "$JAR")" != "$TLA_SHA256" ]]; then
    echo "Downloading tla2tools.jar v${TLA_VERSION} to $JAR"
    curl -fsSL --retry 3 -o "$JAR.part" "$TLA_URL"
    got="$(sha256 "$JAR.part")"
    if [[ "$got" != "$TLA_SHA256" ]]; then
        echo "SHA-256 mismatch for tla2tools.jar: got $got" >&2
        rm -f "$JAR.part"; exit 2
    fi
    mv "$JAR.part" "$JAR"
fi

status=0
timings=()      # "<seconds> <step>", printed longest first at the end
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# ----------------------------------------------------------------- TLAPS proof
ensure_tlapm() {
    [[ -x "$TLAPM" ]] && return 0
    local tgz="$CACHE/tlapm-${TLAPM_VERSION}-${TLAPM_SHA256:0:12}.tar.gz"
    local url got ok=0
    for url in "${TLAPM_URLS[@]}"; do
        echo "Downloading tlapm ${TLAPM_VERSION} from $url"
        rm -f "$tgz.part"
        if ! curl -fsSL --retry 3 -o "$tgz.part" "$url"; then
            echo "  download failed; trying the next source" >&2; continue
        fi
        got="$(sha256 "$tgz.part")"
        if [[ "$got" == "$TLAPM_SHA256" ]]; then ok=1; break; fi
        echo "  SHA-256 mismatch for tlapm: got $got, want $TLAPM_SHA256; discarded" >&2
    done
    if [[ "$ok" != 1 ]]; then
        echo "No source served the pinned tlapm build (SHA-256 $TLAPM_SHA256)" >&2
        rm -f "$tgz.part"; return 1
    fi
    mv "$tgz.part" "$tgz"
    mkdir -p "$TLAPM_DIR"
    tar -xzf "$tgz" -C "$TLAPM_DIR" || return 1
    [[ -x "$TLAPM" ]]
}

prove() {   # machine-check one TLAPS proof module
    local mod="$1" name="${1%.tla}"
    echo "=== TLAPS: $mod (unbounded proof) ==="
    start=$(date +%s)
    if (cd "$HERE" && "$TLAPM" -I "$STDLIB" --cache-dir "$WORK/tlapscache" \
            --strict "$mod") >"$WORK/tlaps-$name.log" 2>&1; then
        secs=$(( $(date +%s) - start ))
        grep -E 'obligations' "$WORK/tlaps-$name.log" || true
        echo ">>> $name: OK, all obligations proved (${secs}s)"
        timings+=("$secs TLAPS $name")
    else
        echo ">>> $name: FAIL - proof did not check" >&2
        tail -40 "$WORK/tlaps-$name.log" >&2
        status=1
    fi
}

# Only run the proofs when invoked with no explicit config list. The default run
# proves SigilProofs; the opt-in modes do not repeat it (the `formal` job checks
# it on every run). SIGIL_LATE_PROOF=1 proves SigilLateRotProofs and
# SigilLateRotAll with their TLC instances (their own CI job, so that neither it
# nor `formal` runs near its time limit). The rotation proof (SigilRotProofs.tla,
# ~3,500 obligations), the succession proof (SigilSuccProofs.tla, ~4,200
# obligations) and their TLC instances are long. Each SIGIL_*_PROOF=1 runs its
# proofs and instances instead of the default ones (CI runs each in its own job;
# several may be set together).
opt_in=0
for flag in "${SIGIL_ROT_PROOF:-0}" "${SIGIL_SUCC_PROOF:-0}" "${SIGIL_WALLET_PROOF:-0}" "${SIGIL_LATE_PROOF:-0}" "${SIGIL_CERT_CHECK:-0}" "${SIGIL_CERT_PROOF:-0}"; do
    if [[ "$flag" == "1" ]]; then opt_in=1; fi
done
if [[ $# -eq 0 && "${SIGIL_SKIP_TLAPS:-0}" != "1" ]]; then
    if [[ "$(uname -s)-$(uname -m)" == "Linux-x86_64" ]] && ensure_tlapm; then
        if [[ $opt_in == 0 ]]; then
            prove SigilProofs.tla
        fi
        if [[ "${SIGIL_LATE_PROOF:-0}" == "1" ]]; then
            prove SigilLateRotProofs.tla
            prove SigilLateRotAll.tla
            prove SigilCertVeto.tla
            prove SigilCertHistory.tla
            prove SigilCertBlock.tla
        fi
        if [[ "${SIGIL_ROT_PROOF:-0}" == "1" ]]; then
            prove SigilRotProofs.tla
        fi
        if [[ "${SIGIL_SUCC_PROOF:-0}" == "1" ]]; then
            prove SigilSuccProofs.tla
        fi
        if [[ "${SIGIL_WALLET_PROOF:-0}" == "1" ]]; then
            prove SigilWalletProofs.tla
        fi
        if [[ "${SIGIL_CERT_PROOF:-0}" == "1" ]]; then
            # one proof in four modules: tlapm checks a module's own obligations, and one module of all of
            # them runs out of a 16 GB machine
            prove SigilCertSafety.tla
            prove SigilCertSafetyVotes.tla
            prove SigilCertSafetyHandover.tla
            prove SigilCertSafetyProofs.tla
        fi
    elif [[ "$(uname -s)-$(uname -m)" == "Linux-x86_64" ]]; then
        # On the platform tlapm supports, a missing prover is a failure, never
        # a silent skip: a green run must mean the proofs were checked.
        echo ">>> TLAPS: FAIL - could not install tlapm (see above)" >&2
        status=1
    else
        echo ">>> TLAPS unavailable on this platform; skipping the proof" >&2
        echo "    (set SIGIL_SKIP_TLAPS=1 to silence, or run on Linux x86_64)" >&2
    fi
fi

# ----------------------------------------------------------------- TLC configs
if [[ $# -gt 0 ]]; then
    CONFIGS=("$@")
elif [[ $opt_in == 1 ]]; then
    CONFIGS=()
    if [[ "${SIGIL_ROT_PROOF:-0}" == "1" ]]; then
        # The rotation proof's TLC instances (slow; CI job rotation-proof).
        CONFIGS+=(MC_rotp.cfg MC_rotp_noown_mutant.cfg MC_rotp_resolve_mutant.cfg
                  MC_rotp_sibling_mutant.cfg MC_rotp_top_mutant.cfg MC_rotp_lone_mutant.cfg
                  MC_rotp_lone_sibling_mutant.cfg
                  MC_rotp_witness.cfg MC_rotp_witness_abstain.cfg MC_rotp_witness_crel.cfg
                  MC_rotp_witness_lone.cfg MC_rotp_witness_lonesurv.cfg
                  MC_rotp_witness_resolve.cfg MC_rotp_lone_notop_mutant.cfg
                  MC_rotp_lone_samegen_mutant.cfg MC_rotp_lone_noown_mutant.cfg
                  MC_rotp_witness_top.cfg)
    fi
    if [[ "${SIGIL_SUCC_PROOF:-0}" == "1" ]]; then
        # The succession proof's TLC instances (CI job succession-proof): the proved
        # spec on two small instances, one mutant per succession rule, and probes that
        # its interesting states are reachable. MC_succ.cfg (instance B, which does not
        # finish within the CI budget) is opt-in via SIGIL_TLC_EXTRA.
        CONFIGS+=(MC_succ_a.cfg MC_succ_c.cfg
                  MC_succ_a_nomirror_mutant.cfg MC_succ_a_nofence_mutant.cfg
                  MC_succ_a_quorum_mutant.cfg MC_succ_c_standby_mutant.cfg
                  MC_succ_witness_lone.cfg MC_succ_witness_contested.cfg MC_succ_witness_late.cfg
                  MC_succ_witness_seal.cfg MC_succ_witness_recovery.cfg
                  MC_succ_witness_top.cfg)
    fi
    if [[ "${SIGIL_WALLET_PROOF:-0}" == "1" ]]; then
        # The wallet-guard proof's TLC instances (CI job wallet-proof): the proved machine on n = 4 with the
        # guard theorems as properties of every guarded signing, with ADOPT, one mutant per guard clause, and
        # reachability probes.
        CONFIGS+=(MC_walletp.cfg MC_walletp_rot.cfg
                  MC_walletp_margin_mutant.cfg MC_walletp_silent_mutant.cfg
                  MC_walletp_released_mutant.cfg MC_walletp_counted_mutant.cfg
                  MC_walletp_late_byz_mutant.cfg MC_walletp_late_any_mutant.cfg
                  MC_walletp_witness.cfg MC_walletp_witness2.cfg)
    fi
    if [[ "${SIGIL_LATE_PROOF:-0}" == "1" ]]; then
        # The late bind under rotation and succession, and release certificates (CI job late-bind-proof):
        # SigilLateRot.tla, the proved SigilLateRotAll.tla on small instances, and MC_lrotc.tla, each with its
        # mutants and reachability probes.
        CONFIGS+=(MC_lrot.cfg MC_lrot_older.cfg MC_lrot_succ.cfg
                  MC_lrot_thin_mutant.cfg MC_lrot_noguard_mutant.cfg MC_lrot_anytid_mutant.cfg
                  MC_lrot_newer_mutant.cfg MC_lrot_stale_mutant.cfg
                  MC_lrot_witness_late.cfg MC_lrot_witness_rotation.cfg MC_lrot_witness_standby.cfg
                  MC_lrot_witness_release.cfg MC_lrot_witness_rival.cfg
                  MC_lrot_replay.cfg MC_lrot_mirror_mutant.cfg MC_lrot_mirror_thin_mutant.cfg
                  MC_lrot_witness_expired.cfg MC_lrot_witness_mirror.cfg
                  MC_lrotp.cfg MC_lrotp_succ.cfg MC_lrotp_standby_mutant.cfg MC_lrotp_gate_mutant.cfg
                  MC_lrotp_code.cfg MC_lrotp_code_mutant.cfg
                  MC_lrotp_forge_mutant.cfg MC_lrotp_witness_late_standby.cfg
                  MC_lrotp_cert.cfg MC_lrotp_cert_succ.cfg MC_lrotp_cert_strip_mutant.cfg MC_lrotp_cert_carry_mutant.cfg
                  MC_lrotp_witness_v2_after_release_in_v1.cfg MC_lrotp_witness_v1_after_release_in_v0.cfg
                  MC_lrotc.cfg MC_lrotc_succ.cfg MC_lrotc_3v.cfg MC_lrotc_honest.cfg MC_lrotc_forged.cfg
                  MC_lrotc_unstored_mutant.cfg MC_lrotc_somestore_mutant.cfg MC_lrotc_nostandbystore_mutant.cfg
                  MC_lrotc_live_mutant.cfg MC_lrotc_partial_mutant.cfg MC_lrotc_forged_mutant.cfg
                  MC_lrotc_noseal_mutant.cfg MC_lrotc_standbyquorum_mutant.cfg MC_lrotc_witness_voided.cfg
                  MC_lrotc_witness_late_store.cfg)
        # Certificates with a late adopter, three versions and a partial or late store (MC_lrotd.tla): the double-seal
        # traces and the focused machine hold; the rule before, the stopgap and one mutant per new clause are refuted.
        CONFIGS+=(MC_lrotd.cfg MC_lrotd_late_store.cfg MC_lrotd_partial.cfg
                  MC_lrotd_oldrule_mutant.cfg MC_lrotd_oldrule_late_store_mutant.cfg MC_lrotd_oldrule_partial_mutant.cfg
                  MC_lrotd_stopgap_mutant.cfg MC_lrotd_noveto_mutant.cfg MC_lrotd_nocarry_mutant.cfg
                  MC_lrotd_somefinal_mutant.cfg MC_lrotd_witness_attack.cfg MC_lrotd_witness_spent.cfg)
    fi
    if [[ "${SIGIL_CERT_CHECK:-0}" == "1" ]]; then
        # Release certificates, further instances (CI job certificate-check; slow, TLC only):
        #   MC_lrote  a multi-member middle version with late adopters AND a successor committee
        #   MC_lrotf  members on old daemons: up to f per version P1 and P2 hold, f + 1 break them
        #   MC_lrotg  the stuck coin, and signing again
        #   MC_lrotm  a dead two-input transition, members unable to verify its death proof, one old
        #             signer; MC_lrotm_anyhistory*_mutant sign as before (double spend).
        CONFIGS+=(MC_lrote.cfg MC_lrote_witness.cfg
                  MC_lrotf.cfg MC_lrotf_pre.cfg MC_lrotf_pre2.cfg MC_lrotf_old2_mutant.cfg MC_lrotf_pre2_mutant.cfg
                  MC_lrotf_witness.cfg
                  MC_lrotg.cfg MC_lrotg_witness.cfg
                  MC_lrotm.cfg MC_lrotm_nocert.cfg MC_lrotm_witness.cfg MC_lrotm_witness_spend.cfg
                  MC_lrotm_blind.cfg MC_lrotm_blind_standby.cfg MC_lrotm_old.cfg
                  MC_lrotm_anyhistory_mutant.cfg MC_lrotm_anyhistory_standby_mutant.cfg
                  MC_certh.cfg MC_certh_nohistory_mutant.cfg MC_certh_witness.cfg MC_certh_witness_sealed.cfg)
        # An adopter of a superseded version and a certificate of a later one (MC_lroth.tla, SigilCertBlock.tla):
        # only earlier versions' certificates drop; the mutants drop on any and seal a transition that has a death proof.
        CONFIGS+=(MC_lroth.cfg MC_lroth_atmost.cfg MC_lroth_reuse.cfg MC_lroth_deeper.cfg MC_lroth_old1.cfg
                  MC_lroth_anyversion_mutant.cfg MC_lroth_guided_mutant.cfg MC_lroth_old2_mutant.cfg
                  MC_lroth_witness_kept.cfg MC_lroth_witness_drop.cfg
                  MC_certh_block.cfg MC_certh_block_anyversion_mutant.cfg MC_certh_block_witness.cfg)
        #   MC_lrotz  a release while a rotation or succession is incomplete (frozen and fenced members)
        CONFIGS+=(MC_lrotz.cfg MC_lrotz_rival.cfg MC_lrotz_three.cfg MC_lrotz_succ.cfg MC_lrotz_succ_rival.cfg
                  MC_lrotz_anyfrozen_mutant.cfg MC_lrotz_onemore_mutant.cfg MC_lrotz_blindfrozen_mutant.cfg
                  MC_lrotz_anyfenced_mutant.cfg MC_lrotz_onemorefenced_mutant.cfg MC_lrotz_blindfenced_mutant.cfg
                  MC_lrotz_witness_frozen.cfg MC_lrotz_witness_fenced.cfg MC_lrotz_witness_rival.cfg
                  MC_lrotz_witness_succ_rival.cfg)
    fi
    if [[ "${SIGIL_CERT_PROOF:-0}" == "1" ]]; then
        # The certificate safety proof's TLC instances (CI job certificate-proof): the proved spec on small
        # instances, one mutant per rule of SPEC 5.8, and reachability probes.
        CONFIGS+=(MC_certsafe.cfg MC_certsafe_pair.cfg MC_certsafe_succ.cfg MC_certsafe_byz.cfg
                  MC_certsafe_guided.cfg MC_certsafe_old2.cfg MC_certsafe_old3_mutant.cfg
                  MC_certsafe_nohistory_mutant.cfg MC_certsafe_frozen_mutant.cfg MC_certsafe_version_mutant.cfg
                  MC_certsafe_witness_drop.cfg MC_certsafe_witness_moved.cfg)
    fi
    CONFIGS+=(${SIGIL_TLC_EXTRA:-})
else
    CONFIGS=(MC.cfg MC_all.cfg MC_lazy.cfg MC_mutant.cfg
             MC_multi.cfg MC_multi_all.cfg MC_multi_mutant.cfg
             MC_proofs_witness.cfg MC_proofs_witness2.cfg
             MC_rot.cfg MC_rot_mutant.cfg MC_rot_sibling.cfg MC_rot_sibling4.cfg MC_rot_sibling_witness.cfg MC_rot_sibling_witness2.cfg MC_rot_sibling_witness3.cfg MC_rot_sibling_v1_mutant.cfg
             MC_ckpt.cfg MC_ckpt_forget_mutant.cfg MC_ckpt_noextend_mutant.cfg MC_ckpt_nocheck_mutant.cfg
             MC_ckpt_settleany_mutant.cfg MC_ckpt_settlerewind_mutant.cfg MC_ckpt_settleforeign_mutant.cfg
             MC_ckpt_reuse.cfg MC_ckpt_witness.cfg MC_ckpt_witness2.cfg
             MC_expiry.cfg MC_expiry_mutant.cfg MC_expiry_skew_mutant.cfg MC_expiry_late_mutant.cfg
             MC_late.cfg MC_late_big.cfg MC_late_fplus1.cfg MC_late_nolate.cfg
             MC_late_thin_mutant.cfg MC_late_noguard_mutant.cfg MC_late_anytid_mutant.cfg
             MC_late_witness.cfg MC_late_witness_stuck.cfg
             MC_deep.cfg MC_deep_mutant.cfg
             MC_wallet.cfg MC_wallet_live.cfg MC_wallet_code.cfg
             MC_wallet_gen_mutant.cfg MC_wallet_pending_mutant.cfg MC_wallet_abort_mutant.cfg
             MC_wallet_crash_mutant.cfg MC_wallet_expiry_mutant.cfg MC_wallet_status_mutant.cfg
             MC_wallet_noproof_mutant.cfg MC_wallet_witness.cfg MC_wallet_witness2.cfg
             MC_wallet_guard.cfg MC_wallet_guard_cli.cfg MC_wallet_guard_swap.cfg
             MC_wallet_guard_margin_mutant.cfg MC_wallet_guard_silent_mutant.cfg MC_wallet_guard_norecord_mutant.cfg MC_wallet_guard_nocheck_mutant.cfg
             MC_wallet_guard_stale_witness.cfg MC_wallet_guard_pass_witness.cfg
             MC_wallet_evid.cfg MC_wallet_evid_transition.cfg MC_wallet_evid_residual_witness.cfg
             MC_wallet_evid_noverify_mutant.cfg MC_wallet_evid_legacy_mutant.cfg MC_wallet_evid_nocount_mutant.cfg
             MC_wallet_evid_pass_witness.cfg
             MC_walletrot.cfg MC_walletrot_stale_mutant.cfg MC_walletrot_mirror_mutant.cfg MC_walletrot_witness.cfg MC_walletrot_witness2.cfg
             ${SIGIL_TLC_EXTRA:-})
fi

module_for() {   # map a config name to its TLA module
    case "$1" in
        MC_multi*)  echo MC_multi.tla ;;
        MC_proofs*) echo MC_proofs.tla ;;
        MC_rotp_witness*) echo MC_rotpw.tla ;;
        MC_rotp*)   echo MC_rotp.tla ;;
        MC_ckpt*)   echo MC_ckpt.tla ;;
        MC_succ_witness*) echo MC_succw.tla ;;
        MC_succ_c*) echo MC_succ3.tla ;;
        MC_succ*)   echo MC_succ.tla ;;
        MC_rot*)    echo MC_rot.tla ;;
        MC_expiry*) echo SigilExpiry.tla ;;
        MC_late*)   echo MC_late.tla ;;
        MC_lrotp_witness*) echo MC_lrotpw.tla ;;
        MC_lrotp*)  echo MC_lrotp.tla ;;
        MC_certh_block*) echo MC_certh_block.tla ;;
        MC_certsafe*) echo MC_certsafe.tla ;;
        MC_certh*)  echo MC_certh.tla ;;
        MC_lrotm*)  echo MC_lrotm.tla ;;
        MC_lrotg*)  echo MC_lrotg.tla ;;
        MC_lrotf*)  echo MC_lrotf.tla ;;
        MC_lrote*)  echo MC_lrote.tla ;;
        MC_lrotd*)  echo MC_lrotd.tla ;;
        MC_lrotc*)  echo MC_lrotc.tla ;;
        MC_lroth*)  echo MC_lroth.tla ;;
        MC_lrotz*)  echo MC_lrotz.tla ;;
        MC_lrot*)   echo SigilLateRot.tla ;;
        MC_deep*)   echo SigilDeep.tla ;;
        MC_walletp*) echo MC_walletp.tla ;;
        MC_walletrot*) echo MC_walletrot.tla ;;
        MC_wallet*) echo MC_wallet.tla ;;
        *)          echo MC.tla ;;
    esac
}

for cfg in "${CONFIGS[@]}"; do
    name="$(basename "$cfg" .cfg)"
    case "$cfg" in /*) cfgpath="$cfg" ;; *) cfgpath="$HERE/$cfg" ;; esac
    module="$(module_for "$name")"
    # MC_proofs*, MC_rotp*, MC_ckpt*, MC_succ*, MC_lrot*, MC_certh* and MC_certsafe* extend the TLAPS standard library (FiniteSetTheorems, TLAPS).
    libarg=()
    if [[ "$name" == MC_proofs* || "$name" == MC_rotp* || "$name" == MC_succ* || "$name" == MC_ckpt* || "$name" == MC_walletp* || "$name" == MC_lrot* || "$name" == MC_certh* || "$name" == MC_certsafe* ]]; then
        if [[ -d "$STDLIB" ]] || ensure_tlapm; then
            libarg=("-DTLA-Library=$STDLIB")
        else
            echo "=== TLC: $name ===" ; echo ">>> $name: FAIL (needs the TLAPS libraries; tlapm did not install)" >&2
            status=1
            continue
        fi
    fi
    echo "=== TLC: $name ==="
    log="$WORK/$name.log"
    start=$(date +%s)
    set +e
    # Bash 3.2 with nounset treats an empty array as unbound.
    (cd "$HERE" && java -XX:+UseParallelGC "${libarg[@]+"${libarg[@]}"}" -cp "$JAR" tlc2.TLC \
        -workers auto -cleanup \
        -metadir "$WORK/$name.states" -config "$cfgpath" "$module") >"$log" 2>&1
    rc=$?
    set -e
    secs=$(( $(date +%s) - start ))
    timings+=("$secs TLC $name")
    grep -E 'Error:|violated|states generated,|depth of the complete|Finished in' "$log" || true

    case "$name" in
        *mutant*|*witness*)   # expected to find a counterexample
            # An invariant counterexample, or (for *_live / liveness mutants) a
            # temporal-property counterexample.
            if [[ $rc -ne 0 ]] && grep -qE "Invariant .* is violated|Temporal properties were violated|Action property .* is violated" "$log"; then
                echo ">>> $name: counterexample found as expected (${secs}s)"
            else
                echo ">>> $name: FAIL - expected a violation, found none (rc=$rc)" >&2
                tail -40 "$log" >&2
                status=1
            fi ;;
        *)                    # must hold
            if [[ $rc -eq 0 ]] && grep -q "No error has been found" "$log"; then
                echo ">>> $name: OK, all invariants hold (${secs}s)"
            else
                echo ">>> $name: FAIL (rc=$rc)" >&2
                tail -200 "$log" >&2
                status=1
            fi ;;
    esac
done

# Where the time went (CI job limits are per mode: keep headroom).
if [[ ${#timings[@]} -gt 0 ]]; then
    echo "=== Time per step, longest first (total ${SECONDS}s) ==="
    printf '%s\n' "${timings[@]}" | sort -rn | awk '{ printf "%6ds  %s %s\n", $1, $2, $3 }'
fi
exit $status
