//! Golden vectors produced by the Python reference (tests/gen_vectors.py).

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::Arc;

use sigil_witness::charter::Registry;
use sigil_witness::crypto::{
    decode_pk, decode_sig, digest, verify, verify_many, verify_message, KeyPair, SigCheck,
};
use sigil_witness::json::{parse, parse_str, Json};
use sigil_witness::locks::{evaluate, well_formed};
use sigil_witness::model::{sigil_of, transition_id, unlock_message};
use sigil_witness::paging::Source;
use sigil_witness::proofs::{proves_dead, verify_equivocation, verify_seal};
use sigil_witness::stamps::{full_domain_hash, StampKey};
use sigil_witness::store::Store;
use sigil_witness::succession::Standby;
use sigil_witness::witness::{Error, Witness};

fn vectors() -> Json {
    let text = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors.json"))
        .expect("vectors.json");
    parse(&text).expect("vectors parse")
}

fn arr<'a>(v: &'a Json, k: &str) -> &'a Vec<Json> {
    v.get(k)
        .and_then(Json::as_arr)
        .unwrap_or_else(|| panic!("missing list {k}"))
}

fn s<'a>(v: &'a Json, k: &str) -> &'a str {
    v.get(k)
        .and_then(Json::as_str)
        .unwrap_or_else(|| panic!("missing string {k}"))
}

#[test]
fn canonical_encoding_and_digests() {
    let v = vectors();
    let cases = arr(&v, "canonical");
    assert!(cases.len() > 1000);
    for c in cases {
        let parsed = parse_str(s(c, "json")).unwrap_or_else(|e| panic!("{e}: {}", s(c, "json")));
        assert_eq!(
            parsed.canonical_string(),
            s(c, "canonical"),
            "input {}",
            s(c, "json")
        );
        assert_eq!(digest("test", &parsed), s(c, "digest"));
        // Canonical output re-parses to the same canonical output.
        assert_eq!(
            parse_str(s(c, "canonical")).unwrap().canonical_string(),
            s(c, "canonical")
        );
    }
}

#[test]
fn keys_and_signatures() {
    let v = vectors();
    for c in arr(&v, "keys") {
        let kp = KeyPair::from_py_seed(&hex::decode(s(c, "py_seed")).unwrap());
        assert_eq!(kp.pk, s(c, "pk"));
        let obj = c.get("obj").unwrap();
        assert_eq!(kp.sign("vote", obj), s(c, "sig"));
        assert!(verify(&kp.pk, "vote", obj, s(c, "sig")));
        assert!(!verify(&kp.pk, "unlock", obj, s(c, "sig")));
        let i = obj.get("i").and_then(Json::as_int).unwrap();
        let msg = unlock_message(&"s".repeat(64), &"t".repeat(64), Json::Int(1700000000 + i));
        assert_eq!(kp.sign("unlock", &msg), s(c, "unlock_sig"));
    }
}

/// The signed stamp-desk advertisement: the witness's bytes and signature equal the reference's, and
/// `desk_advert_payload` builds the same object.
#[test]
fn desk_advert_signatures_match_reference() {
    let v = vectors();
    // the validity a witness signs is itself the mark "I answer nonces": the two builds must agree
    let ttl = v.get("desk_advert_ttl").and_then(Json::as_int).unwrap();
    assert_eq!(ttl, sigil_witness::witness::DESK_ADVERT_TTL as i128);
    for c in arr(&v, "desk_advert") {
        let kp = KeyPair::from_py_seed(&hex::decode(s(c, "py_seed")).unwrap());
        assert_eq!(kp.pk, s(c, "pk"));
        let p = c.get("payload").unwrap();
        assert_eq!(s(c, "tag"), sigil_witness::witness::DESK_ADVERT_TAG);
        let get = |k: &str| p.get(k).unwrap();
        let int = |k: &str| get(k).as_int().unwrap() as i64;
        let built = sigil_witness::witness::desk_advert_payload(
            s(p, "witness"),
            get("constellation"),
            get("version"),
            get("stamps"),
            get("desk"),
            int("issued"),
            int("expires"),
        );
        assert_eq!(built.canonical(), p.canonical());
        assert_eq!(kp.sign(s(c, "tag"), &built), s(c, "sig"));
        assert!(verify(&kp.pk, s(c, "tag"), p, s(c, "sig")));
        // The answer to a buyer's challenge: the same payload plus its nonce.
        let fresh = c.get("fresh").unwrap();
        assert_eq!(s(c, "fresh_tag"), sigil_witness::witness::DESK_FRESH_TAG);
        let mut with_nonce = built.clone();
        if let Json::Obj(m) = &mut with_nonce {
            m.insert("nonce".into(), Json::str(s(fresh, "nonce")));
        }
        assert_eq!(kp.sign(s(c, "fresh_tag"), &with_nonce), s(fresh, "sig"));
    }
}

/// Raw Ed25519 edge cases (non-canonical S, small-order and mixed-order points, bad lengths):
/// the Rust verdict must equal the reference's (OpenSSL), for single verification and for the
/// batch path with other valid signatures alongside. SIGIL_EDGE_REPORT=1 prints every verdict.
#[test]
fn ed25519_edge_cases() {
    let v = vectors();
    let cases = arr(&v, "ed25519_edge");
    assert!(cases.len() > 60);
    let report = std::env::var("SIGIL_EDGE_REPORT").is_ok();
    let check = |c: &Json| -> Option<SigCheck> {
        Some(SigCheck {
            pk: decode_pk(s(c, "pk"))?,
            msg: hex::decode(s(c, "msg")).unwrap(),
            sig: decode_sig(s(c, "sig"))?,
        })
    };
    let valid = check(&cases[0]).expect("the first vector is a well-formed valid signature");
    // The documented exception (docs/BENCHMARKS.md, "Batch verification"): dalek's batch equation
    // is cofactored, so a signature whose R or key carries a torsion component that single
    // verification refuses can pass the batch. Exactly these vectors, unchanged by the move from
    // ed25519-dalek 2 to 3; single verification, the default, gives exact parity. Any other difference, or one
    // of these starting to agree, fails the test so that it is looked at.
    let batch_accepts_what_python_refuses = [
        "small-order key (torsion #0 non-canonical y+p), R=key S=0",
        "small-order key (torsion #2 non-canonical y+p), R=key S=0",
        "small-order key (torsion #4), R=identity S=0",
        "small-order key (torsion #6 non-canonical y+p), R=B S=1",
        "small-order key (torsion #7), R=B S=1",
        "mixed-order key (A + torsion #4), k != 0 mod 8",
        "mixed-order R (R + torsion #4)",
    ];
    let mut failures = Vec::new();
    for c in cases {
        let want = matches!(c.get("python"), Some(Json::Bool(true)));
        let single = check(c).is_some_and(|k| verify_message(&k.pk, &k.msg, &k.sig));
        let batch = match check(c) {
            None => false,
            Some(k) => {
                let mk = |c: &SigCheck| SigCheck {
                    pk: c.pk,
                    msg: c.msg.clone(),
                    sig: c.sig,
                };
                let got = verify_many(&[mk(&valid), mk(&k), mk(&valid)], true);
                assert!(got[0] && got[2], "valid neighbours of {}", s(c, "name"));
                got[1]
            }
        };
        if report {
            println!(
                "EDGE\t{}\tpython={want}\tsingle={single}\tbatch={batch}",
                s(c, "name")
            );
        }
        let want_batch = want || batch_accepts_what_python_refuses.contains(&s(c, "name"));
        if single != want || batch != want_batch {
            failures.push(format!(
                "{}: python {want}, rust single {single}, rust batch {batch}",
                s(c, "name")
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "Rust disagrees with the reference:\n{}",
        failures.join("\n")
    );
}

#[test]
fn model_ids() {
    let v = vectors();
    for c in arr(&v, "model") {
        let p = c.get("parcel").unwrap();
        assert_eq!(
            sigil_of(
                p.get("home").unwrap(),
                p.get("lock").unwrap(),
                p.get("salt").unwrap()
            ),
            s(c, "sigil")
        );
        assert_eq!(digest("body", c.get("body").unwrap()), s(c, "body_hash"));
        assert_eq!(transition_id(c.get("header").unwrap()), s(c, "tid"));
    }
}

#[test]
fn lock_evaluation() {
    let v = vectors();
    for (i, c) in arr(&v, "locks").iter().enumerate() {
        let lock = c.get("lock").unwrap();
        assert_eq!(
            Json::Bool(well_formed(lock)),
            *c.get("well_formed").unwrap(),
            "case {i}"
        );
        for (now, want) in c.get("eval").and_then(Json::as_obj).unwrap() {
            let now = if now == "None" {
                None
            } else {
                Some(now.parse::<i128>().unwrap())
            };
            for batch in [false, true] {
                let got = evaluate(
                    lock,
                    c.get("unlock").unwrap(),
                    s(c, "sigil"),
                    s(c, "tid"),
                    now,
                    batch,
                );
                assert_eq!(
                    Json::Bool(got),
                    *want,
                    "lock case {i} at {now:?}: {}",
                    lock.canonical_string()
                );
            }
        }
    }
}

fn expected(c: &Json) -> bool {
    c.get("rust").or_else(|| c.get("python")).unwrap() == &Json::Bool(true)
}

#[test]
fn seals_equivocations_and_death_proofs() {
    let v = vectors();
    let p = v.get("proofs").unwrap();
    let reg = Registry::from_json(p.get("registry").unwrap()).unwrap();
    for c in arr(p, "seals") {
        let convicted: HashSet<String> = c
            .get("convicted")
            .and_then(Json::as_arr)
            .map(|a| {
                a.iter()
                    .filter_map(|x| x.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default();
        for batch in [false, true] {
            assert_eq!(
                verify_seal(c.get("seal").unwrap(), &reg, &convicted, batch),
                expected(c),
                "seal {}",
                s(c, "name")
            );
        }
    }
    for c in arr(p, "equivocations") {
        for batch in [false, true] {
            assert_eq!(
                verify_equivocation(c.get("proof").unwrap(), batch),
                expected(c),
                "equivocation {}",
                s(c, "name")
            );
        }
    }
    for c in arr(p, "deaths") {
        for batch in [false, true] {
            let got = proves_dead(
                p.get("header").unwrap(),
                s(p, "tid"),
                c.get("proof").unwrap(),
                &reg,
                batch,
            );
            assert_eq!(got, expected(c), "death proof {}", s(c, "name"));
        }
    }
}

/// Compare one call's outcome with the reference's recorded answer.
fn check_outcome(i: usize, step: &Json, got: Result<Json, Error>) {
    let want = step.get("expect").unwrap();
    match (got, want.get("error").and_then(Json::as_str)) {
        (Ok(x), None) => assert_eq!(
            x.canonical_string(),
            want.get("ok").unwrap().canonical_string(),
            "step {i} ({} {})",
            s(step, "op"),
            step.get("who").and_then(Json::as_str).unwrap_or("")
        ),
        (Err(Error::Conflict(vote)), Some("conflict")) => {
            assert_eq!(
                vote.unwrap_or(Json::Null),
                *want.get("vote").unwrap(),
                "step {i}"
            )
        }
        (Err(Error::Rejected(m)), Some("rejected")) => {
            assert_eq!(m, s(want, "message"), "step {i}")
        }
        (Err(Error::BadRequest(_)), Some("bad_request")) => {}
        (got, _) => panic!(
            "step {i} ({}): got {got:?}, want {}",
            s(step, "op"),
            want.canonical_string()
        ),
    }
}

/// Replay a multi-witness script (`Script` in gen_vectors.py): every witness and standby member
/// is built as the reference built it, every call must give the reference's answer, byte for byte.
/// The pages of an `adopt_pages` or `enter_pages` step, as staged: canonical bytes.
fn page_bytes(pages: &Json) -> Vec<Arc<Vec<u8>>> {
    let pages = pages.as_arr().expect("pages");
    pages.iter().map(|p| Arc::new(p.canonical())).collect()
}

fn replay_script(script: &Json, stamp_key: Option<&Json>) -> usize {
    let regs = script.get("registries").unwrap();
    let cid = s(script, "cid");
    let now = Arc::new(AtomicI64::new(0));
    let mut ws: HashMap<String, Witness> = HashMap::new();
    let mut sbs: HashMap<String, Standby> = HashMap::new();
    for (who, spec) in script.get("witnesses").and_then(Json::as_obj).unwrap() {
        let kp = KeyPair::from_py_seed(&hex::decode(s(spec, "py_seed")).unwrap());
        let reg = Registry::from_json(regs.get(s(spec, "registry")).unwrap()).unwrap();
        let n2 = now.clone();
        let clock = Box::new(move || n2.load(Ordering::SeqCst) as i128);
        if spec.get("standby") == Some(&Json::Bool(true)) {
            // Built (and standing by for version 0, unless it waits) when the reference built it.
            now.store(
                spec.get("now").and_then(Json::as_int).unwrap() as i64,
                Ordering::SeqCst,
            );
            let wait = spec.get("wait") == Some(&Json::Bool(true));
            sbs.insert(
                who.clone(),
                Standby::open(
                    kp,
                    reg,
                    cid,
                    Store::memory(),
                    Default::default(),
                    clock,
                    wait,
                )
                .unwrap(),
            );
            continue;
        }
        let adopt = spec.get("adopt") == Some(&Json::Bool(true));
        let mut w = Witness::open_with(
            kp,
            reg,
            cid,
            Store::memory(),
            Default::default(),
            clock,
            adopt,
        )
        .unwrap();
        if spec.get("stamps") == Some(&Json::Bool(true)) {
            w = w.with_stamps(StampKey::from_json(stamp_key.expect("stamp key")).unwrap());
        }
        ws.insert(who.clone(), w);
    }
    let steps = arr(script, "steps");
    for (i, step) in steps.iter().enumerate() {
        now.store(
            step.get("now").and_then(Json::as_int).unwrap() as i64,
            Ordering::SeqCst,
        );
        let a = arr(step, "args");
        if let Some(m) = sbs.get(s(step, "who")) {
            let got = match s(step, "op") {
                "enter" => m.enter(&a[0], &a[1], a[2].as_arr().unwrap(), a.get(3)).0,
                "enter_pages" => {
                    let pages = page_bytes(&a[2]);
                    m.enter_from(&a[0], &a[1], Source::Pages(&pages), a.get(3))
                        .0
                }
                "succeed_paged" => {
                    let page = a[2].as_int().unwrap() as usize;
                    m.succeed_paged(&a[0], a.get(1), None, Some(page)).0
                }
                "snapshot_page" => m.snapshot_page(&a[0]).0,
                "mirror" => m.mirror_bind(&a[0]).0,
                "note_release" => m.note_release(&a[0], &a[1]).0,
                "unheld" => m.unheld(&a[0]).0,
                "expire" => m.expire(&a[0], &a[1]).0,
                "receipt" => m.receipt(&a[0], &a[1]).0,
                "observe" => Ok(Json::Bool(m.observe(&a[0], a[1].as_str().unwrap()))),
                "dead" => Ok(Json::Bool(m.dead())),
                "succeed" => m.succeed(&a[0], a.get(1), a.get(2)).0,
                "settled_records" => Ok(m.settled_records()),
                "snapshot" => Ok(m.snapshot()),
                "status" => m.status_at(&a[0], a.get(1)).0,
                "gossip" => m.gossip(&a[0]).0,
                "charters" => Ok(m.registry().to_json()),
                op => panic!("unknown standby op {op}"),
            };
            check_outcome(i, step, got);
            continue;
        }
        let w = &ws[s(step, "who")];
        let got = match s(step, "op") {
            "spend" => w.spend(&a[0]).0,
            "release" => w.release(&a[0], &a[1]).0,
            "unheld" => w.unheld(&a[0]).0,
            "expire" => w.expire(&a[0], &a[1]).0,
            "receipt" => w.receipt(&a[0], &a[1]).0,
            "status" => w.status_at(&a[0], a.get(1)).0,
            "heartbeat" => w.heartbeat(&a[0]).0,
            "freeze" => w.freeze_with(&a[0], a.get(1)).0,
            "freeze_paged" => {
                let page = a[1].as_int().unwrap() as usize;
                w.freeze_paged(&a[0], None, Some(page)).0
            }
            "snapshot_page" => w.snapshot_page(&a[0]).0,
            "adopt_pages" => {
                let pages = page_bytes(&a[2]);
                w.adopt_from(&a[0], &a[1], Source::Pages(&pages), a.get(3))
                    .0
            }
            "adopt" => {
                w.adopt_with(&a[0], &a[1], a[2].as_arr().unwrap(), a.get(3))
                    .0
            }
            "settle" => w.settle(&a[0]).0,
            "settled_records" => Ok(w.settled_records()),
            "record" => Ok(a[0]
                .as_str()
                .and_then(|x| w.record(x))
                .map(|r| r.to_json())
                .unwrap_or(Json::Null)),
            "sell_stamp" => w.sell_stamp(&a[0]).0,
            "gossip" => w.gossip(&a[0]).0,
            "proofs" => Ok(w.proofs()),
            "charters" => Ok(w.registry().to_json()),
            op => panic!("unknown op {op}"),
        };
        check_outcome(i, step, got);
    }
    steps.len()
}

/// FREEZE (one successor, evidence with own votes), ADOPT (lone binding, CONTESTED siblings,
/// own-vote abstention for a re-used key, malformed evidence skipped), RELEASE of CONTESTED
/// records, and both rotation regressions of tests/test_conformance.py.
#[test]
fn rotation_script_matches_reference() {
    let v = vectors();
    let n = replay_script(v.get("rotation").unwrap(), None);
    assert!(n > 60, "{n} steps");
}

/// The two ADOPT bugs found by the unbounded rotation proof: a lone binding below a sealed
/// generation, and a re-used key below its own vote, are both contested, not inherited.
#[test]
fn rotation_top_scripts_match_reference() {
    let v = vectors();
    let scripts = v.get("rotation_top").unwrap();
    for name in ["top", "reuse"] {
        replay_script(scripts.get(name).unwrap(), None);
    }
}

/// RELEASE of a contested record binds the last candidate left if it is the top of the
/// evidence (issue #85), and only then.
#[test]
fn rotation_late_release_script_matches_reference() {
    let v = vectors();
    replay_script(v.get("rotation_late_release").unwrap(), None);
}

/// Charter chains, forks, equivocation proofs and the per-message caps of `/v0/gossip`.
#[test]
fn gossip_script_matches_reference() {
    let v = vectors();
    replay_script(v.get("gossip").unwrap(), None);
}

/// Blind stamps: full-domain hash, blind signing, verification and redemption on SPEND.
#[test]
fn stamps_match_reference() {
    let v = vectors();
    let st = v.get("stamps").unwrap();
    let key = StampKey::from_json(st.get("key").unwrap()).unwrap();
    let hexn = |x: &Json, k: &str| sigil_witness::stamps::parse_hex(s(x, k)).unwrap();
    for c in arr(st, "fdh") {
        assert_eq!(
            sigil_witness::stamps::to_hex(&full_domain_hash(&key.n, s(c, "serial"))),
            s(c, "fdh")
        );
    }
    for c in arr(st, "blind") {
        let r = hexn(c, "r");
        let blinded = sigil_witness::stamps::blind(&key.n, &key.e, s(c, "serial"), &r);
        assert_eq!(sigil_witness::stamps::to_hex(&blinded), s(c, "blinded"));
        let bsig = key.sign_blinded(&blinded).unwrap();
        assert_eq!(sigil_witness::stamps::to_hex(&bsig), s(c, "blind_sig"));
        let sig = sigil_witness::stamps::unblind(&key.n, &bsig, &r).unwrap();
        assert_eq!(sigil_witness::stamps::to_hex(&sig), s(c, "sig"));
    }
    for c in arr(st, "verify") {
        assert_eq!(
            key.verify(c.get("stamp").unwrap()),
            expected(c),
            "stamp {}",
            s(c, "name")
        );
    }
    replay_script(st.get("script").unwrap(), st.get("key"));
}

/// Replay a scripted run of the reference witness: every vote must be byte-identical and every
/// rejection must be of the same kind.
#[test]
fn witness_script_matches_reference() {
    let v = vectors();
    let wv = v.get("witness").unwrap();
    let reg = Registry::from_json(wv.get("registry").unwrap()).unwrap();
    let kp = KeyPair::from_py_seed(&hex::decode(s(wv, "key_py_seed")).unwrap());
    let now = Arc::new(AtomicI64::new(0));
    let n2 = now.clone();
    let w = Witness::open(
        kp,
        reg,
        s(wv, "cid"),
        Store::memory(),
        Default::default(),
        Box::new(move || n2.load(Ordering::SeqCst) as i128),
    )
    .unwrap();
    for (i, step) in arr(wv, "steps").iter().enumerate() {
        now.store(
            step.get("now").and_then(Json::as_int).unwrap() as i64,
            Ordering::SeqCst,
        );
        let args = arr(step, "args");
        let (got, _) = match s(step, "op") {
            "spend" => w.spend(&args[0]),
            "release" => w.release(&args[0], &args[1]),
            "status" => w.status_at(&args[0], args.get(1)),
            op => panic!("unknown op {op}"),
        };
        let want = step.get("expect").unwrap();
        match (got, want.get("error").and_then(Json::as_str)) {
            (Ok(x), None) => assert_eq!(
                x.canonical_string(),
                want.get("ok").unwrap().canonical_string(),
                "step {i}"
            ),
            (Err(Error::Conflict(vote)), Some("conflict")) => {
                assert_eq!(
                    vote.unwrap_or(Json::Null),
                    *want.get("vote").unwrap(),
                    "step {i}"
                )
            }
            (Err(Error::Rejected(m)), Some("rejected")) => {
                assert_eq!(m, s(want, "message"), "step {i}")
            }
            (Err(Error::BadRequest(_)), Some("bad_request")) => {}
            (got, _) => panic!(
                "step {i} ({}): got {got:?}, want {}",
                s(step, "op"),
                want.canonical_string()
            ),
        }
    }
}

#[test]
fn limits_script_matches_reference() {
    // The size caps of SPEND and RELEASE, the per-sigil generation cap, ADOPT keeping each evidence
    // entry once and the charter caps in gossip (docs/AI_THREAT_MODEL.md §2.6).
    let v = vectors();
    let n = replay_script(v.get("limits").unwrap(), None);
    assert!(n > 40, "{n} steps");
}

/// Succession (SPEC §5.5): the mirror-ack gate, MIRROR and its bounds, release entries,
/// heartbeats and the dead man, cooperative and dead-man SUCCEED with the fence, the STANDBY
/// handover of the next version (kept as a set), ADOPT from the committee's mirror logs, the gate
/// under the next committee, and gossip of a committee-signed chain (a forged one is dropped).
/// A hand-over in pages: the pages FREEZE and SUCCEED cut are the reference's, and ADOPT and
/// STANDBY from pages leave its records.
#[test]
fn paged_script_matches_reference() {
    let v = vectors();
    let n = replay_script(v.get("paged").unwrap(), None);
    assert!(n > 30, "{n} steps");
}

#[test]
fn succession_script_matches_reference() {
    let v = vectors();
    let n = replay_script(v.get("succession").unwrap(), None);
    assert!(n > 100, "{n} steps");
}

/// Release certificates (SPEC §5.8): UNHELD, EXPIRE and RECEIPT with every refusal, the veto, and an ADOPT
/// in which a final certificate drops a replayed authorisation (not a later one, nor a sealed one) and a
/// bare one is only carried.
#[test]
fn release_certificate_script_matches_reference() {
    let v = vectors();
    let n = replay_script(v.get("release_certificate").unwrap(), None);
    assert!(n > 60, "{n} steps");
}

/// Compaction (SPEC §5.7): SETTLE and its refusals (partial, forged and misdirected
/// certificates), settled records refusing new votes and releases, SETTLED, FREEZE with a
/// checkpoint (wrong, unsorted and live sets refused; checkpointed sigils left out of the
/// snapshot), ADOPT that needs the exact set and ignores a lying predecessor's evidence for a
/// checkpointed sigil, the extension rule at FREEZE and SUCCEED, and a dead-man successor that
/// carries exactly the version's checkpoint.
#[test]
fn compaction_script_matches_reference() {
    let v = vectors();
    let n = replay_script(v.get("compaction").unwrap(), None);
    assert!(n > 50, "{n} steps");
}

/// The charter's `evidence` flag (SPEC §3.7): FREEZE takes a successor carrying `true` or none and
/// refuses any other value of the key.
#[test]
fn evidence_flag_script_matches_reference() {
    let v = vectors();
    let n = replay_script(v.get("evidence").unwrap(), None);
    assert!(n >= 10, "{n} steps");
}

#[test]
fn rate_limiter_matches_reference() {
    use sigil_witness::ratelimit::{self as rl, client_key_str, is_loopback, RateLimiter};
    let v = vectors();
    let r = v.get("ratelimit").unwrap();
    let d = r.get("defaults").unwrap();
    let f = |x: &Json| match x {
        Json::Float(f) => *f,
        Json::Int(i) => *i as f64,
        _ => panic!("not a number"),
    };
    assert_eq!(f(d.get("rate").unwrap()), rl::DEFAULT_RATE);
    assert_eq!(
        d.get("burst").and_then(Json::as_int),
        Some(rl::DEFAULT_BURST as i128)
    );
    assert_eq!(
        d.get("max_clients").and_then(Json::as_int),
        Some(rl::MAX_CLIENTS as i128)
    );
    assert_eq!(
        d.get("max_connections").and_then(Json::as_int),
        Some(rl::MAX_CONNECTIONS as i128)
    );
    assert_eq!(
        d.get("max_client_connections").and_then(Json::as_int),
        Some(rl::MAX_CLIENT_CONNECTIONS as i128)
    );
    assert_eq!(
        f(d.get("idle_timeout").unwrap()),
        rl::IDLE_TIMEOUT.as_secs_f64()
    );
    for b in arr(r, "buckets") {
        let burst = b.get("burst").and_then(Json::as_int).unwrap() as u32;
        let max_clients = b.get("max_clients").and_then(Json::as_int).unwrap() as usize;
        let lim =
            RateLimiter::with_max_clients(f(b.get("rate").unwrap()), burst, max_clients).unwrap();
        for (i, c) in arr(b, "calls").iter().enumerate() {
            let c = c.as_arr().unwrap();
            let want = c[2].as_int().unwrap() as u64;
            assert_eq!(
                lim.admit_at(c[0].as_str().unwrap(), f(&c[1])),
                want,
                "call {i} of {}",
                b.canonical_string().len()
            );
        }
    }
    for k in arr(r, "keys") {
        let k = k.as_arr().unwrap();
        assert_eq!(
            client_key_str(k[0].as_str().unwrap()),
            k[1].as_str().unwrap()
        );
    }
    for k in arr(r, "loopback") {
        let k = k.as_arr().unwrap();
        assert_eq!(
            Json::Bool(is_loopback(k[0].as_str().unwrap())),
            k[1],
            "{}",
            k[0].canonical_string()
        );
    }
}
