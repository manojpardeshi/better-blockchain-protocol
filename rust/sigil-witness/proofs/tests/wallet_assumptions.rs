//! The assumptions about honest members under which `formal/SigilWalletProofs.tla` proves the
//! wallet's guard (`Faithful`), checked against the REAL witness, as `Wallet._bound_elsewhere`
//! reads its STATUS answers. For every state reachable from an empty witness with the alphabet
//! below (breadth-first to a fixpoint, so the log each record holds is a real history), and every
//! sigil and generation `g`:
//!
//! * **F1** every transition the member holds at `g` (bound to it, or ever voted for it) is in its
//!   report;
//! * **F2** all evidence it returns verifies (a valid authorisation of exactly what it names), so
//!   its reports are never "invalid";
//! * **F3** every transition it reports carries evidence (nothing here is checkpointed, the only
//!   case the assumption allows without, and only of a sealed transition). The reply's caps (SPEC
//!   §5.3) are outside this world; `tests/status_evidence.rs` of the witness crate checks them;
//! * **F4** (the witness's share of it) an active member answers. That at most `f` members are
//!   silent is an assumption about the deployment, not about this code;
//! * **unbound** it reports no transition it does not hold.
//!
//! The pure rules behind these answers are checked for any record, contested ones included,
//! which this world cannot produce: `witness::match_evidence` by Kani (`src/kani_proofs.rs`),
//! `witness::status_reported` exhaustively (tests/status_reported_exhaustive.rs). Each assumption has a mutant in `mutants.py` that this test must kill.

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::sync::atomic::AtomicI64;
use std::sync::Arc;

use sigil_witness::json::Json;
use sigil_witness::store::{Loaded, Store};
use sigil_witness::witness::{authorises, Witness};
use sigil_witness_proofs::checker::open_witness;
use sigil_witness_proofs::world::{
    default_headers, Genuine, ProofSpec, Src, UChoice, World, C, NOW,
};

#[derive(Clone, Copy, Debug)]
enum Act {
    Spend {
        si: usize,
        hi: usize,
        /// Expired authorisation with a seal (SPEC §5.1 step 4a).
        late: bool,
    },
    Release {
        si: usize,
        spec: ProofSpec,
    },
}

/// Every transition the member ever held: `(sigil, gen, tid)`.
type Held = BTreeSet<(usize, i128, String)>;

/// Returns whether the step changed or showed anything.
fn apply(world: &World, w: &Witness, act: Act, held: &mut Held) {
    match act {
        Act::Spend { si, hi, late } => {
            let mut req = world.spend_request(si, hi, true, late);
            if late {
                world.add_seal(&mut req, si, hi);
            }
            if let (Ok(v), _) = w.spend(&req) {
                let g = v.get("gen").and_then(Json::as_int).expect("gen");
                let t = v.get("tid").and_then(Json::as_str).expect("tid");
                held.insert((si, g, t.to_string()));
            }
        }
        Act::Release { si, spec } => {
            let sigil = &world.sigils[si].sigil;
            let Some(bound) = w.record(sigil).and_then(|r| r.tid) else {
                return;
            };
            let Some(hi) = world.headers.iter().position(|h| h.tid == bound) else {
                return;
            };
            let proof = world.build_proof(&spec, hi, &|_| vec![], &mut Genuine::default());
            let _ = w.release(&Json::str(sigil), &proof);
        }
    }
    // The binding itself, whether or not a vote left.
    for (si, s) in world.sigils.iter().enumerate() {
        if let Some(r) = w.record(&s.sigil) {
            if let Some(t) = r.tid {
                held.insert((si, r.gen, t));
            }
        }
    }
}

fn check(world: &World, w: &Witness, held: &Held, path: &[Act]) -> u64 {
    let mut reports = 0;
    for (si, s) in world.sigils.iter().enumerate() {
        for g in 0..5i128 {
            let (reply, _) = w.status_at(&Json::str(&s.sigil), Some(&Json::Int(g)));
            let reply = reply.unwrap_or_else(|e| {
                panic!("F4: an active member does not answer STATUS ({e:?}) after {path:?}")
            });
            // The wallet's reading: the binding if the record is at `g`, and the votes at `g`.
            let mut rep = BTreeSet::new();
            if reply.get("gen").and_then(Json::as_int) == Some(g) {
                if let Some(t) = reply.get("tid").and_then(Json::as_str) {
                    rep.insert(t.to_string());
                }
            }
            for v in reply.get("votes").and_then(Json::as_arr).expect("votes") {
                if v.get("gen").and_then(Json::as_int) == Some(g) {
                    let t = v.get("tid").and_then(Json::as_str).expect("tid");
                    rep.insert(t.to_string());
                }
            }
            let holds: BTreeSet<String> = held
                .iter()
                .filter(|(hs, hg, _)| *hs == si && *hg == g)
                .map(|(_, _, t)| t.clone())
                .collect();
            if let Some(t) = holds.difference(&rep).next() {
                panic!(
                    "F1: sigil {} gen {g}: holds {t}, does not report it, after {path:?}",
                    s.name
                );
            }
            if let Some(t) = rep.difference(&holds).next() {
                panic!(
                    "UNBOUND: sigil {} gen {g}: reports {t}, which it never bound, after {path:?}",
                    s.name
                );
            }
            let auths = reply.get("auths").and_then(Json::as_arr).expect("auths");
            for a in auths {
                let ag = a.get("gen").and_then(Json::as_int);
                let at = a.get("tid").and_then(Json::as_str);
                let auth = a.get("auth").expect("auth");
                let valid = authorises(&Json::str(&s.sigil), auth, None, false);
                assert!(
                    ag == Some(g)
                        && matches!(&valid, Ok(Some((bg, bt))) if *bg == g && Some(bt.as_str()) == at),
                    "F2: sigil {} gen {g}: evidence that does not verify, after {path:?}",
                    s.name
                );
            }
            for t in &rep {
                assert!(
                    auths
                        .iter()
                        .any(|a| a.get("tid").and_then(Json::as_str) == Some(t)),
                    "F3: sigil {} gen {g}: reports {t} without evidence, after {path:?}",
                    s.name
                );
                reports += 1;
            }
        }
    }
    reports
}

/// The state: every record, its log reduced to what STATUS can read from it (kind, gen, tid of
/// each entry, in order) and the rest verbatim.
fn key(world: &World, w: &Witness) -> String {
    let mut out = String::new();
    for s in &world.sigils {
        if let Some(mut r) = w.record(&s.sigil) {
            for e in &r.log {
                out.push_str(&format!(
                    "{:?}{:?}{:?};",
                    e.get("kind"),
                    e.get("gen"),
                    e.get("tid")
                ));
            }
            r.log.clear();
            out.push_str(&r.to_json().canonical_string());
        }
        out.push('|');
    }
    out
}

#[test]
fn status_answers_meet_the_wallet_proof_assumptions() {
    let world = World::new(&default_headers());
    let mut acts = Vec::new();
    for si in 0..2 {
        for hi in 0..world.headers.len() {
            for late in [false, true] {
                acts.push(Act::Spend { si, hi, late });
            }
        }
        for k in 0..2 {
            for seal in [false, true] {
                for src in [Src::Home, Src::Rogue] {
                    let spec = ProofSpec {
                        k,
                        seal,
                        src,
                        u: UChoice::Phantom,
                        full: true,
                        with_w0: false,
                        wrong_parcel: false,
                    };
                    acts.push(Act::Release { si, spec });
                }
            }
        }
    }
    assert_eq!(world.sigils[0].home, C);
    let run = |path: &[Act]| {
        let clock = Arc::new(AtomicI64::new(NOW as i64));
        let w = open_witness(&world, Store::memory(), Loaded::default(), clock);
        let mut held = Held::new();
        for &a in path {
            apply(&world, &w, a, &mut held);
        }
        (w, held)
    };
    let mut seen = HashSet::new();
    let mut queue = VecDeque::from([Vec::<Act>::new()]);
    seen.insert(key(&world, &run(&[]).0));
    let (mut transitions, mut reports, mut released) = (0u64, 0u64, 0u64);
    while let Some(path) = queue.pop_front() {
        for &a in &acts {
            let (w, mut held) = run(&path);
            apply(&world, &w, a, &mut held);
            let mut next = path.clone();
            next.push(a);
            transitions += 1;
            if seen.insert(key(&world, &w)) {
                reports += check(&world, &w, &held, &next);
                released += u64::from(matches!(a, Act::Release { .. }));
                queue.push_back(next);
            }
        }
    }
    println!(
        "{} states, {transitions} transitions, {reports} reports checked",
        seen.len()
    );
    // Not vacuous: reports were made, also of histories that went through releases.
    assert!(reports > 0 && released > 0);
}
