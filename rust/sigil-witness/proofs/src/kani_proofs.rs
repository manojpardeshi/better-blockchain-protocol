//! Kani bounded proofs. Run with `cargo kani` in rust/sigil-witness/proofs (see
//! docs/VERIFY_RUST.md for the per-harness results and bounds).
//!
//! Two kinds of harness:
//!
//! * on the REAL shipped functions (`sigil_witness::...`): quorum arithmetic, votes_of_seal,
//!   lock-evaluation monotonicity, JSON parser panic freedom (bounded inputs);
//! * on the transcription `model_rust` of the witness's record logic: an inductive proof that
//!   every SPEND/RELEASE step is a TLA+ `Spend`/`Release` step or a stutter and preserves an
//!   invariant that implies "one tid per (sigil, gen)". The transcription is tied to the real
//!   code by tests/refinement_bfs.rs and the witness_ops fuzz target.

use sigil_witness::charter::{faults, quorum};
use sigil_witness::json::{Json, Map};

use crate::model_rust::{self, Core, RustRec, SpendOut, CONTESTED, GEN_LIMIT};
use crate::tla::{self, Tid};

// ------------------------------------------------------------------ quorum arithmetic (real)

/// For every n: no panic, q <= n, and for n >= 1 any two quorums intersect in at least f + 1
/// members (the §8 Lemma 1 counting step), with f < n/3.
#[kani::proof]
fn quorum_intersection_all_n() {
    let n: usize = kani::any();
    let f = faults(n);
    let q = quorum(n);
    assert!(q >= 1); // even an empty charter needs a vote (bug 2, fixed)
    if n >= 1 {
        assert!(q <= n);
        assert!(3 * (f as u128) < n as u128);
        assert!(2 * (q as u128) >= n as u128 + f as u128 + 1);
        // q - f honest voters in a quorum is more than the f + ... needed by Lemma 2:
        // 2f < q, so a transition with q - f votes against cannot reach q.
        assert!(2 * (f as u128) < q as u128);
    }
}

/// Bug 2 (docs/VERIFY_RUST.md), fixed: for n = 0 the quorum is 1, as the spec's
/// floor((n-1)/3) = -1 gives (and Python's `(n - 1) // 3`), so no unsigned evidence counts.
#[kani::proof]
fn quorum_of_empty_charter_is_one() {
    assert_eq!(quorum(0), 1);
}

// ------------------------------------------------------- witness record logic (transcription)
//
// Records are symbolic in every field: generations are unbounded i128 in [0, 2^62], tids any
// of 6 values or CONTESTED, booleans free. The record logic (`model_rust::spend_core` /
// `release_core`) never reads `rec.votes`, it only appends to it, so the vote history is kept
// here as a fixed array of H symbolic votes, each present or not (so every history of 0..=H
// votes is covered). Symbolic-length `Vec`s made CBMC run out of memory (10 GB). The
// invariant's clauses are per vote and per pair of votes and one step appends at most one vote,
// so a violation in a longer history would already show with the (at most two) votes involved;
// that generalisation is an informal argument, the proofs are for H = 2.

const H: usize = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Hist {
    v: [(i128, Tid); H + 1],
    present: [bool; H + 1],
}

impl Hist {
    const EMPTY: Hist = Hist {
        v: [(0, 0); H + 1],
        present: [false; H + 1],
    };

    fn any() -> Hist {
        let mut h = Hist::EMPTY;
        for i in 0..H {
            h.v[i] = (any_gen(), kani::any());
            kani::assume(h.v[i].1 < 6);
            h.present[i] = kani::any();
        }
        h
    }
    fn contains(&self, x: (i128, Tid)) -> bool {
        (0..=H).any(|i| self.present[i] && self.v[i] == x)
    }
    fn push(&mut self, x: (i128, Tid)) {
        self.v[H] = x;
        self.present[H] = true;
    }
}

fn any_tid() -> Tid {
    let t: Tid = kani::any();
    kani::assume(t < 6 || t == CONTESTED);
    t
}

fn any_gen() -> i128 {
    let g: i128 = kani::any();
    kani::assume(g >= 0 && g <= GEN_LIMIT);
    g
}

fn any_core() -> Core {
    let tid = if kani::any() { Some(any_tid()) } else { None };
    let vote = if kani::any() {
        Some((any_gen(), any_tid()))
    } else {
        None
    };
    Core {
        gen: any_gen(),
        tid,
        vote,
        abstain: kani::any(),
    }
}

fn no_equivocation(h: &Hist) -> bool {
    (0..=H).all(|i| {
        (0..=H).all(|j| {
            !(h.present[i] && h.present[j] && h.v[i].0 == h.v[j].0 && h.v[i].1 != h.v[j].1)
        })
    })
}

/// The inductive invariant of one record: generation in range; the stored vote (if any) is for
/// the bound tid at the current generation and is in the history; every vote in the history is
/// at or below the current generation, and one at the current generation is either the stored
/// vote or the reason for `abstain`; and the history has one tid per generation.
fn inv(r: &Core, h: &Hist) -> bool {
    // A bound record's generation passed `authorises` (< 2^62); a release adds one.
    let gen_ok = r.gen >= 0
        && r.gen <= GEN_LIMIT
        && (r.tid.is_none() || r.tid == Some(CONTESTED) || r.gen < GEN_LIMIT);
    let vote_ok = match r.vote {
        Some((g, t)) => r.tid == Some(t) && t != CONTESTED && g == r.gen && h.contains((g, t)),
        None => true,
    };
    let hist_ok = (0..=H).all(|i| {
        let (g, t) = h.v[i];
        !h.present[i]
            || (g >= 0
                && g <= r.gen
                && (g < r.gen
                    || (r.tid == Some(t) && r.vote == Some((g, t)))
                    || (r.abstain && r.vote.is_none())))
    });
    gen_ok && vote_ok && hist_ok && no_equivocation(h)
}

fn alpha(c: &Core) -> tla::AbsRec {
    tla::AbsRec {
        gen: c.gen,
        bound: c.tid,
    }
}

#[kani::proof]
fn init_satisfies_invariant() {
    assert!(inv(&Core::default(), &Hist::EMPTY));
    assert_eq!(RustRec::default().alpha(), tla::AbsRec::INIT);
    assert_eq!(alpha(&Core::default()), tla::AbsRec::INIT);
}

/// SPEND: from any record satisfying `inv` (or no record), with any authorisation outcome,
/// expiry, header generation (0 <= g < 2^62, what `authorises` admits) and tid, the step is
/// either a stutter that changes nothing, or exactly TLA+ `Spend(w, s, t)` with
/// `votes' = votes ∪ {(g, t)}`; and `inv` (hence one tid per generation) still holds.
#[kani::proof]
#[kani::unwind(5)]
fn spend_refines_tla_and_preserves_invariant() {
    let exists: bool = kani::any();
    let pre = if exists { any_core() } else { Core::default() };
    let hist = if exists { Hist::any() } else { Hist::EMPTY };
    kani::assume(inv(&pre, &hist));
    let authorised: bool = kani::any();
    let expired: bool = kani::any();
    let sealed: bool = kani::any();
    let g: i128 = kani::any();
    kani::assume(g >= 0 && g < GEN_LIMIT);
    let t: Tid = kani::any();
    kani::assume(t < 6); // a real tid is a 64-hex hash, never "!contested"
    let (out, post, pushed) = model_rust::spend_core(
        if exists { Some(pre) } else { None },
        authorised,
        expired,
        sealed,
        g,
        t,
    );
    let post_core = post.unwrap_or_default();
    let mut post_hist = hist;
    if let Some(x) = pushed {
        post_hist.push(x);
    }
    match out {
        SpendOut::Vote(v) => {
            assert!(authorised);
            assert_eq!(v, (g, t));
            assert_eq!(tla::spend(alpha(&pre), g, t), Some(alpha(&post_core)));
            // votes' = votes ∪ {(g, t)}: already there, or exactly that vote appended.
            assert!(pushed.is_none() || pushed == Some((g, t)));
            assert!(hist.contains((g, t)) || pushed == Some((g, t)));
        }
        SpendOut::Conflict(v) => {
            assert_eq!(v, pre.vote);
            assert_eq!(post_core, pre);
            assert!(pushed.is_none());
            // A conflict only ever carries our vote for another tid at this very generation.
            if let Some((vg, vt)) = v {
                assert!(vg == g && vt != t);
            }
        }
        SpendOut::Rejected => {
            assert_eq!(post_core, pre);
            assert!(pushed.is_none());
        }
    }
    assert!(inv(&post_core, &post_hist));
}

/// RELEASE: only from a bound, non-contested record and only with a valid proof; exactly TLA+
/// `Release(w, s)`; votes unchanged; `gen + 1` cannot overflow; `inv` preserved.
#[kani::proof]
#[kani::unwind(5)]
fn release_refines_tla_and_preserves_invariant() {
    let exists: bool = kani::any();
    let pre = if exists { any_core() } else { Core::default() };
    let hist = if exists { Hist::any() } else { Hist::EMPTY };
    kani::assume(inv(&pre, &hist));
    let frozen: bool = kani::any();
    let proof_ok: bool = kani::any();
    let (out, post) =
        model_rust::release_core(if exists { Some(pre) } else { None }, frozen, proof_ok);
    let post_core = post.unwrap_or_default();
    match out {
        Ok(g) => {
            assert!(proof_ok && !frozen && exists);
            assert!(pre.tid.is_some() && pre.tid != Some(CONTESTED));
            assert_eq!(tla::release(alpha(&pre), proof_ok), Some(alpha(&post_core)));
            assert_eq!(g, post_core.gen);
        }
        Err(()) => assert_eq!(post_core, pre),
    }
    assert!(inv(&post_core, &hist));
}

// ------------------------------------- contested RELEASE and lone survivor (real pure rules)
//
// `witness.rs` keeps the generation / abstention arithmetic of a contested RELEASE and the
// "top of the evidence" test of `lone_survivor` in small pure functions (`after_kills`,
// `skip_own_votes`, `abstains_at`, `votes_not_above`, `lone_top`), which `release_inner`,
// `sealed_candidate` and `lone_survivor` call. These harnesses check THOSE functions against the
// TLA+ guards of formal/SigilRotProofs.tla (`ReleaseCand`/`CandGenOK`, `ResolveTop`, `ResolveOK`,
// `LoneLocal`, `LoneSurvivor`). What stays outside the proofs: classifying the log into live and
// dead bindings (`classify_evidence`, needs signatures and Json), `proves_dead`, `verify_seal`;
// those are covered by the tests, the BFS (contested initial state) and the TLA+ models.
//
// Bounds: generations are any i128 in [0, 2^62] (`any_gen`); lists have at most `K = 3` entries
// (a symbolic length and symbolic elements); tids are `u8` (equality is all the rules use).
// The rules fold over their lists, so a counterexample in a longer list would already show with
// the at most three entries a clause compares (pairwise clauses need two); this generalisation
// is an informal argument.

use sigil_witness::witness::{abstains_at, after_kills, lone_top, skip_own_votes, votes_not_above};

const K: usize = 3;

fn any_len() -> usize {
    let n: usize = kani::any();
    kani::assume(n <= K);
    n
}

fn any_gens() -> ([i128; K], usize) {
    let mut a = [0i128; K];
    for x in a.iter_mut() {
        *x = any_gen();
    }
    (a, any_len())
}

/// `lone_top` is exactly `LoneLocal`'s second conjunct: every other logged bind `b2 # b` has
/// `b2[1] < b[1]`, or `Sealed(s, b[1], b[2]) /\ b2[1] = b[1]`.
#[kani::proof]
#[kani::unwind(5)]
fn lone_top_is_lone_local() {
    let (g, t): (i128, u8) = (any_gen(), kani::any());
    let sealed: bool = kani::any();
    let mut binds = [(0i128, 0u8); K];
    for b in binds.iter_mut() {
        *b = (any_gen(), kani::any());
    }
    let n = any_len();
    let got = lone_top(g, &t, sealed, binds[..n].iter().map(|(g2, t2)| (*g2, t2)));
    let spec = binds[..n]
        .iter()
        .all(|&(g2, t2)| (g2, t2) == (g, t) || g2 < g || (sealed && g2 == g));
    assert_eq!(got, spec);
}

/// `votes_not_above` is `ResolveOK` / `LoneLocal`'s third conjunct (`\A o \in Own: o[1] <= b[1]`),
/// and a vote whose generation cannot be read makes it fail (closed).
#[kani::proof]
#[kani::unwind(5)]
fn votes_not_above_is_resolve_ok() {
    let g = any_gen();
    let mut v = [None::<i128>; K];
    for x in v.iter_mut() {
        if kani::any() {
            *x = Some(any_gen());
        }
    }
    let n = any_len();
    let got = votes_not_above(g, v[..n].iter().copied());
    let spec = v[..n].iter().all(|x| matches!(x, Some(vg) if *vg <= g));
    assert_eq!(got, spec);
}

/// `abstains_at` is the spec's `\E o \in Own(w, s) : o[1] = b[1] /\ o[2] # b[2]` for readable
/// votes; an unreadable tid counts as another tid, an unreadable generation never matches.
#[kani::proof]
#[kani::unwind(5)]
fn abstains_at_is_spec_abst() {
    let (g, t): (i128, u8) = (any_gen(), kani::any());
    let mut v = [(0i128, 0u8); K];
    for x in v.iter_mut() {
        *x = (any_gen(), kani::any());
    }
    let n = any_len();
    let got = abstains_at(g, &t, v[..n].iter().map(|(vg, vt)| (Some(*vg), Some(vt))));
    assert_eq!(got, v[..n].iter().any(|&(vg, vt)| vg == g && vt != t));
    // An unreadable vote: no generation never matches; no tid at `g` always abstains.
    assert!(!abstains_at(g, &t, [(None, Some(&t)), (None, None)]));
    assert!(abstains_at(g, &t, [(Some(g), None)]));
}

/// `after_kills` composes `ReleaseCand`'s generation guard (`CandGenOK`: `ng >= g0`,
/// `ng > c[1]`) over the killed candidates: the result is the least generation that is at least
/// the old one and above every killed candidate's, and the running result after each kill
/// (the intermediate `ng` of the spec's one-candidate-at-a-time steps) is itself admissible.
#[kani::proof]
#[kani::unwind(5)]
fn after_kills_composes_release_cand() {
    let gen = any_gen();
    let (c, n) = any_gens();
    let r = after_kills(gen, c[..n].iter().copied());
    assert!(r >= gen);
    assert!(c[..n].iter().all(|&g| r > g));
    // Least: it is the old generation or some killed generation + 1.
    assert!(r == gen || c[..n].iter().any(|&g| r == g + 1));
    // Step by step: ng_i = after_kills of the first i kills is admissible for kill i.
    let mut prev = gen;
    for i in 0..n {
        let ng = after_kills(gen, c[..=i].iter().copied());
        assert!(ng >= prev && ng > c[i]);
        prev = ng;
    }
    assert_eq!(prev, if n == 0 { gen } else { r });
}

/// The unbound outcome of a contested RELEASE (every candidate dead, no seal, no lone survivor):
/// `skip_own_votes(after_kills(..))` satisfies the LAST `ReleaseCand` step's extra guard
/// (`rest = {} => \A o \in Own : o[1] < ng`) as well as `CandGenOK`'s other two clauses.
#[kani::proof]
#[kani::unwind(5)]
fn contested_release_unbound_gen_is_release_cand() {
    let gen = any_gen();
    let (c, n) = any_gens();
    let (own, m) = any_gens();
    let after = after_kills(gen, c[..n].iter().copied());
    let ng = skip_own_votes(after, own[..m].iter().copied());
    assert!(ng >= gen);
    assert!(c[..n].iter().all(|&g| ng > g));
    assert!(own[..m].iter().all(|&o| o < ng));
    // Never lifted further than needed.
    assert!(ng == after || own[..m].iter().any(|&o| ng == o + 1));
    // With nothing voted the generation is unchanged by this step.
    assert_eq!(skip_own_votes(after, []), after);
}

/// `sealed_candidate`'s `top <= g + 1` together with `votes_not_above(g)` is exactly
/// `ResolveTop /\ ResolveOK` of `ResolveContested(w, s, b)`: every other candidate `c` (the
/// killed ones) has `c[1] <= b[1]`, the record's generation is at most `b[1] + 1`, and the key's
/// own votes are at most at `b[1]`.
#[kani::proof]
#[kani::unwind(5)]
fn seal_top_is_resolve_top_and_ok() {
    let gen = any_gen();
    let g = any_gen();
    let (killed, n) = any_gens();
    let (own, m) = any_gens();
    let top = after_kills(gen, killed[..n].iter().copied());
    let got = top <= g + 1 && votes_not_above(g, own[..m].iter().map(|&o| Some(o)));
    let resolve_top = killed[..n].iter().all(|&c| c <= g) && gen <= g + 1;
    let resolve_ok = own[..m].iter().all(|&o| o <= g);
    assert_eq!(got, resolve_top && resolve_ok);
}

/// `LoneSurvivor(w, s, b)` end to end on the record fields it writes: from a contested record
/// (vote `None`, as `ContestedSilent` says) bound to `b = (g, t)` with the rule's guards
/// (`lone_top`, `votes_not_above`) satisfied, the new record has `gen = g`, `tid = t` and
/// `abstain = \E o : o[1] = g /\ o[2] # t`; every vote the key ever cast is then at or below `g`,
/// one at `g` for another tid forces abstention, and from that record `spend_core` can never
/// append a second tid at a generation where the history has another one.
#[kani::proof]
#[kani::unwind(5)]
fn lone_survivor_binding_never_equivocates() {
    let (g, t): (i128, u8) = (any_gen(), kani::any());
    kani::assume(t < 6);
    let sealed: bool = kani::any();
    let mut binds = [(0i128, 0u8); K];
    for b in binds.iter_mut() {
        *b = (any_gen(), kani::any());
    }
    let n = any_len();
    let mut own = [(0i128, 0u8); K];
    for o in own.iter_mut() {
        *o = (any_gen(), kani::any());
        kani::assume(o.1 < 6);
    }
    let m = any_len();
    let top = lone_top(g, &t, sealed, binds[..n].iter().map(|(g2, t2)| (*g2, t2)));
    let own_ok = votes_not_above(g, own[..m].iter().map(|&(vg, _)| Some(vg)));
    kani::assume(top && own_ok); // the guards of `lone_survivor`
    kani::assume(g < GEN_LIMIT); // a binding's generation passed `authorises`
    let abstain = abstains_at(g, &t, own[..m].iter().map(|(vg, vt)| (Some(*vg), Some(vt))));
    let post = Core {
        gen: g,
        tid: Some(t as Tid),
        vote: None,
        abstain,
    };
    // Every vote of the key is at or below the new generation; one at it for another tid
    // is the reason for abstention.
    for &(vg, vt) in &own[..m] {
        assert!(vg <= post.gen);
        if vg == g && vt != t {
            assert!(post.abstain);
        }
    }
    // From the record, any later SPEND is a stutter or a vote that equivocates with nothing:
    // no vote is created at `g` while an earlier vote at `g` names another tid.
    let g2 = any_gen();
    let t2: Tid = kani::any();
    kani::assume(t2 < 6);
    kani::cover!(abstain, "an earlier vote for another tid at g");
    kani::cover!(
        m > 0 && !abstain,
        "earlier votes, none for another tid at g"
    );
    let (out, _, pushed) =
        model_rust::spend_core(Some(post), true, kani::any(), kani::any(), g2, t2);
    kani::cover!(pushed.is_some(), "a later SPEND signs a fresh vote");
    kani::cover!(
        matches!(out, SpendOut::Vote(_)),
        "a later SPEND returns a vote"
    );
    if let Some((pg, pt)) = pushed {
        assert!(own[..m].iter().all(|&(vg, vt)| vg != pg || vt as Tid == pt));
    }
    if let SpendOut::Vote((vg, vt)) = out {
        // A returned vote is for the bound tid at the bound generation.
        assert_eq!((vg, vt), (g, t as Tid));
    }
}

// ------------------------------------------------------------------- votes_of_seal (real)

/// `proofs::votes_of_seal` never lets an entry override the seal's
/// constellation/version/sigil/gen/tid, keeps the entry's witness/time/sig, and refuses an
/// entry that is not exactly `{witness, time, sig}`. Every key SHAPE of one entry is checked:
/// each subset of the three own keys, with no extra key or with any one of the five seal fields
/// as an extra key (the override attack of the reference's old `dict(common, **entry)`), i.e.
/// 8 x 6 = 48 shapes. All values are symbolic integers. (Symbolic key names, or a symbolic
/// number of entries, did not finish within 40 minutes: BTreeMap code with symbolic keys is too
/// expensive for CBMC. Entries are rebuilt independently of each other, so one entry suffices
/// for the override property.)
fn check_votes_of_seal_shape(mask: u8, extra: usize) {
    const COMMON: [&str; 5] = ["constellation", "version", "sigil", "gen", "tid"];
    const OWN: [&str; 3] = ["witness", "time", "sig"];
    let mut seal = Map::new();
    for k in COMMON {
        seal.insert(k.to_string(), Json::Int(kani::any::<i8>() as i128));
    }
    let mut e = Map::new();
    for (i, k) in OWN.iter().enumerate() {
        if mask & (1 << i) != 0 {
            e.insert(k.to_string(), Json::Int(kani::any::<i8>() as i128));
        }
    }
    if extra < COMMON.len() {
        e.insert(
            COMMON[extra].to_string(),
            Json::Int(kani::any::<i8>() as i128),
        );
    }
    let entry = Json::Obj(e);
    seal.insert("votes".into(), Json::Arr(vec![entry.clone()]));
    let seal = Json::Obj(seal);
    let exact = mask == 0b111 && extra == COMMON.len();
    match sigil_witness::proofs::votes_of_seal(&seal) {
        Some(vs) => {
            assert!(
                exact,
                "accepted an entry that is not exactly {{witness, time, sig}}"
            );
            assert_eq!(vs.len(), 1);
            for k in COMMON {
                assert_eq!(vs[0].get(k), seal.get(k));
            }
            for k in OWN {
                assert_eq!(vs[0].get(k), entry.get(k));
            }
        }
        None => assert!(!exact, "refused a well-formed entry"),
    }
}

macro_rules! vos_harnesses {
    ($($name:ident: $mask:expr;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(8)]
            fn $name() {
                for extra in 0..6 {
                    check_votes_of_seal_shape($mask, extra);
                }
            }
        )*
    };
}

vos_harnesses! {
    votes_of_seal_shapes_own_none: 0b000;
    votes_of_seal_shapes_own_w: 0b001;
    votes_of_seal_shapes_own_t: 0b010;
    votes_of_seal_shapes_own_wt: 0b011;
    votes_of_seal_shapes_own_s: 0b100;
    votes_of_seal_shapes_own_ws: 0b101;
    votes_of_seal_shapes_own_ts: 0b110;
    votes_of_seal_shapes_own_wts: 0b111;
}

// ----------------------------------------------------- lock evaluation monotonicity (real)

fn time_leaf() -> Json {
    let mut m = Map::new();
    match kani::any::<u8>() % 4 {
        0 => {
            m.insert("op".into(), Json::str("after"));
            m.insert("t".into(), Json::Int(kani::any::<i64>() as i128));
        }
        1 => {
            m.insert("op".into(), Json::str("before"));
            m.insert("t".into(), Json::Int(kani::any::<i64>() as i128));
        }
        2 => {
            m.insert("op".into(), Json::str("never"));
        }
        _ => {
            // A signature that is absent from the unlock: false, no cryptography reached.
            m.insert("op".into(), Json::str("sig"));
            m.insert("pk".into(), Json::str("p"));
        }
    }
    Json::Obj(m)
}

fn combinator(children: Vec<Json>) -> Json {
    let mut m = Map::new();
    m.insert(
        "op".into(),
        Json::str(if kani::any() { "all" } else { "any" }),
    );
    m.insert("of".into(), Json::Arr(children));
    Json::Obj(m)
}

/// Stub for `crypto::signing_message` (canonical encoding and hashing of the unlock message,
/// which dominates CBMC's cost). Sound here because `lock_eval_monotone_in_time` gives the unlock
/// no signatures, preimages or equivocations, so the message is never verified against anything:
/// the only consumer of its value is `Ctx::has_sig`, which looks `sigs` up first and finds none.
fn stub_signing_message(_tag: &str, _obj: &Json) -> Vec<u8> {
    Vec::new()
}

/// The claim `Witness::spend` relies on to evaluate a lock once ("the lock language is
/// monotone"): for the REAL `locks::evaluate`, a lock that holds at some clock also holds with
/// time conditions ignored. Bounded: locks of depth <= 2 with <= 2 children per combinator over
/// after/before/never/sig leaves, any i64 times and clock.
///
/// DOES NOT COMPLETE (docs/VERIFY_RUST.md section 2): the earlier attempts ran past 600 s; with
/// `signing_message` stubbed, the shape fixed and the lock leaked it still had no verdict after
/// 700 s for a single leaf (CBMC unrolls `Json`'s recursive drop glue, the `HashMap`s and
/// `RefCell`s of `Ctx` and `well_formed`), and one run of the all-shapes version below was killed
/// for memory. `time_leaves_are_monotone` proves the part that mentions the clock, on the real
/// code; the exhaustive check of section 3.2 covers whole locks.
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(sigil_witness::crypto::signing_message, stub_signing_message)]
fn lock_eval_monotone_in_time() {
    let lock = if kani::any() {
        time_leaf()
    } else {
        let a = if kani::any() {
            time_leaf()
        } else {
            combinator(vec![time_leaf(), time_leaf()])
        };
        let b = time_leaf();
        if kani::any() {
            combinator(vec![a])
        } else {
            combinator(vec![a, b])
        }
    };
    let mut u = Map::new();
    u.insert("expires".into(), Json::Int(0));
    let unlock = Json::Obj(u);
    let now = kani::any::<i64>() as i128;
    let at_now = sigil_witness::locks::evaluate(&lock, &unlock, "s", "t", Some(now), false);
    let untimed = sigil_witness::locks::evaluate(&lock, &unlock, "s", "t", None, false);
    assert!(!at_now || untimed);
}

/// The two clock-dependent leaves of the REAL evaluator (`locks::time_after`, `time_before`,
/// the only code through which `now` reaches a verdict): whatever holds at a clock holds with the
/// clock ignored, for every i128 time and clock, and with no clock both always hold. Together
/// with `lock_eval_monotone_*` (whole evaluator, small shapes) and the structural argument that
/// `all`/`any` are monotone in their children and every other leaf ignores `now`, this is the
/// monotonicity claim. The structural step is an informal argument, not a proof.
#[kani::proof]
fn time_leaves_are_monotone() {
    let (now, t): (i128, i128) = (kani::any(), kani::any());
    use sigil_witness::locks::{time_after, time_before};
    assert!(!time_after(Some(now), t) || time_after(None, t));
    assert!(!time_before(Some(now), t) || time_before(None, t));
    assert!(time_after(None, t) && time_before(None, t));
    assert_eq!(time_after(Some(now), t), now >= t);
    assert_eq!(time_before(Some(now), t), now < t);
}

// ------------------------------------------------------------ JSON parser panic freedom (real)
//
// `json::parse` first runs `std::str::from_utf8`: input that is not UTF-8 is an `Err` before any
// of our code looks at it. So panic freedom for every byte string of a given length is the same
// as panic freedom for every VALID UTF-8 string of that length (plus std's own `from_utf8`,
// which is not ours to prove). The harnesses generate valid UTF-8 directly, as a sequence of
// symbolic `char`s (one to four bytes each), instead of symbolic bytes that CBMC has to push
// through the UTF-8 validator (which, with the integer and string code behind it, is what made
// the byte-array formulation run out of memory).

/// Up to `C` symbolic chars (a symbolic count), encoded; total length at most `N` bytes. Returns
/// the buffer and its length. `.`, `e` and `E` are excluded: no float is parsed (float parsing
/// and printing are out of Kani's reach and are covered by fuzzing and the Python differential).
fn any_utf8<const N: usize, const C: usize>() -> ([u8; N], usize) {
    let mut buf = [0u8; N];
    let mut len = 0usize;
    let n: usize = kani::any();
    kani::assume(n <= C);
    for i in 0..C {
        if i >= n {
            break;
        }
        let c: char = kani::any();
        kani::assume(c != '.' && c != 'e' && c != 'E');
        let w = c.len_utf8();
        kani::assume(len + w <= N);
        c.encode_utf8(&mut buf[len..len + w]);
        len += w;
    }
    (buf, len)
}

/// Stub for `f64::from_str`, which `json::parse` calls only for a number that contained `.`, `e`
/// or `E`. The inputs of these harnesses contain none of them, so the call must be unreachable:
/// the stub panics, which Kani reports as a failure if the call can be reached at all. (This
/// makes "no float is parsed" a checked fact of the proof, not an assumption.)
fn stub_f64_from_str(_s: &str) -> Result<f64, std::num::ParseFloatError> {
    panic!("a float was parsed although the input has no '.', 'e' or 'E'")
}

/// `json::parse` never panics on any valid-UTF-8 input of up to 4 bytes without `.`, `e`, `E`
/// (equivalently, on any byte input of up to 4 bytes that is valid UTF-8; the rest is std's).
/// The old formulation (symbolic bytes, N = 7 and N = 4) timed out or ran out of memory.
#[kani::proof]
#[kani::unwind(7)]
#[kani::stub(<f64 as std::str::FromStr>::from_str, stub_f64_from_str)]
fn parse_no_panic_4() {
    let (buf, len) = any_utf8::<4, 4>();
    let _ = sigil_witness::json::parse(&buf[..len]);
}

/// The string-escape path: `"\u` followed by up to 5 more bytes of valid UTF-8 (at most 5 chars).
/// Written to find bug 1 (fixed): `Parser::hex4` sliced a `str` inside a multi-byte character,
/// e.g. `"\u111` followed by `é`: such a character can appear at any position of the four
/// escape digits here. With the fix this is SUCCESSFUL.
#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(<f64 as std::str::FromStr>::from_str, stub_f64_from_str)]
fn parse_unicode_escape_finds_bug_1() {
    let (tail, len) = any_utf8::<5, 5>();
    let mut input = [0u8; 8];
    input[..3].copy_from_slice(b"\"\\u");
    input[3..3 + len].copy_from_slice(&tail[..len]);
    let _ = sigil_witness::json::parse(&input[..3 + len]);
}
