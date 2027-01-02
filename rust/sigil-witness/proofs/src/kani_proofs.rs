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
use sigil_witness::locks::{eval_tree, Node};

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
// `LoneLocal`, `LoneSurvivor`). What the log entries mean once checked, and the choice among the
// outcomes, are proved further down. What stays outside the proofs: the checks themselves (the
// first pass of `classify_evidence`, `proves_dead`, `verify_seal`: signatures and Json), covered
// by the tests and the TLA+ models.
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

// ------------------------------------------- votes_of_seal: the field rule, every key set (real)

/// The keys a seal or an entry can have in this model: the five common fields, the entry's own
/// three, and two other names (the functions only compare names with those eight).
const KEYS: [&str; 10] = [
    "constellation",
    "version",
    "sigil",
    "gen",
    "tid",
    "witness",
    "time",
    "sig",
    "x",
    "y",
];

/// An object over [`KEYS`], in place of the shipped `Map`: each key present or not.
#[derive(Clone, Default)]
struct ArrayObject([Option<u8>; KEYS.len()]);

impl ArrayObject {
    fn any() -> ArrayObject {
        ArrayObject(std::array::from_fn(|_| {
            kani::any::<bool>().then(kani::any::<u8>)
        }))
    }
    fn slot(key: &str) -> usize {
        let mut i = 0;
        while KEYS[i] != key {
            i += 1; // a key outside KEYS fails the bounds check
        }
        i
    }
}

impl sigil_witness::proofs::Fields for ArrayObject {
    type Value = u8;
    fn field(&self, key: &str) -> Option<&u8> {
        self.0[Self::slot(key)].as_ref()
    }
    fn count(&self) -> usize {
        self.0.iter().filter(|v| v.is_some()).count()
    }
    fn set(&mut self, key: &str, value: u8) {
        self.0[Self::slot(key)] = Some(value);
    }
    fn each(&self) -> impl Iterator<Item = (&str, &u8)> {
        KEYS.iter()
            .zip(&self.0)
            .filter_map(|(k, v)| v.as_ref().map(|v| (*k, v)))
    }
}

/// `proofs::{seal_common, seal_entry_vote}`, which `votes_of_seal` is made of, for every seal
/// and entry over [`KEYS`] (each key present or not, any value): the common fields are the
/// seal's five or nothing; an entry gives a vote iff its keys are exactly `{witness, time,
/// sig}`, and that vote is the seal's five fields and the entry's three, so no entry overrides
/// a seal field. The loop of `votes_of_seal` over the entries, its `as_obj` / `as_arr` checks
/// and the shipped `Map` are not part of this (tests/votes_of_seal_exhaustive.rs).
#[kani::proof]
#[kani::unwind(15)]
fn seal_entry_never_overrides_a_seal_field() {
    use sigil_witness::proofs::{seal_common, seal_entry_vote};
    let seal = ArrayObject::any();
    let entry = ArrayObject::any();
    let common = seal_common(&seal);
    assert_eq!(common.is_some(), (0..5).all(|i| seal.0[i].is_some()));
    let Some(common) = common else { return };
    for i in 0..KEYS.len() {
        assert_eq!(common.0[i], if i < 5 { seal.0[i] } else { None });
    }
    let exact = (0..KEYS.len()).all(|i| entry.0[i].is_some() == (5..8).contains(&i));
    let vote = seal_entry_vote(&common, &entry);
    assert_eq!(vote.is_some(), exact);
    if let Some(v) = vote {
        for i in 0..KEYS.len() {
            let want = match i {
                0..=4 => seal.0[i],
                5..=7 => entry.0[i],
                _ => None,
            };
            assert_eq!(v.0[i], want);
        }
        kani::cover!(true, "an entry is accepted");
    }
}

// ----------------------------------------------- verify_seal: which signers count (real)

/// One vote under the signature model: whether it is complete and its key and signature decode,
/// and whether that signature verifies.
#[derive(Clone, Copy)]
struct ModelVote {
    complete: bool,
    valid: bool,
}

/// `proofs::valid_signers`, the tally of `counted_witnesses` (so of `verify_seal` and of a
/// votes-kind death proof): a signer is counted exactly once if some vote of it is complete and
/// verifies, and not otherwise, whatever the order of good and bad votes. 3 signers of 1 to 3
/// votes each. The signature model: each vote's outcome is a free boolean, and a batch
/// verification answers for each signature what a single one would (`verify_many` checks each
/// alone when the batch fails; that a passing batch agrees with single verification is
/// Ed25519's, not proved).
#[kani::proof]
#[kani::unwind(5)]
fn verify_seal_counts_exactly_the_validly_signed() {
    check_valid_signers::<3>();
}

/// The same for 0, 1 and 2 signers (one concrete number at a time: with a symbolic number of
/// groups CBMC runs out of memory), so that with the harness above every grouping of up to 3
/// signers that `group_votes` can produce from 3 votes is covered.
#[kani::proof]
#[kani::unwind(5)]
fn valid_signers_counts_exactly_for_fewer_signers() {
    check_valid_signers::<0>();
    check_valid_signers::<1>();
    check_valid_signers::<2>();
}

fn check_valid_signers<const G: usize>() {
    let votes: [[ModelVote; 3]; 3] = std::array::from_fn(|_| {
        std::array::from_fn(|_| ModelVote {
            complete: kani::any(),
            valid: kani::any(),
        })
    });
    let lens: [usize; 3] = std::array::from_fn(|_| {
        let n: usize = kani::any();
        kani::assume(n >= 1 && n <= 3);
        n
    });
    let groups: [(usize, &[ModelVote]); G] = std::array::from_fn(|i| (i, &votes[i][..lens[i]]));
    let mut counted = [0u8; 3];
    sigil_witness::proofs::valid_signers(
        &groups,
        |v: &ModelVote| v.complete.then_some(v.valid),
        |checks: &[bool]| checks.to_vec(),
        |ok| ok,
        |i: usize| counted[i] += 1,
    );
    for i in 0..3 {
        let some_valid = (0..lens[i]).any(|j| votes[i][j].complete && votes[i][j].valid);
        assert_eq!(counted[i], (i < G && some_valid) as u8);
    }
    kani::cover!(
        G == 0 || (counted[0] == 1 && !votes[0][0].valid),
        "counted by a later vote"
    );
}

// ------------------------------------- verify_seal by composition: the other steps (real)
//
// `verify_seal` = `seal_verdict(votes_of_seal(seal), counted_witnesses)`, where `votes_of_seal`
// is `seal_common`, then `collect_votes` of `seal_entry_vote` over the entries, and
// `counted_witnesses` is `tally` = `group_votes` over `ballot_of`, then `valid_signers`. Each of
// those is a shipped function with a harness here or above. They are generic in what CBMC cannot
// handle (`Json`, `Map`, `String`, `HashMap`, signatures), so a harness over abstract values
// speaks about the shipped instance too (the generic code cannot look into them).

use sigil_witness::proofs::{
    ballot_of, collect_votes, group_votes, seal_verdict, tally, Ballot, Groups,
};

/// The loop of `votes_of_seal`, for any step: up to 4 entries, each abstracted to what the step
/// makes of it (a vote or a refusal). `Some` exactly if no entry is refused, and then `push` got
/// every entry's vote, once, in order.
#[kani::proof]
#[kani::unwind(6)]
fn collect_votes_is_every_step_in_order() {
    let entries: [Option<u8>; 4] = kani::any();
    let n: usize = kani::any();
    kani::assume(n <= 4);
    let mut out = [0u8; 4];
    let mut len = 0;
    let got = collect_votes(
        &entries[..n],
        |e| *e,
        |v| {
            out[len] = v;
            len += 1;
        },
    );
    assert_eq!(got.is_some(), entries[..n].iter().all(Option::is_some));
    if got.is_some() {
        assert_eq!(len, n);
        for i in 0..n {
            assert_eq!(Some(out[i]), entries[i]);
        }
    }
    kani::cover!(got.is_some() && n == 4, "four entries accepted");
}

/// The membership and conviction step: a vote is inconsistent with the set unless it names a
/// constellation, a version and a signer and the first two are the set's; it is `Of` its signer
/// exactly if that key is a member and not convicted. Strings are one symbolic letter (only
/// equality is used), versions any i128.
#[kani::proof]
#[kani::unwind(4)]
fn ballot_needs_membership_and_no_conviction() {
    let letter = || {
        let b: &'static [u8; 1] = if kani::any() { b"a" } else { b"b" };
        unsafe { std::str::from_utf8_unchecked(b) }
    };
    let (cid, c, pk) = (letter(), letter(), letter());
    let (version, v): (i128, i128) = (kani::any(), kani::any());
    let (has_c, has_v, has_pk): (bool, bool, bool) = (kani::any(), kani::any(), kani::any());
    let (member, convicted): (bool, bool) = (kani::any(), kani::any());
    let got = ballot_of(
        has_c.then_some(c),
        has_v.then_some(v),
        has_pk.then_some(pk),
        (cid, version),
        |k| {
            assert_eq!(k, pk);
            member
        },
        |k| {
            assert_eq!(k, pk);
            convicted
        },
    );
    if !(has_c && has_v && has_pk && c == cid && v == version) {
        assert_eq!(got, Ballot::Inconsistent);
    } else if member && !convicted {
        assert_eq!(got, Ballot::Of(pk));
    } else {
        assert_eq!(got, Ballot::Ineligible);
    }
    kani::cover!(matches!(got, Ballot::Of(_)), "an eligible vote");
}

/// The votes and signers of the grouping and composed harnesses.
const BALLOTS: usize = 3;

#[derive(Clone, Copy)]
struct Indices {
    at: [usize; BALLOTS],
    len: usize,
}

impl AsRef<[usize]> for Indices {
    fn as_ref(&self) -> &[usize] {
        &self.at[..self.len]
    }
}

/// `Groups` over arrays, in place of the shipped `Vec` with a `HashMap` index.
struct ArrayGroups {
    of: [(u8, Indices); BALLOTS],
    len: usize,
}

impl ArrayGroups {
    fn new() -> ArrayGroups {
        let none = Indices {
            at: [0; BALLOTS],
            len: 0,
        };
        ArrayGroups {
            of: [(0, none); BALLOTS],
            len: 0,
        }
    }
}

impl Groups<u8> for ArrayGroups {
    type Votes = Indices;
    fn add(&mut self, signer: u8, vote: usize) {
        let mut i = 0;
        while i < self.len && self.of[i].0 != signer {
            i += 1;
        }
        if i == self.len {
            self.of[i].0 = signer;
            self.len += 1;
        }
        let votes = &mut self.of[i].1;
        votes.at[votes.len] = vote;
        votes.len += 1;
    }
    fn all(&self) -> &[(u8, Indices)] {
        &self.of[..self.len]
    }
}

fn any_ballot() -> Ballot<u8> {
    let k: u8 = kani::any();
    kani::assume((k as usize) < BALLOTS);
    match kani::any::<u8>() % 3 {
        0 => Ballot::Inconsistent,
        1 => Ballot::Ineligible,
        _ => Ballot::Of(k),
    }
}

/// The grouping step, for every ballot of up to 3 votes by up to 3 signers: consistent exactly
/// if no vote is inconsistent, and then the groups are the distinct eligible signers, each with
/// all of its votes, in order, and no other: what `valid_signers` (and its harness above) takes.
#[kani::proof]
#[kani::unwind(5)]
fn group_votes_groups_eligible_votes_by_signer() {
    let ballots: [Ballot<u8>; BALLOTS] = std::array::from_fn(|_| any_ballot());
    let n: usize = kani::any();
    kani::assume(n <= BALLOTS);
    let mut groups = ArrayGroups::new();
    let consistent = group_votes(n, |i| ballots[i], &mut groups);
    assert_eq!(
        consistent,
        ballots[..n].iter().all(|b| *b != Ballot::Inconsistent)
    );
    if !consistent {
        return;
    }
    let all = groups.all();
    for k in 0..BALLOTS as u8 {
        let mut want = [0usize; BALLOTS];
        let mut w = 0;
        for i in 0..n {
            if ballots[i] == Ballot::Of(k) {
                want[w] = i;
                w += 1;
            }
        }
        let mut found = 0;
        for (signer, votes) in all {
            if *signer == k {
                found += 1;
                assert_eq!(votes.as_ref().len(), w);
                for j in 0..w {
                    assert_eq!(votes.as_ref()[j], want[j]);
                }
            }
        }
        assert_eq!(found, (w > 0) as usize);
    }
    kani::cover!(all.len() == 2, "two signers");
}

/// The threshold step: accepted exactly if there are votes, their tally succeeded, and the
/// signers counted are a quorum of the members, for every count and every member number.
#[kani::proof]
fn seal_verdict_needs_a_quorum() {
    let votes: Option<()> = kani::any::<bool>().then_some(());
    let tallied: Option<(usize, usize)> = kani::any();
    let got = seal_verdict(votes, |()| tallied);
    let want = votes.is_some()
        && matches!(tallied, Some((counted, members)) if counted >= quorum(members));
    assert_eq!(got, want);
    kani::cover!(got, "a quorum");
}

/// One run of the shape of `verify_seal` over three entries: `who[i]` is `None` for a vote of no
/// eligible member, else its signer; `refused` an entry that gives no vote, if any. The signature
/// outcomes and the member number are free.
fn check_composition(who: [Option<u8>; BALLOTS], refused: Option<usize>) {
    let outcomes: [ModelVote; BALLOTS] = std::array::from_fn(|_| ModelVote {
        complete: kani::any(),
        valid: kani::any(),
    });
    // Entries are indices: the ballots stay concrete for CBMC, the outcomes are looked up.
    let entries: [Option<usize>; BALLOTS] =
        std::array::from_fn(|i| (refused != Some(i)).then_some(i));
    let members: usize = kani::any();
    let mut votes = [0usize; BALLOTS];
    let mut len = 0;
    let collected = collect_votes(
        &entries,
        |e| *e,
        |v| {
            votes[len] = v;
            len += 1;
        },
    );
    assert_eq!(collected.is_some(), refused.is_none());
    let got = seal_verdict(collected, |()| {
        let mut counted = 0;
        let consistent = tally(
            BALLOTS,
            |i| who[votes[i]].map_or(Ballot::Ineligible, Ballot::Of),
            &mut ArrayGroups::new(),
            |i| {
                let v = outcomes[votes[i]];
                v.complete.then_some(v.valid)
            },
            |checks: &[bool]| checks.to_vec(),
            |ok| ok,
            |_| counted += 1,
        );
        consistent.then_some((counted, members))
    });
    let signers = (0..BALLOTS as u8)
        .filter(|&k| {
            (0..BALLOTS).any(|i| who[i] == Some(k) && outcomes[i].complete && outcomes[i].valid)
        })
        .count();
    assert_eq!(got, refused.is_none() && signers >= quorum(members));
    kani::cover!(got || refused.is_some() || signers == 0, "accepted");
}

/// The composition itself, run: `seal_verdict` of `collect_votes` of the entries and `tally` of
/// the votes (real `group_votes`, real `valid_signers`, real `quorum`), the shape of
/// `verify_seal`, over abstract entries (refused, or a vote with any signature outcome) and any
/// member number: accepted iff every entry gives a vote and the eligible members with a complete,
/// verifying vote are a quorum. Three entries, with every way of assigning them to signers
/// (ineligible, or one of up to three members, named in order of first appearance: the tally only
/// compares signers), one concrete assignment at a time (with symbolic ones CBMC runs out of
/// memory), two per harness. An inconsistent vote refuses the whole set: `group_votes_..` above.
macro_rules! composition_harnesses {
    ($($name:ident: $($who:tt $refused:expr),+;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(5)]
            fn $name() {
                $(check_composition(who!$who, $refused);)+
            }
        )*
    };
}

/// `x` for a vote of no eligible member, else its signer.
macro_rules! who {
    ($a:tt $b:tt $c:tt) => {
        [signer!($a), signer!($b), signer!($c)]
    };
}

macro_rules! signer {
    (x) => {
        None
    };
    (a) => {
        Some(0)
    };
    (b) => {
        Some(1)
    };
    (c) => {
        Some(2)
    };
}

composition_harnesses! {
    verify_seal_composition_1: (a b c) None, (a a a) Some(1);
    verify_seal_composition_2: (x x x) None, (x x a) None;
    verify_seal_composition_3: (x a x) None, (a x x) None;
    verify_seal_composition_4: (x a a) None, (a x a) None;
    verify_seal_composition_5: (a a x) None, (x a b) None;
    verify_seal_composition_6: (a x b) None, (a b x) None;
    verify_seal_composition_7: (a a a) None, (a a b) None;
    verify_seal_composition_8: (a b a) None, (a b b) None;
}

// ----------------------------------------------------- lock evaluation monotonicity (real)

// The claim `Witness::spend` relies on to evaluate a lock once ("the lock language is
// monotone"): a lock that holds at some clock also holds with time conditions ignored. It is
// proved on the REAL `locks::eval_tree`, the recursion `locks::evaluate` runs, as the step of a
// structural induction: one `all` or `any` over children whose verdicts (at the clock, and with
// it ignored) are any monotone pair is itself monotone. The base case is every other node
// (`time_leaves_are_monotone`, and a `Fact`, which the clock cannot touch). `evaluate` reads each
// JSON node into a `Node` with a reader that is not given the clock (`Ctx` does not hold it), so
// that reading is the same at every clock. The induction itself, and the reading, are not
// machine-checked here; whole locks through `evaluate` are checked exhaustively to depth 2 by
// tests/locks_exhaustive.rs. (Formulations over JSON locks, and over symbolic `Node` trees of
// depth > 1, did not finish: CBMC cannot fold the recursion's indices through a merged enum.)

/// One combinator over `N` leaves of the given kinds (0 `Fact`, 1 `After`, 2 `Before`), their
/// verdicts, times and the clock symbolic. The kinds are concrete (the harness enumerates them):
/// behind a symbolic `Node` discriminant CBMC cannot see that a leaf never recurses.
fn check_combinator<const N: usize>(all: bool, kinds: [u8; N]) {
    let facts: [bool; N] = kani::any();
    let times: [i128; N] = kani::any();
    const INDEX: [usize; 2] = [1, 2];
    let read = |i: usize| {
        if i == 0 {
            let of = INDEX[..N].iter().copied();
            return if all { Node::All(of) } else { Node::Any(of) };
        }
        match kinds[i - 1] {
            0 => Node::Fact(facts[i - 1]),
            1 => Node::After(times[i - 1]),
            _ => Node::Before(times[i - 1]),
        }
    };
    let now: i128 = kani::any();
    let at_now = eval_tree(0, Some(now), &read);
    let untimed = eval_tree(0, None, &read);
    assert!(!at_now || untimed);
    // And the combinator is what it says, over the children's verdicts at each clock.
    for (clock, got) in [(Some(now), at_now), (None, untimed)] {
        let mut want = all;
        for i in 0..N {
            let v = match kinds[i] {
                0 => facts[i],
                1 => clock.is_none_or(|c| c >= times[i]),
                _ => clock.is_none_or(|c| c < times[i]),
            };
            want = if all { want && v } else { want || v };
        }
        assert_eq!(got, want);
    }
}

/// Every combinator of 0, 1 or 2 leaves (the bound of the lock harness this replaces; a longer
/// list is the same fold), every kind of each.
fn check_combinators(all: bool) {
    check_combinator(all, []);
    for a in 0..3 {
        check_combinator(all, [a]);
        for b in 0..3 {
            check_combinator(all, [a, b]);
        }
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn lock_eval_monotone_in_time_all() {
    check_combinators(true);
}

#[kani::proof]
#[kani::unwind(5)]
fn lock_eval_monotone_in_time_any() {
    check_combinators(false);
}

/// The induction step of "a lock that holds at a clock holds with the clock ignored", on the
/// REAL `locks::eval_node`, which `eval_tree` is made of (`eval_tree(n) = eval_node(read(n),
/// |x| eval_tree(x))`): if every child's verdict satisfies it, so does the node's, for every
/// kind of node, any `i128` times and clock and up to `W` children, each with any pair of
/// verdicts that satisfies the hypothesis. Induction over the (finite) lock then gives it for
/// every lock of that width at any depth; that last step is the usual meta-argument, and a wider
/// `all`/`any` is the same fold. The reader is never given the clock (`Ctx` does not hold it).
#[kani::proof]
#[kani::unwind(10)]
fn lock_eval_monotone_induction_step() {
    use sigil_witness::locks::eval_node;
    const W: usize = 8;
    let at_now: [bool; W] = kani::any();
    let untimed: [bool; W] = kani::any();
    for i in 0..W {
        kani::assume(!at_now[i] || untimed[i]); // the induction hypothesis
    }
    let n: usize = kani::any();
    kani::assume(n <= W);
    let node = match kani::any::<u8>() % 5 {
        0 => Node::Fact(kani::any()),
        1 => Node::After(kani::any()),
        2 => Node::Before(kani::any()),
        3 => Node::All(0..n),
        _ => Node::Any(0..n),
    };
    let now: i128 = kani::any();
    let a = eval_node(node.clone(), Some(now), |i| at_now[i]);
    let b = eval_node(node.clone(), None, |i| untimed[i]);
    assert!(!a || b);
    match node {
        Node::All(_) => assert_eq!(a, (0..W).all(|i| i >= n || at_now[i])),
        Node::Any(_) => assert_eq!(a, (0..W).any(|i| i < n && at_now[i])),
        _ => {}
    }
    kani::cover!(a, "holds at the clock");
    kani::cover!(!a && b, "holds only with the clock ignored");
}

/// The two clock-dependent leaves of the REAL evaluator (`locks::time_after`, `time_before`,
/// the only code through which `now` reaches a verdict): whatever holds at a clock holds with the
/// clock ignored, for every i128 time and clock, and with no clock both always hold. Together
/// with `lock_eval_monotone_in_time_{all,any}` (the combinators over them) this is the monotonicity
/// claim.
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

// ------------------------------------------------------------ JSON parser, step by step (real)
//
// `json::parse` is `drive`, the loop of `step`, into the sink that builds the `Json`. `step` does
// not recurse and builds nothing itself, so it can be checked from ANY state. These are on a few
// bytes; further down the step and the loop are checked on input of any length. Inputs are any
// bytes in which every UTF-8 continuation byte follows a non-ASCII byte: a superset of valid
// UTF-8, in which every position that does not hold a continuation byte is where a `str` may be
// cut.

use sigil_witness::json::{escape, number_end, state_ok, step, string_body, Expect, Sink};

fn any_text<const N: usize>() -> ([u8; N], usize) {
    let buf: [u8; N] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= N);
    for i in 0..N {
        if buf[i] & 0xc0 == 0x80 {
            kani::assume(i > 0 && buf[i - 1] >= 0x80);
        }
    }
    (buf, len)
}

fn text(buf: &[u8]) -> &str {
    // Only boundary checks of the `str` are used by the code under test (see above).
    unsafe { std::str::from_utf8_unchecked(buf) }
}

fn boundary_in(s: &str, lo: usize) -> usize {
    let i: usize = kani::any();
    kani::assume(lo <= i && i <= s.len() && s.is_char_boundary(i));
    i
}

/// The number scanner: from any position it ends inside the input, having consumed at least one
/// byte of a number's alphabet (so it ends on a character boundary), or fails inside the input.
#[kani::proof]
#[kani::unwind(9)]
fn json_number_end_stays_in_bounds() {
    let (buf, len) = any_text::<7>();
    let s = &buf[..len];
    let i: usize = kani::any();
    kani::assume(i <= len);
    match number_end(s, i) {
        Ok((j, float)) => {
            assert!(i < j && j <= len);
            for k in i..j {
                assert!(matches!(
                    s[k],
                    b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E'
                ));
            }
            kani::cover!(float && j - i >= 5, "a float with an exponent");
        }
        Err(f) => {
            assert!(i <= f.at && f.at <= len)
        }
    }
}

/// The escape step (where bug 1 was): from the byte after any `\`, on any input of up to 11
/// bytes (a surrogate pair of `\u` escapes), no panic; a character and a later character
/// boundary, or a failure inside the input.
#[kani::proof]
#[kani::unwind(13)]
fn json_escape_never_panics_or_splits_a_character() {
    let (buf, len) = any_text::<11>();
    let s = text(&buf[..len]);
    let i = boundary_in(s, 0);
    match escape(s, i) {
        Ok((c, end)) => {
            assert!(i < end && end <= len && s.is_char_boundary(end));
            kani::cover!(c > '\u{ffff}', "a surrogate pair");
        }
        Err(f) => {
            assert!(i <= f.at && f.at <= len)
        }
    }
}

/// A sink that keeps only what `step` reads back: how many containers are open and whether the
/// innermost is an object. After a `close` the kind of the one outside is unknown, so any.
struct Depth {
    depth: usize,
    object: bool,
}

impl kani::Arbitrary for Depth {
    fn any() -> Depth {
        Depth {
            depth: kani::any(),
            object: kani::any(),
        }
    }
}

impl Sink for Depth {
    fn depth(&self) -> usize {
        self.depth
    }
    fn in_object(&self) -> bool {
        assert!(self.depth > 0);
        self.object
    }
    fn open(&mut self, object: bool) {
        self.depth += 1;
        self.object = object;
    }
    fn close(&mut self) {
        assert!(self.depth > 0);
        self.depth -= 1;
        self.object = kani::any();
    }
    fn null_or_bool(&mut self, _v: Option<bool>) {}
    fn number(&mut self, _text: &str, _float: bool) -> Result<(), &'static str> {
        if kani::any() {
            Ok(())
        } else {
            Err("out of range")
        }
    }
    fn run(&mut self, _run: &str) {}
    fn escaped(&mut self, _c: char) {}
    fn end_string(&mut self, key: bool) {
        assert!(!key || (self.depth > 0 && self.object));
    }
}

/// The string scanner, from just after an opening quote: no panic; it ends just past a `"`, on a
/// character boundary, or fails inside the input. Inputs of up to 8 bytes.
#[kani::proof]
#[kani::unwind(10)]
fn json_string_body_ends_after_a_quote() {
    let (buf, len) = any_text::<8>();
    let s = text(&buf[..len]);
    let i = boundary_in(s, 0);
    let mut sink = Depth {
        depth: 0,
        object: false,
    };
    match string_body(s, i, &mut sink) {
        Ok(end) => {
            assert!(i < end && end <= len && s.is_char_boundary(end));
            assert_eq!(buf[end - 1], b'"');
            kani::cover!(end - i == 8, "a long string");
        }
        Err(f) => {
            assert!(i <= f.at && f.at <= len)
        }
    }
}

fn any_expect() -> Expect {
    match kani::any::<u8>() % 6 {
        0 => Expect::Value,
        1 => Expect::FirstElement,
        2 => Expect::FirstKey,
        3 => Expect::Key,
        4 => Expect::Colon,
        _ => Expect::AfterValue,
    }
}

/// One step of the parser, from ANY state that satisfies the invariant, at any character
/// boundary of any input of up to 6 bytes, with any depth limit and any number of containers
/// open: no panic; it fails inside the input, or completes the text at the top level, or moves
/// strictly forward to a character boundary and keeps the invariant.
#[kani::proof]
#[kani::unwind(8)]
fn json_step_advances_and_keeps_the_invariant() {
    let (buf, len) = any_text::<6>();
    let s = text(&buf[..len]);
    let i = boundary_in(s, 0);
    let max_depth: usize = kani::any();
    kani::assume(max_depth < usize::MAX - 1);
    let mut sink = Depth {
        depth: kani::any(),
        object: kani::any(),
    };
    let expect = any_expect();
    kani::assume(state_ok(expect, &sink, max_depth));
    let before = sink.depth;
    match step(s, i, expect, max_depth, &mut sink) {
        Ok(Some((j, next))) => {
            assert!(i < j && j <= len && s.is_char_boundary(j));
            assert!(state_ok(next, &sink, max_depth));
            kani::cover!(sink.depth > before, "a container opened");
            kani::cover!(sink.depth < before, "a container closed");
            kani::cover!(next == Expect::Colon, "a key");
        }
        Ok(None) => assert!(expect == Expect::AfterValue && before == 0),
        Err(f) => {
            assert!(i <= f.at && f.at <= len)
        }
    }
}

// ------------------------------------------- log-entry classification and release choice (real)
//
// `witness.rs` splits `classify_evidence` into a first pass that runs the checks of every entry
// (Json and signatures, not proved) and records a `Finding` per entry, and `select_evidence`,
// which decides what the findings mean. `release_inner` takes the choice among the outcomes of a
// contested RELEASE from `release_outcome`, and `lone_survivor` its decision from `lone_choice`.
// These harnesses check those three shipped functions.

use sigil_witness::witness::{
    classify_entry, lone_choice, release_outcome, select_evidence, EntryChecks, EntryKind,
    EvidenceIndex, Finding, Release,
};

/// Entries of the classified log. `E` covers every pairwise clause (an entry and the bind, the
/// release it depends on, plus one more competitor for the unverifiable-release cap); the rule
/// for an entry depends on the others only through "some bind/release of this tid exists" and the
/// count of earlier unverifiable releases of it, so longer logs add no new case (an informal
/// argument, as for `K`).
const E: usize = 4;
const TIDS: u8 = 3;

/// `EvidenceIndex` over arrays, in place of the shipped `HashSet`s.
#[derive(Default)]
struct ArrayIndex {
    bound_at: [(i128, u8); E],
    binds: usize,
    dead: [bool; TIDS as usize],
    unverified: [usize; TIDS as usize],
}

impl EvidenceIndex<u8> for ArrayIndex {
    fn bind(&mut self, gen: i128, tid: &u8) {
        self.bound_at[self.binds] = (gen, *tid);
        self.binds += 1;
    }
    fn release(&mut self, tid: &u8) {
        self.dead[*tid as usize] = true;
    }
    fn seal(&mut self, _gen: i128, _tid: &u8) {}
    fn any_bound(&self) -> bool {
        self.binds > 0
    }
    fn bound(&self, tid: &u8) -> bool {
        (0..self.binds).any(|i| self.bound_at[i].1 == *tid)
    }
    fn bound_at(&self, gen: i128, tid: &u8) -> bool {
        (0..self.binds).any(|i| self.bound_at[i] == (gen, *tid))
    }
    fn dead(&self, tid: &u8) -> bool {
        self.dead[*tid as usize]
    }
    fn take_unverified(&mut self, tid: &u8, max: usize) -> bool {
        let n = &mut self.unverified[*tid as usize];
        let take = *n < max;
        *n += usize::from(take);
        take
    }
}

fn any_finding() -> Finding<u8> {
    let t: u8 = kani::any();
    kani::assume(t < TIDS);
    match kani::any::<u8>() % 6 {
        0 => Finding::Junk,
        1 => Finding::Vote {
            member: kani::any(),
        },
        2 => Finding::Bind(any_gen(), t),
        3 => Finding::Seal(any_gen(), t),
        4 => Finding::Release(t),
        _ => Finding::Unverifiable(t),
    }
}

/// `select_evidence` is the retention rule of SPEC §5.4 as `classify_evidence` documents it,
/// entry by entry, whatever the order of the log: binds are kept; a release only of a tid some
/// bind names; a seal only of a `(gen, tid)` some bind names; votes only in `kept` (ADOPT, a
/// bound sigil, or a member); an unverifiable release only in `kept`, only of a bound tid with no
/// verified release, and only the first `max` of each tid. Nothing else is kept.
///
/// One harness per log length `N` (0..=`E`): together they cover every log of up to `E` entries,
/// every entry symbolic (a symbolic length made CBMC run out of memory).
fn check_select_evidence<const N: usize>() {
    let mut log = [const { Finding::<u8>::Junk }; N];
    for f in log.iter_mut() {
        *f = any_finding();
    }
    let voter: bool = kani::any();
    let max: usize = kani::any();
    kani::assume(max <= N); // a larger cap caps nothing in N entries, as max = N
    let out = select_evidence(&log, voter, max, &mut ArrayIndex::default());
    assert_eq!(out.len(), N);
    let bound = |t: u8| {
        log.iter()
            .any(|f| matches!(f, Finding::Bind(_, x) if *x == t))
    };
    for (i, f) in log.iter().enumerate() {
        let (in_log, only_kept) = match *f {
            Finding::Junk => (false, false),
            Finding::Bind(..) => (true, false),
            Finding::Release(t) => (bound(t), false),
            Finding::Seal(g, t) => (
                log.iter()
                    .any(|f| matches!(f, Finding::Bind(bg, x) if *bg == g && *x == t)),
                false,
            ),
            Finding::Vote { member } => (
                false,
                voter || member || log.iter().any(|f| matches!(f, Finding::Bind(..))),
            ),
            Finding::Unverifiable(t) => {
                let dead = log.contains(&Finding::Release(t));
                let earlier = log[..i].iter().filter(|f| *f == &Finding::Unverifiable(t));
                (false, bound(t) && !dead && earlier.count() < max)
            }
        };
        assert_eq!(out[i].log, in_log);
        assert_eq!(out[i].kept, in_log || only_kept);
    }
    kani::cover!(out[0].log, "something kept in the log");
    kani::cover!(out[0].kept && !out[0].log, "something kept outside it");
}

macro_rules! select_evidence_harnesses {
    ($($name:ident: $n:literal;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(6)]
            fn $name() {
                check_select_evidence::<$n>();
            }
        )*
    };
}

select_evidence_harnesses! {
    select_evidence_is_retention_rule_1: 1;
    select_evidence_is_retention_rule_2: 2;
    select_evidence_is_retention_rule_3: 3;
    select_evidence_is_retention_rule_4: 4;
}

/// `lone_choice` is exactly TLA+ `LoneLocal` over the classified evidence: it takes binding `i`
/// iff `i` is the only bind whose tid is not dead, it is the record's candidate, every other bind
/// is below it (or at its generation when a seal settles that), and no own vote is above it.
#[kani::proof]
#[kani::unwind(5)]
fn lone_choice_is_lone_local() {
    let mut binds = [(0i128, 0u8); K];
    for b in binds.iter_mut() {
        *b = (any_gen(), kani::any());
        kani::assume(b.1 < TIDS);
    }
    let n = any_len();
    // `binds` holds each (gen, tid) once (it is a map).
    for i in 0..n {
        for j in 0..i {
            kani::assume(binds[i] != binds[j]);
        }
    }
    let dead: [bool; TIDS as usize] = kani::any();
    let sealed: bool = kani::any(); // a seal of (candidate gen, candidate tid)
    let candidate: (i128, u8) = (any_gen(), kani::any());
    let mut own = [None::<i128>; K];
    for x in own.iter_mut() {
        if kani::any() {
            *x = Some(any_gen());
        }
    }
    let m = any_len();
    let got = lone_choice(
        binds[..n].iter().map(|(g, t)| (*g, t)),
        |t: &u8| dead[*t as usize],
        |g, t: &u8| sealed && (g, *t) == candidate,
        (candidate.0, &candidate.1),
        own[..m].iter().copied(),
    );
    let binds = &binds[..n];
    let ok = |i: usize| {
        let (g, t) = binds[i];
        !dead[t as usize]
            && (0..n).all(|j| j == i || dead[binds[j].1 as usize])
            && (g, t) == candidate
            && binds
                .iter()
                .all(|&(g2, t2)| (g2, t2) == (g, t) || g2 < g || (sealed && g2 == g))
            && own[..m].iter().all(|v| matches!(v, Some(vg) if *vg <= g))
    };
    match got {
        Some(i) => assert!(i < n && ok(i)),
        None => assert!((0..n).all(|i| !ok(i))),
    }
    kani::cover!(
        got.is_some() && n > 1,
        "a lone survivor among dead bindings"
    );
}

/// The choice `release_inner` makes for a contested record: the seal's candidate if there is one
/// (TLA+ `ResolveContested`; the lone survivor is then not even looked for), else the lone
/// survivor (`LoneSurvivor`), else unbound past every killed candidate and own vote if nothing is
/// left (the last `ReleaseCand`), else still contested past the killed ones (`ReleaseCand`).
#[kani::proof]
#[kani::unwind(5)]
fn release_outcome_chooses() {
    let gen = any_gen();
    let (killed, n) = any_gens();
    let (own, m) = any_gens();
    let sealed: Option<u8> = kani::any();
    let lone: Option<u8> = kani::any();
    let none_left: bool = kani::any();
    let mut asked = false;
    let got = release_outcome(
        gen,
        killed[..n].iter().copied(),
        sealed,
        || {
            asked = true;
            lone
        },
        none_left,
        own[..m].iter().copied(),
    );
    assert_eq!(asked, sealed.is_none());
    let after = after_kills(gen, killed[..n].iter().copied());
    match (sealed, lone) {
        (Some(c), _) => assert_eq!(got, Release::Sealed(c)),
        (None, Some(c)) => assert_eq!(got, Release::Lone(c)),
        (None, None) if none_left => {
            let Release::Unbound(g) = got else {
                panic!("nothing left, yet not unbound")
            };
            assert!(g >= after && own[..m].iter().all(|&o| o < g));
            assert_eq!(g, skip_own_votes(after, own[..m].iter().copied()));
        }
        (None, None) => assert_eq!(got, Release::Contested(after)),
    }
}

// ------------------------------------------------------------- late bind (SPEC §5.1 step 4a, real)

/// Drop stub: skip destructors (memory is leaked). No type here has a `Drop` with any effect but
/// freeing memory, so no property that does not speak about memory can change; CBMC otherwise
/// unrolls `Json`'s recursive drop glue exponentially.
unsafe fn leak_in_place<T: ?Sized>(_p: *mut T) {}

/// `witness::seal_names`, the field comparison of `Witness::sealed_for`, is true iff the seal
/// has all five fields and each equals what was asked: so `spend_body` can set `sealed` (bind on
/// an expired authorisation) only for a seal of exactly that constellation, version, sigil,
/// generation and tid. A missing field is modelled as `null`, which like an absent one is neither
/// a string nor an integer. Strings are one symbolic ASCII letter (only equality is used), the
/// integers any i128; each field is independently missing. That `verify_seal` accepts only a
/// quorum's signatures is not part of this (tests, golden vectors, fuzzing).
#[kani::proof]
#[kani::unwind(15)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn seal_names_only_the_exact_binding() {
    let letter = || {
        let c: u8 = kani::any();
        kani::assume(c >= b'a' && c <= b'z');
        String::from(c as char)
    };
    let (cid, sigil, tid) = (letter(), letter(), letter());
    let (version, gen): (i128, i128) = (kani::any(), kani::any());
    let claim_str = [letter(), letter(), letter()];
    let claim_int: [i128; 2] = kani::any();
    let present: [bool; 5] = kani::any();
    // In key order (collect sorts; sorted input keeps CBMC's copies trivial).
    let fields = [
        ("constellation", Json::Str(claim_str[0].clone())),
        ("gen", Json::Int(claim_int[1])),
        ("sigil", Json::Str(claim_str[1].clone())),
        ("tid", Json::Str(claim_str[2].clone())),
        ("version", Json::Int(claim_int[0])),
    ];
    let mut i = 0;
    let seal = Json::Obj(
        fields
            .into_iter()
            .map(|(k, v)| {
                let v = if present[i] { v } else { Json::Null };
                i += 1;
                (k.to_string(), v)
            })
            .collect(),
    );
    let got = sigil_witness::witness::seal_names(&seal, &cid, version, &sigil, gen, &tid);
    let want = present == [true; 5]
        && claim_str[0] == cid
        && claim_int[0] == version
        && claim_str[1] == sigil
        && claim_int[1] == gen
        && claim_str[2] == tid;
    assert_eq!(got, want);
    kani::cover!(got, "a matching seal");
    kani::cover!(
        !got && present == [true; 5],
        "a complete seal of something else"
    );
}

fn any_small_tid() -> u8 {
    let t: u8 = kani::any();
    kani::assume(t < TIDS);
    t
}

// ------------------------------------- STATUS: what a member reports and with what evidence (real)
//
// The assumptions of `formal/SigilWalletProofs.tla` about honest members (`Faithful`) rest on
// what STATUS answers. `status_auths` selects the transitions with `witness::status_reported` and
// their evidence with `witness::match_evidence`. These harnesses check the evidence matching for
// any record content up to the bounds. The selection (`status_reported`) ran CBMC out of memory
// in every formulation tried (a `Vec` of symbolic length), so it is checked exhaustively
// instead (tests/status_reported_exhaustive.rs); tests/wallet_assumptions.rs checks the whole
// reply of the real witness on every reachable state of the bounded world.

use sigil_witness::witness::match_evidence;

/// `match_evidence` gives each entry of `wanted` the evidence of the first bind of exactly it
/// (F2: never another transition's), and gives one to every wanted transition with a bind among
/// the first `max_scan` (F3: evidence is lacking only if the log has none there), up to `max`.
/// Bounds: `W` = 1 or 2 wanted (distinct; none wanted is nothing to say), 3 binds (an unreadable
/// one does nothing but take a place in the scan, so these include shorter logs), `max_scan` and
/// `max` any.
fn check_status_evidence_matching<const W: usize>() {
    let keys: [(i128, u8); W] = std::array::from_fn(|_| (any_gen(), any_small_tid()));
    kani::assume(W < 2 || keys[0] != keys[W - 1]); // `status_reported` lists each once
    let wanted: [(i128, &u8); W] = std::array::from_fn(|i| (keys[i].0, &keys[i].1));
    // The evidence of bind `i` is `i`.
    let binds: [Option<((i128, u8), usize)>; 3] =
        std::array::from_fn(|i| kani::any::<bool>().then(|| ((any_gen(), any_small_tid()), i)));
    let max_scan: usize = kani::any();
    let max: usize = kani::any();
    let got = match_evidence::<u8, u8, usize>(&wanted, binds.iter().copied(), max_scan, max);
    let first = |i: usize| {
        binds[..3.min(max_scan)]
            .iter()
            .position(|b| matches!(b, Some((k, _)) if *k == keys[i]))
    };
    let mut expected = 0;
    for i in 0..W {
        if let Some(b) = first(i) {
            if expected < max {
                assert!(got.len() > expected && got[expected] == (i, b));
                expected += 1;
            }
        }
    }
    assert_eq!(got.len(), expected);
    kani::cover!(got.len() == W, "evidence for every wanted transition");
}

#[kani::proof]
#[kani::unwind(5)]
fn status_evidence_is_of_what_it_names_1() {
    check_status_evidence_matching::<1>();
}

#[kani::proof]
#[kani::unwind(5)]
fn status_evidence_is_of_what_it_names_2() {
    check_status_evidence_matching::<2>();
}

// ------------------------------------------- STATUS: which transitions are reported (real)

/// `witness::status_reported` is exactly: the candidates, then the binding if it is at `gen`,
/// then the votes cast at `gen` with a readable tid, in that order, each listed once (SPEC §5.3).
/// One harness per shape: `C` candidates, a binding or not (`B`), `V` votes; generations any
/// i128 in [0, 2^62], tids any of `TIDS`, each vote's generation and tid readable or not.
/// Larger shapes run CBMC out of memory (a `Vec` whose length is symbolic);
/// tests/status_reported_exhaustive.rs covers ≤ 2 candidates with ≤ 3 votes.
fn check_status_reported<const C: usize, const B: bool, const V: usize>() {
    let cands: [(i128, u8); C] = std::array::from_fn(|_| (any_gen(), any_small_tid()));
    let binding: Option<(i128, u8)> = B.then(|| (any_gen(), any_small_tid()));
    let votes: [(Option<i128>, Option<u8>); V] = std::array::from_fn(|_| {
        (
            kani::any::<bool>().then(any_gen),
            kani::any::<bool>().then(any_small_tid),
        )
    });
    let gen = any_gen();
    let got = sigil_witness::witness::status_reported(gen, cands, binding, votes);
    // The specification, over a fixed array: `want[..n]`.
    let mut want = [(0i128, 0u8); 5];
    let mut n = 0;
    let mut add = |x: (i128, u8)| {
        if !(0..5).any(|i| i < n && want[i] == x) {
            want[n] = x;
            n += 1;
        }
    };
    for c in cands {
        add(c);
    }
    if let Some((g, t)) = binding {
        if g == gen {
            add((gen, t));
        }
    }
    for v in votes {
        if let (Some(g), Some(t)) = v {
            if g == gen {
                add((gen, t));
            }
        }
    }
    assert_eq!(got.len(), n);
    let mut it = got.iter();
    for i in 0..C + B as usize + V {
        assert!(i >= n || it.next() == Some(&want[i]));
    }
}

macro_rules! status_harnesses {
    ($($name:ident: $c:literal, $b:literal, $v:literal;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(7)]
            fn $name() {
                check_status_reported::<$c, $b, $v>();
            }
        )*
    };
}

status_harnesses! {
    status_reported_votes_2: 0, false, 2;
    status_reported_binding_vote_1: 0, true, 1;
    status_reported_candidate_1_votes_2: 1, false, 2;
    status_reported_candidate_1_binding_vote_1: 1, true, 1;
    status_reported_candidates_2_vote_1: 2, false, 1;
    status_reported_candidates_2_binding: 2, true, 0;
}

// ------------------------------------------- the first pass of classify_evidence (real)

/// A log entry whose checks answer with free booleans.
struct ModelEntry {
    kind: EntryKind,
    signer_accepted: bool,
    names_here: bool,
    vote_verifies: bool,
    signer_is_member: bool,
    authorised: Option<(i128, u8)>,
    seal_verifies: bool,
    seal_transition: Option<(i128, u8)>,
    release_tid: Option<u8>,
    header_matches: bool,
    death_proven: bool,
    death_unverifiable: bool,
}

impl EntryChecks<u8> for ModelEntry {
    fn kind(&self) -> EntryKind {
        self.kind
    }
    fn signer_accepted(&self) -> bool {
        self.signer_accepted
    }
    fn names_this_sigil_here(&self) -> bool {
        self.names_here
    }
    fn vote_verifies(&self) -> bool {
        self.vote_verifies
    }
    fn signer_is_member(&self) -> bool {
        self.signer_is_member
    }
    fn authorised_bind(&self) -> Option<(i128, u8)> {
        self.authorised
    }
    fn seal_verifies(&self) -> bool {
        self.seal_verifies
    }
    fn seal_transition(&self) -> Option<(i128, u8)> {
        self.seal_transition
    }
    fn release_tid(&self) -> Option<u8> {
        self.release_tid
    }
    fn header_is_release_tid(&self) -> bool {
        self.header_matches
    }
    fn death_proven(&self) -> bool {
        self.death_proven
    }
    fn death_unverifiable(&self) -> bool {
        self.death_unverifiable
    }
}

/// `witness::classify_entry`, the first pass of `classify_evidence`, for every kind of entry and
/// every outcome of every check: an entry is evidence only of its own kind and only if every
/// check of that kind passed, carries exactly what was checked, and otherwise is `Junk`; a
/// release that cannot be verified is recorded only by STANDBY. The checks themselves (how
/// `CheckedEntry` reads the JSON and verifies signatures) are not part of this.
#[kani::proof]
fn classify_entry_needs_every_check() {
    let small = || kani::any::<bool>().then(|| (any_gen(), any_small_tid()));
    let e = ModelEntry {
        kind: match kani::any::<u8>() % 5 {
            0 => EntryKind::Vote,
            1 => EntryKind::Bind,
            2 => EntryKind::Seal,
            3 => EntryKind::Release,
            _ => EntryKind::Other,
        },
        signer_accepted: kani::any(),
        names_here: kani::any(),
        vote_verifies: kani::any(),
        signer_is_member: kani::any(),
        authorised: small(),
        seal_verifies: kani::any(),
        seal_transition: small(),
        release_tid: kani::any::<bool>().then(any_small_tid),
        header_matches: kani::any(),
        death_proven: kani::any(),
        death_unverifiable: kani::any(),
    };
    let standby: bool = kani::any();
    let got = classify_entry(&e, standby);
    let vote = e.kind == EntryKind::Vote && e.signer_accepted && e.names_here && e.vote_verifies;
    let seal = e.kind == EntryKind::Seal && e.names_here && e.seal_verifies;
    let release = e.kind == EntryKind::Release && e.header_matches;
    let want = if vote {
        Finding::Vote {
            member: e.signer_is_member,
        }
    } else if let (EntryKind::Bind, Some((g, t))) = (e.kind, e.authorised) {
        Finding::Bind(g, t)
    } else if let (true, Some((g, t))) = (seal, e.seal_transition) {
        Finding::Seal(g, t)
    } else if let (true, true, Some(t)) = (release, e.death_proven, e.release_tid) {
        Finding::Release(t)
    } else if let (true, false, true, Some(t)) = (
        release && standby,
        e.death_proven,
        e.death_unverifiable,
        e.release_tid,
    ) {
        Finding::Unverifiable(t)
    } else {
        Finding::Junk
    };
    assert_eq!(got, want);
}

// ------------------------------------------- the parser's string steps (real)
//
// `json::parse` itself does not finish in CBMC (`parse_no_panic_4` below). These check the three
// pure steps of its string scanner, extracted from it; the rest of the parser is covered by
// tests/parser_exhaustive.rs and the fuzz targets.

use sigil_witness::json::{hex_quad, plain_run_end, surrogate_pair};

/// The `\uXXXX` digits (where bug 1 was): for any four bytes, no panic, and `Some(value)`
/// exactly for four ASCII hex digits.
#[kani::proof]
#[kani::unwind(6)]
fn hex_quad_is_four_hex_digits() {
    let b: [u8; 4] = kani::any();
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some((c - b'0') as u32),
        b'a'..=b'f' => Some((c - b'a') as u32 + 10),
        b'A'..=b'F' => Some((c - b'A') as u32 + 10),
        _ => None,
    };
    let want =
        (|| Some(digit(b[0])? * 4096 + digit(b[1])? * 256 + digit(b[2])? * 16 + digit(b[3])?))();
    assert_eq!(hex_quad(&b), want);
}

/// For every high surrogate and every 16-bit second unit: no overflow, `Some` only for a low
/// surrogate, and then a scalar value that UTF-16 encodes back to exactly the pair.
#[kani::proof]
fn surrogate_pair_is_utf16() {
    let hi: u32 = kani::any();
    let lo: u32 = kani::any();
    kani::assume((0xd800..0xdc00).contains(&hi) && lo <= 0xffff);
    match surrogate_pair(hi, lo) {
        Some(cp) => {
            assert!((0xdc00..0xe000).contains(&lo));
            let c = char::from_u32(cp).expect("a scalar value");
            let mut units = [0u16; 2];
            assert_eq!(c.encode_utf16(&mut units), [hi as u16, lo as u16]);
        }
        None => assert!(!(0xdc00..0xe000).contains(&lo)),
    }
}

/// For every byte string of up to 8 bytes and every start in it: the run of plain characters
/// ends within the string, at its end or at a `"`, `\` or control byte (all ASCII, so a `str`
/// may be sliced there), and at the first such byte.
#[kani::proof]
#[kani::unwind(10)]
fn plain_run_end_stops_at_an_ascii_byte() {
    const N: usize = 8;
    let buf: [u8; N] = kani::any();
    let len: usize = kani::any();
    let i: usize = kani::any();
    kani::assume(i <= len && len <= N);
    let s = &buf[..len];
    let j = plain_run_end(s, i);
    let stop = |c: u8| c == b'"' || c == b'\\' || c < 0x20;
    assert!(i <= j && j <= len);
    assert!(j == len || (stop(s[j]) && s[j].is_ascii()));
    for k in i..j {
        assert!(!stop(s[k]));
    }
}

// ------------------------------------------- the parser on input of any length (real)
//
// The harnesses above check the steps on a few bytes. These check them, and the loop `drive`, on
// input of ANY length up to `ANY_LEN` bytes, with Kani's loop contracts (`-Z loop-contracts`; the
// invariants are written on the loops in json.rs and are checked, not assumed). Each function is
// checked with the ones it calls replaced by a model that asserts what the callee requires and
// assumes what the callee's own harness asserts. The predicates below are shared between the two.

use sigil_witness::json::contract::{
    drive_post, escape_post, nesting, number_post, step_post, step_pre, string_post, string_pre,
};
use sigil_witness::json::{drive, Fail};

/// Far more than the server reads (the request limit is 1 MiB).
const ANY_LEN: usize = 1 << 40;

/// Any bytes, of any length up to [`ANY_LEN`]. Not necessarily UTF-8: the code under test slices
/// the `str` only, and [`assume_utf8_fact`] states what it needs of UTF-8 there.
fn any_str<'a>() -> &'a str {
    let len: usize = kani::any();
    kani::assume(len <= ANY_LEN);
    let layout = std::alloc::Layout::array::<u8>(len + 1).unwrap();
    let ptr = unsafe { std::alloc::alloc(layout) };
    kani::assume(!ptr.is_null());
    unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len)) }
}

/// The byte after an ASCII byte does not continue a character. The stub below assumes it; the two
/// `utf8_fact_*` harnesses check it of `str`s.
fn utf8_fact_holds(s: &[u8], i: usize) -> bool {
    !(i > 0 && i < s.len() && s[i - 1] < 0x80) || s[i] & 0xc0 != 0x80
}

/// Stub of `json::utf8_fact`.
fn assume_utf8_fact(src: &str, i: usize) {
    kani::assume(utf8_fact_holds(src.as_bytes(), i));
}

/// [`utf8_fact_holds`] at every position of any two characters in a row, each any of the 1,112,064.
/// A `str` is the encodings of its characters one after another, and two bytes in a row lie in one
/// character or in two adjacent ones, so this covers a `str` of any length (that step is how UTF-8
/// is defined, not something checked here).
#[kani::proof]
#[kani::unwind(10)]
fn utf8_fact_holds_across_any_two_chars() {
    let (a, b): (char, char) = (kani::any(), kani::any());
    let mut buf = [0u8; 8];
    let n = a.encode_utf8(&mut buf).len();
    let len = n + b.encode_utf8(&mut buf[n..]).len();
    let i: usize = kani::any();
    kani::assume(i <= len);
    assert!(utf8_fact_holds(&buf[..len], i));
    kani::cover!(a.len_utf8() == 4 && b.len_utf8() == 1, "widths 4 and 1");
}

/// The same from the other side: every byte string of up to 6 bytes that `core::str::from_utf8`
/// (what `json::parse` calls) accepts has the fact at every position, and `i` is then a boundary.
#[kani::proof]
#[kani::unwind(8)]
fn utf8_fact_holds_for_every_str_of_up_to_6_bytes() {
    let buf: [u8; 6] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= 6);
    if let Ok(s) = std::str::from_utf8(&buf[..len]) {
        let i: usize = kani::any();
        kani::assume(i <= len);
        assert!(utf8_fact_holds(s.as_bytes(), i));
        assert!(i == 0 || s.as_bytes()[i - 1] >= 0x80 || s.is_char_boundary(i));
        kani::cover!(len == 6 && !s.is_char_boundary(i), "inside a character");
    }
}

// Two kinds of link between a function's harness and the harness of its caller:
//
// * `number_end` and `escape` carry Kani function contracts (json.rs): `proof_for_contract` checks
//   the function against its contract, `stub_verified` replaces calls by that contract.
// * `string_body`, `step` and `drive` are replaced by models that do what a contract's
//   replacement does: assert the precondition, havoc the WHOLE sink (so the model covers every
//   write the function can make to it), and assume the postconditions of an arbitrary result. The
//   function's harness assumes the same `*_pre` and asserts the same `*_post` (json.rs), so they
//   cannot drift apart. Kani 0.68's own contracts do not get through these functions
//   (docs/VERIFY_RUST.md section 2.2).

/// `number_end` for any input and start in it: it ends further on, inside the input, just after a
/// digit, or fails inside it. Also covers the loop of `digits_end`.
#[kani::proof_for_contract(sigil_witness::json::number_end)]
#[kani::unwind(2)]
fn json_number_end_of_any_length() {
    let s = any_str().as_bytes();
    let i: usize = kani::any();
    kani::assume(i <= s.len());
    let r = number_end(s, i);
    assert!(number_post(s, i, &r));
    kani::cover!(matches!(r, Ok((j, true)) if j - i > 1000), "a long float");
}

/// `escape` for any input and start in it: no panic; it ends just after an ASCII byte or fails
/// inside the input.
#[kani::proof_for_contract(sigil_witness::json::escape)]
#[kani::unwind(8)]
#[kani::stub(sigil_witness::json::utf8_fact, assume_utf8_fact)]
fn json_escape_of_any_length() {
    let s = any_str();
    let i: usize = kani::any();
    kani::assume(i <= s.len());
    let r = escape(s, i);
    assert!(escape_post(s.as_bytes(), i, &r));
    kani::cover!(
        matches!(r, Ok((c, _)) if c > '\u{ffff}'),
        "a surrogate pair"
    );
}

/// `string_body`, with its loop and that of `plain_run_end`, from just after any ASCII byte of
/// any input: no panic (so every slice of the `str` is on character boundaries); it ends just
/// past a `"` or fails inside the input, and opens and closes nothing.
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(sigil_witness::json::utf8_fact, assume_utf8_fact)]
#[kani::stub_verified(sigil_witness::json::escape)]
fn json_string_body_of_any_length() {
    let s = any_str();
    let i: usize = kani::any();
    kani::assume(string_pre(s.as_bytes(), i));
    let mut sink = Depth {
        depth: kani::any(),
        object: kani::any(),
    };
    let before = (sink.depth, sink.object);
    let r = string_body(s, i, &mut sink);
    assert!(string_post(s.as_bytes(), i, &r));
    assert_eq!((sink.depth, sink.object), before);
    kani::cover!(matches!(r, Ok(end) if end - i > 1000), "a long string");
}

/// `string_body`, as its harness above checks it: called only under `string_pre`; it may change
/// anything in the sink but the nesting (the whole sink is havocked and only that assumed of it);
/// any result that satisfies `string_post`. What a Kani contract's replacement does, written out:
/// Kani 0.68's own does not get through this function (docs/VERIFY_RUST.md section 2.2).
fn string_model<S: Sink>(src: &str, i: usize, out: &mut S) -> Result<usize, Fail> {
    let s = src.as_bytes();
    assert!(string_pre(s, i));
    let before = nesting(out);
    *out = kani::any();
    kani::assume(nesting(out) == before);
    let r = if kani::any() {
        Ok(kani::any())
    } else {
        Err(kani::any())
    };
    kani::assume(string_post(s, i, &r));
    r
}

/// One step from ANY state satisfying the invariant, at any position of input of any length, with
/// any depth limit and any number of containers open: no panic; `step_post`. `number_end` is its
/// contract and `string_body` its model (the two harnesses above check them).
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(sigil_witness::json::utf8_fact, assume_utf8_fact)]
#[kani::stub_verified(sigil_witness::json::number_end)]
#[kani::stub(sigil_witness::json::string_body, string_model)]
fn json_step_of_any_length() {
    let s = any_str();
    let i: usize = kani::any();
    kani::assume(i <= s.len());
    let max_depth: usize = kani::any();
    let mut sink = Depth {
        depth: kani::any(),
        object: kani::any(),
    };
    // Not `usize::MAX` containers: no `Vec` of frames can hold that many (`step_model` assumes
    // the same).
    kani::assume(sink.depth < usize::MAX);
    let expect = any_expect();
    kani::assume(step_pre(s.as_bytes(), i, expect, max_depth, &sink));
    let (before, object) = (sink.depth, sink.object);
    let r = step(s, i, expect, max_depth, &mut sink);
    assert!(step_post(
        s.as_bytes(),
        i,
        expect,
        max_depth,
        (before, &sink),
        &r
    ));
    kani::cover!(sink.depth > before, "a container opened");
    kani::cover!(sink.depth < before, "a container closed");
    kani::cover!(matches!(r, Ok(Some((j, _))) if j - i > 1000), "a long step");
}

/// `step`, as `json_step_of_any_length` checks it: called only under `step_pre`; the sink may be
/// anything afterwards that `step_post` allows.
fn step_model<S: Sink>(
    src: &str,
    i: usize,
    expect: Expect,
    max_depth: usize,
    out: &mut S,
) -> Result<Option<(usize, Expect)>, Fail> {
    let s = src.as_bytes();
    assert!(step_pre(s, i, expect, max_depth, out));
    let before = out.depth();
    // Not `usize::MAX` containers: no `Vec` of frames can hold that many (assumed; the harness
    // of `step` assumes the same).
    kani::assume(before < usize::MAX);
    // Only a havocked state reaches this: the loop is checked from any turn, not only the first.
    kani::cover!(before > 1000 && i > 1000, "a turn deep in a long input");
    *out = kani::any();
    let r = match kani::any::<u8>() % 3 {
        0 => Ok(Some((kani::any(), any_expect()))),
        1 => Ok(None),
        _ => Err(kani::any()),
    };
    kani::assume(step_post(s, i, expect, max_depth, (before, out), &r));
    r
}

/// The loop of the parser, over input of any length with any depth limit: by the loop invariant
/// (`i <= src.len() && state_ok(..)`), every call of `step` is from a state it accepts, and the
/// loop ends only with a failure inside the input or with the text complete at the top level.
/// `step` is its model. That the loop terminates is not part of this check: each turn that goes
/// on moves strictly forward (`step_post`), and `i <= src.len()`.
#[kani::proof]
#[kani::stub(sigil_witness::json::step, step_model)]
fn json_drive_of_any_length() {
    let s = any_str();
    let mut sink = Depth {
        depth: 0,
        object: false,
    };
    let r = drive(s, kani::any(), &mut sink);
    assert!(drive_post(s.len(), &sink, &r));
    kani::cover!(r.is_ok() && s.len() > 1000, "a long text is accepted");
    kani::cover!(r.is_err(), "a text is refused");
    match r {
        Ok(()) => assert!(sink.depth == 0),
        Err(f) => assert!(f.at <= s.len()),
    }
}

// ------------------------------------------- votes_of_seal as one function, over a model value

use sigil_witness::proofs::{votes_of_seal_in, SealValue};

/// An object over [`KEYS`], which for a seal may also hold a list under `votes`.
#[derive(Clone, Default)]
struct ModelSeal {
    fields: ArrayObject,
    votes: Option<&'static [ModelValue]>,
}

impl sigil_witness::proofs::Fields for ModelSeal {
    type Value = u8;
    fn field(&self, key: &str) -> Option<&u8> {
        self.fields.field(key)
    }
    fn count(&self) -> usize {
        self.fields.count()
    }
    fn set(&mut self, key: &str, value: u8) {
        self.fields.set(key, value)
    }
    fn each(&self) -> impl Iterator<Item = (&str, &u8)> {
        self.fields.each()
    }
}

/// A seal, an entry or a vote: an object, or anything else.
struct ModelValue(Option<ModelSeal>);

impl SealValue for ModelValue {
    type Object = ModelSeal;
    fn object(&self) -> Option<&ModelSeal> {
        self.0.as_ref()
    }
    fn list<'a>(object: &'a ModelSeal, key: &str) -> Option<&'a [ModelValue]> {
        assert!(key == "votes");
        object.votes
    }
    fn of(object: ModelSeal) -> ModelValue {
        ModelValue(Some(object))
    }
}

/// The key shapes a seal or an entry takes in the harnesses below: which keys are there is
/// concrete (the field rule over every key set is `seal_entry_never_overrides_a_seal_field`;
/// with symbolic presence CBMC does not get through this composition), the values are symbolic.
#[derive(Clone, Copy, PartialEq)]
enum Shape {
    NotAnObject,
    /// Exactly the keys a vote entry must have: `witness`, `time`, `sig`.
    Entry,
    /// An entry without `sig`.
    Short,
    /// An entry that also names a `tid`: the override the reference allowed.
    Override,
    /// The five common fields of a seal.
    Seal,
    /// A seal without `tid`.
    SealShort,
}

fn object(shape: Shape) -> Option<ModelSeal> {
    let keys: &[usize] = match shape {
        Shape::NotAnObject => return None,
        Shape::Entry => &[5, 6, 7],
        Shape::Short => &[5, 6],
        Shape::Override => &[4, 5, 6, 7],
        Shape::Seal => &[0, 1, 2, 3, 4],
        Shape::SealShort => &[0, 1, 2, 3],
    };
    let mut fields = ArrayObject::default();
    for &k in keys {
        fields.0[k] = Some(kani::any());
    }
    Some(ModelSeal {
        fields,
        votes: None,
    })
}

/// One run of `votes_of_seal_in`, which `votes_of_seal` is, over a seal of the given shape, with
/// or without a list, and entries of the given shapes.
fn check_votes_of_seal_whole<const N: usize>(shape: Shape, has_list: bool, shapes: [Shape; N]) {
    let entries: &'static [ModelValue; N] =
        Box::leak(Box::new(shapes.map(|s| ModelValue(object(s)))));
    let mut seal = object(shape);
    if let Some(s) = seal.as_mut() {
        s.votes = if has_list { Some(&entries[..]) } else { None };
    }
    let seal = ModelValue(seal);
    let got = votes_of_seal_in(&seal);
    let want = shape == Shape::Seal && has_list && shapes.iter().all(|s| *s == Shape::Entry);
    assert_eq!(got.is_some(), want);
    let Some(votes) = got else { return };
    kani::cover!(true, "a seal is read");
    assert_eq!(votes.len(), N);
    let seal = seal.0.as_ref().unwrap();
    for i in 0..N {
        let vote = votes[i].0.as_ref().unwrap();
        let entry = entries[i].0.as_ref().unwrap();
        for k in 0..KEYS.len() {
            let want = match k {
                0..=4 => seal.fields.0[k],
                5..=7 => entry.fields.0[k],
                _ => None,
            };
            assert_eq!(vote.fields.0[k], want);
        }
    }
}

const ENTRY_SHAPES: [Shape; 4] = [
    Shape::NotAnObject,
    Shape::Entry,
    Shape::Short,
    Shape::Override,
];

/// What is no seal (no object, a common field missing, no list), and seals of 0 entries.
#[kani::proof]
#[kani::unwind(15)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn votes_of_seal_whole_entries_0() {
    check_votes_of_seal_whole(Shape::NotAnObject, true, []);
    check_votes_of_seal_whole(Shape::SealShort, true, [Shape::Entry]);
    check_votes_of_seal_whole(Shape::Seal, false, [Shape::Entry]);
    check_votes_of_seal_whole(Shape::Seal, true, []);
}

/// Seals of 1 entry, of every shape.
#[kani::proof]
#[kani::unwind(15)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn votes_of_seal_whole_entries_1() {
    for a in ENTRY_SHAPES {
        check_votes_of_seal_whole(Shape::Seal, true, [a]);
    }
}

/// Seals of 2 entries: each shape beside a good entry, on either side (two bad entries add no
/// case, as `collect_votes` stops at the first; all pairs in one harness is several times slower).
#[kani::proof]
#[kani::unwind(15)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn votes_of_seal_whole_entries_2() {
    for a in ENTRY_SHAPES {
        check_votes_of_seal_whole(Shape::Seal, true, [a, Shape::Entry]);
        if a != Shape::Entry {
            check_votes_of_seal_whole(Shape::Seal, true, [Shape::Entry, a]);
        }
    }
}

// ------------------------------------------- the sink `parse` uses, against the abstract one
//
// `drive`, `step` and `string_body` are generic over the sink and are proved over `Depth`, which
// keeps only how many containers are open and whether the innermost is an object, answers either
// kind after a `close` and either way to `number`. `Tree`, which `parse` uses, is checked here to
// behave as one of those: then what holds over `Depth` holds over `Tree`.

/// Model of `Map::of_members` (the sort is out of CBMC's reach): an empty object. Nothing checked
/// here reads what an object holds.
fn any_map(members: Vec<(String, Json)>) -> Map {
    std::mem::forget(members);
    Map::new()
}

/// Stub of `f64::from_str`: any float, finite or not.
fn any_f64(_s: &str) -> Result<f64, std::num::ParseFloatError> {
    Ok(kani::any())
}

/// From `N` containers of any kinds, every method of `Tree`: no panic, and `depth` and `in_object`
/// change exactly as `Depth`'s do (and to what `Depth` allows).
fn check_tree<const N: usize>() {
    let kinds: [bool; N] = kani::any();
    let top = |t: &[bool]| t.last().copied();
    let same = |sink: &dyn Fn() -> (usize, bool)| {
        assert_eq!(sink(), (N, top(&kinds) == Some(true)));
    };
    let fresh = || std::mem::ManuallyDrop::new(sigil_witness::json::kani_tree(&kinds));

    let t = fresh();
    same(&|| (t.depth(), t.in_object()));

    let mut t = fresh();
    let object: bool = kani::any();
    t.open(object);
    assert_eq!((t.depth(), t.in_object()), (N + 1, object));

    // `step` closes only when a container is open (`Depth::close` asserts it).
    let mut t = fresh();
    t.close();
    if N > 0 {
        assert_eq!(t.depth(), N - 1);
        assert_eq!(t.in_object(), top(&kinds[..N - 1]) == Some(true));
    } else {
        assert_eq!(t.depth(), 0);
    }

    let mut t = fresh();
    t.null_or_bool(kani::any());
    same(&|| (t.depth(), t.in_object()));

    let digit: u8 = kani::any();
    kani::assume(digit.is_ascii_digit());
    let text = [digit];
    let text = std::str::from_utf8(&text).unwrap();
    for float in [false, true] {
        let mut t = fresh();
        let r = t.number(text, float);
        kani::cover!(r.is_err() && float, "a float out of range");
        same(&|| (t.depth(), t.in_object()));
    }

    let mut t = fresh();
    t.run("a");
    t.escaped(kani::any());
    same(&|| (t.depth(), t.in_object()));
    // `step` ends a key only inside an object (`Depth::end_string` asserts it); the harness
    // also ends one elsewhere.
    for key in [false, true] {
        t.end_string(key);
        same(&|| (t.depth(), t.in_object()));
    }
}

macro_rules! tree_harnesses {
    ($($name:ident: $n:literal;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(6)]
            #[kani::stub(sigil_witness::json::Map::of_members, any_map)]
            #[kani::stub(<f64 as std::str::FromStr>::from_str, any_f64)]
            #[kani::stub(std::ptr::drop_in_place, leak_in_place)]
            fn $name() {
                check_tree::<$n>();
            }
        )*
    };
}

tree_harnesses! {
    tree_is_a_sink_with_0_open: 0;
    tree_is_a_sink_with_1_open: 1;
    tree_is_a_sink_with_2_open: 2;
    tree_is_a_sink_with_3_open: 3;
}

// ------------------------------------------- the shipped `Map` and `impl SealValue for Json`
//
// `votes_of_seal_whole_*` run the shipped `votes_of_seal_in` over a model value and array objects.
// These check that the shipped value and object answer as the models do.

/// `impl SealValue for Json`: an object exactly for `Json::Obj`, the list under a key exactly
/// when that member is there and is a list, and `of` is `Json::Obj`.
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn seal_value_of_json_is_the_model_s() {
    let scalar = |k: u8| match k {
        0 => Json::Null,
        1 => Json::Bool(kani::any()),
        2 => Json::Int(kani::any()),
        3 => Json::Str(String::from("s")),
        _ => Json::Arr(Vec::new()),
    };
    for k in 0..5 {
        let v = std::mem::ManuallyDrop::new(scalar(k));
        assert!(SealValue::object(&*v).is_none());
        let mut members = Vec::with_capacity(1);
        members.push((String::from("votes"), scalar(k)));
        let seal = std::mem::ManuallyDrop::new(Json::Obj(Map::of_sorted(members)));
        let Some(o) = SealValue::object(&*seal) else {
            panic!("an object is one")
        };
        assert!(matches!(&*seal, Json::Obj(m) if std::ptr::eq(m, o)));
        match (<Json as SealValue>::list(o, "votes"), o.get("votes")) {
            (Some(list), Some(Json::Arr(a))) => {
                assert!(k == 4 && std::ptr::eq(list.as_ptr(), a.as_ptr()) && list.len() == a.len())
            }
            (None, Some(v)) => assert!(!matches!(v, Json::Arr(_))),
            _ => panic!("the list under a key is that member"),
        }
        assert!(<Json as SealValue>::list(o, "other").is_none());
    }
    let mut members = Vec::with_capacity(1);
    members.push((String::from("sig"), Json::Int(kani::any())));
    let back = std::mem::ManuallyDrop::new(<Json as SealValue>::of(Map::of_sorted(members)));
    assert!(matches!(&*back, Json::Obj(m) if m.len() == 1 && m.get("sig").is_some()));
}

/// An object with these keys, which must be in order, and any integers as values.
fn map_of<const N: usize>(keys: [&str; N]) -> (std::mem::ManuallyDrop<Map>, [i128; N]) {
    let values: [i128; N] = kani::any();
    let mut members = Vec::with_capacity(N + 1);
    for i in 0..N {
        members.push((String::from(keys[i]), Json::Int(values[i])));
    }
    (std::mem::ManuallyDrop::new(Map::of_sorted(members)), values)
}

/// `Fields for Map`, reading: `field`, `count` and `each` of an object with exactly these keys,
/// asked for every key of the models ([`KEYS`]), answer what `ArrayObject` answers.
fn check_map_reads<const N: usize>(keys: [&str; N]) {
    use sigil_witness::proofs::Fields;
    let (map, values) = map_of(keys);
    let mut model = ArrayObject::default();
    for i in 0..N {
        model.0[ArrayObject::slot(keys[i])] = Some(0);
    }
    assert_eq!(Fields::count(&*map), model.count());
    for k in KEYS {
        let got = Fields::field(&*map, k);
        assert_eq!(got.is_some(), model.field(k).is_some());
        for i in 0..N {
            if keys[i] == k {
                assert_eq!(got.and_then(Json::as_int), Some(values[i]));
            }
        }
    }
    let mut n = 0;
    for (k, v) in Fields::each(&*map) {
        assert!(n < N && k == keys[n] && v.as_int() == Some(values[n]));
        n += 1;
    }
    assert_eq!(n, N);
}

macro_rules! map_read_harnesses {
    ($($name:ident: $keys:expr;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(15)]
            #[kani::stub(std::ptr::drop_in_place, leak_in_place)]
            fn $name() {
                check_map_reads($keys);
            }
        )*
    };
}

// The key sets of the shapes of `votes_of_seal_whole_*` (seal, short seal, entry, short entry,
// overriding entry).
map_read_harnesses! {
    fields_of_map_reads_a_seal: ["constellation", "gen", "sigil", "tid", "version"];
    fields_of_map_reads_a_short_seal: ["constellation", "gen", "sigil", "version"];
    fields_of_map_reads_an_entry: ["sig", "time", "witness"];
    fields_of_map_reads_a_short_entry: ["time", "witness"];
    fields_of_map_reads_an_override: ["sig", "tid", "time", "witness"];
}

/// `Fields::set` for `Map` (`Map::insert`) into an object of `N` members, for every place the key
/// can take: before, between, after, or on one that is there. Keys are one letter (`Map` only
/// compares them), values any integers. The result holds the old members and the new one, in key
/// order, the old value of a replaced key gone.
fn check_map_set<const N: usize>() {
    use sigil_witness::proofs::Fields;
    const OLD: [&str; 7] = ["b", "d", "f", "h", "j", "l", "n"];
    const NEW: [&str; 15] = [
        "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o",
    ];
    let keys: [&str; N] = std::array::from_fn(|i| OLD[i]);
    for at in 0..=2 * N {
        let (mut map, values) = map_of(keys);
        let x: i128 = kani::any();
        Fields::set(&mut *map, NEW[at], Json::Int(x));
        let replaced = at % 2 == 1;
        let place = at / 2;
        assert_eq!(map.len(), if replaced { N } else { N + 1 });
        let mut n = 0;
        for (k, v) in Fields::each(&*map) {
            let (want_k, want_v) = if n == place {
                (NEW[at], x)
            } else {
                let old = if !replaced && n > place { n - 1 } else { n };
                (keys[old], values[old])
            };
            // By the one byte: a `str` comparison of what was moved costs CBMC far more.
            assert!(k.len() == 1 && k.as_bytes()[0] == want_k.as_bytes()[0]);
            assert!(v.as_int() == Some(want_v));
            n += 1;
        }
        assert_eq!(n, map.len());
    }
}

macro_rules! map_set_harnesses {
    ($($name:ident: $n:literal;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(8)]
            #[kani::stub(std::ptr::drop_in_place, leak_in_place)]
            fn $name() {
                check_map_set::<$n>();
            }
        )*
    };
}

map_set_harnesses! {
    map_set_is_a_sorted_insert_0: 0;
    map_set_is_a_sorted_insert_1: 1;
    map_set_is_a_sorted_insert_2: 2;
}

// ------------------------------------------- `Map`'s lookup and insert, for a symbolic number of members
//
// `Map::find`/`get` are `json::position`/`lookup` with `x.as_str().cmp(k)`, and `Map::insert` is
// `find` and then `json::place`. The three are generic; here they run on lists of `u8` pairs of a
// symbolic length up to [`MAP_MEMBERS`] (lookup) and [`MAP_MEMBERS_INSERT`] (insert). The keys are
// not read: the comparison answers by WHERE the key is (`Less` before some place `p`, `Equal` at
// `p` if the key is there, `Greater` after), which is every answer `x.cmp(k)` can give over
// members sorted by unique keys (`String`'s order is total: assumed of std).

use sigil_witness::json::{lookup, place, position};

type Pair = (u8, u8);

/// The most members the lookup and insert harnesses below give an object. (CBMC's time grows
/// fast with it; the objects the protocol itself defines have at most 10 or so.)
const MAP_MEMBERS: usize = 1 << 10;
const MAP_MEMBERS_INSERT: usize = 32;

/// A list of `len <= most` pairs of any bytes, with room for one more. Its memory is of one
/// size whatever `len` is: CBMC does far worse with a symbolic one.
fn any_list(len: usize, most: usize) -> std::mem::ManuallyDrop<Vec<Pair>> {
    let mut list = std::mem::ManuallyDrop::new(Vec::<Pair>::with_capacity(most + 1));
    // SAFETY: for Kani, which gives memory that was not written any value: any bytes are pairs.
    unsafe { list.set_len(len) };
    list
}

fn by_place(list: &[Pair], p: usize, found: bool) -> impl Fn(&u8) -> std::cmp::Ordering {
    // Where the key of pair `p` is (`p == len`: where it would be).
    let at =
        (list.as_ptr().wrapping_add(p) as *const u8).wrapping_add(std::mem::offset_of!(Pair, 0));
    move |k: &u8| match (k as *const u8).cmp(&at) {
        std::cmp::Ordering::Equal if !found => std::cmp::Ordering::Greater,
        o => o,
    }
}

/// `len`, the place `p` of the key in a list of that length, and whether it is there.
fn any_place(most: usize) -> (usize, usize, bool) {
    let len: usize = kani::any();
    kani::assume(len <= most);
    let p: usize = kani::any();
    let found: bool = kani::any();
    kani::assume(p <= len && (!found || p < len));
    (len, p, found)
}

/// Lookup among up to 1,024 sorted members: the place of the key, found or not, and its value.
#[kani::proof]
#[kani::unwind(19)]
fn map_lookup_of_up_to_1024_members() {
    let (len, p, found) = any_place(MAP_MEMBERS);
    let list = any_list(len, MAP_MEMBERS);
    let at = position(&list, by_place(&list, p, found));
    assert!(at == if found { Ok(p) } else { Err(p) });
    let v = lookup(&list, by_place(&list, p, found));
    assert!(v.is_some() == found);
    if found {
        assert!(std::ptr::eq(v.unwrap(), &list[p].1));
    }
    kani::cover!(
        found && len > 1000 && p > 500,
        "found deep in a long object"
    );
    kani::cover!(!found && p == len && len > 1000, "after the last member");
}

/// Insert or replace among up to 32 members: the old members, in order, and the new one at
/// its place, the old value of a replaced key returned.
#[kani::proof]
#[kani::unwind(4)]
fn map_insert_of_up_to_32_members() {
    let (len, p, found) = any_place(MAP_MEMBERS_INSERT);
    let mut list = any_list(len, MAP_MEMBERS_INSERT);
    // Any one member of the result, by the member of the old list it must be.
    let j: usize = kani::any();
    kani::assume(j < len);
    let old = list[j];
    let (k, v): (u8, u8) = (kani::any(), kani::any());
    let at = if found { Ok(p) } else { Err(p) };
    let out = place(&mut list, at, k, v);
    if found {
        assert!(list.len() == len);
        assert!(list[p].1 == v);
        if j == p {
            assert!(out == Some(old.1) && list[j].0 == old.0);
        } else {
            assert!(list[j] == old);
        }
    } else {
        assert!(out.is_none() && list.len() == len + 1);
        assert!(list[p] == (k, v));
        assert!(list[if j < p { j } else { j + 1 }] == old);
    }
    kani::cover!(!found && len > 16 && j > p, "a member moved up");
    kani::cover!(found && j == p, "a member replaced");
}

// ------------------------------------------- `Tree` with ANY number of containers open

/// Every method of `Tree` that reads the open containers, with ANY number of them open: only the
/// innermost two are initialised (the rest of the memory holds anything), so these also show that
/// no method goes further down. `depth`/`in_object` change as `Depth`'s do. One harness per
/// method: together CBMC runs out of memory.
fn deep<F: FnOnce(usize, [bool; 2], &mut dyn DynSink)>(f: F) {
    let below: usize = kani::any();
    kani::assume(below <= sigil_witness::json::KANI_DEEPEST - 2);
    let top: [bool; 2] = kani::any();
    let mut t = std::mem::ManuallyDrop::new(sigil_witness::json::kani_deep_tree(below, &top));
    kani::cover!(below > 10, "about as deep as a request may nest");
    f(below + 2, top, &mut *t);
}

/// `Sink` for a `dyn` reference (`Sink` itself can be havocked, so is not object safe).
trait DynSink {
    fn nest(&self) -> (usize, bool);
    fn opened(&mut self, object: bool);
    fn closed(&mut self);
    fn scalar(&mut self, v: Option<bool>);
    fn string(&mut self, c: char, key: bool);
}

impl<S: Sink> DynSink for S {
    fn nest(&self) -> (usize, bool) {
        (self.depth(), self.in_object())
    }
    fn opened(&mut self, object: bool) {
        self.open(object)
    }
    fn closed(&mut self) {
        self.close()
    }
    fn scalar(&mut self, v: Option<bool>) {
        self.null_or_bool(v)
    }
    fn string(&mut self, c: char, key: bool) {
        self.run("a");
        self.escaped(c);
        self.end_string(key);
    }
}

macro_rules! deep_tree_harnesses {
    ($($name:ident: $body:expr;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(6)]
            #[kani::stub(sigil_witness::json::Map::of_members, any_map)]
            #[kani::stub(std::ptr::drop_in_place, leak_in_place)]
            fn $name() {
                deep($body);
            }
        )*
    };
}

deep_tree_harnesses! {
    tree_any_depth_reads: |n, top: [bool; 2], t| assert_eq!(t.nest(), (n, top[1]));
    tree_any_depth_opens: |n, _, t| {
        let object: bool = kani::any();
        t.opened(object);
        assert_eq!(t.nest(), (n + 1, object));
    };
    tree_any_depth_closes: |n, top: [bool; 2], t| {
        t.closed();
        assert_eq!(t.nest(), (n - 1, top[0]));
    };
    tree_any_depth_takes_a_scalar: |n, top: [bool; 2], t| {
        t.scalar(kani::any());
        assert_eq!(t.nest(), (n, top[1]));
    };
    tree_any_depth_takes_a_string: |n, top: [bool; 2], t| {
        t.string(kani::any(), kani::any());
        assert_eq!(t.nest(), (n, top[1]));
    };
}

// ------------------------------------------- `Tree::number` on a number text of any length

/// Stub of `i128::from_str`: any integer, or an error.
fn any_i128(_s: &str) -> Result<i128, std::num::ParseIntError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(u8::from_str_radix("", 10).unwrap_err())
    }
}

/// Stub of `f64::from_str`: any float, finite or not, or an error.
fn any_f64_or_error(_s: &str) -> Result<f64, std::num::ParseFloatError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err("".parse::<f32>().unwrap_err())
    }
}

/// `Tree::number` on a text of ANY length, at the top level or in a container: no panic, and the
/// nesting stays. What `str::parse` makes of the text is std's (stubbed to any answer).
#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(<i128 as std::str::FromStr>::from_str, any_i128)]
#[kani::stub(<f64 as std::str::FromStr>::from_str, any_f64_or_error)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn tree_number_takes_a_text_of_any_length() {
    let text = any_str();
    let float: bool = kani::any();
    let object: bool = kani::any();
    for n in 0..2 {
        let kinds = [object];
        let mut t = std::mem::ManuallyDrop::new(sigil_witness::json::kani_tree(&kinds[..n]));
        let r = t.number(text, float);
        assert_eq!(t.depth(), n);
        kani::cover!(r.is_ok() && float && text.len() > 1000, "a long float");
        kani::cover!(r.is_err() && !float, "an integer out of range");
    }
}

// ------------------------------------------- `parse` itself, for input of any length

/// Model of `core::str::from_utf8`, whose loop CBMC cannot run over a symbolic length: the same
/// bytes as a `str`, or an error. ASSUMED: it does not panic, and an `Ok` is its input. That an
/// `Ok` is UTF-8 is what the `utf8_fact` harnesses are about.
fn model_from_utf8(v: &[u8]) -> Result<&str, std::str::Utf8Error> {
    if kani::any() {
        // Used by the code under test only to be passed to `drive`, which is its contract here.
        Ok(unsafe { std::str::from_utf8_unchecked(v) })
    } else {
        Err(std::str::from_utf8_mut(&mut [0xff]).unwrap_err())
    }
}

/// `drive`, as `json_drive_of_any_length` checks it: called with no container open; it may leave
/// the sink anything at all (here: havocked, which covers what it writes); the result satisfies
/// `drive_post`. Written out, not a Kani contract: with one on `drive`, whose loop has a loop
/// contract, goto-instrument runs out of memory (docs/VERIFY_RUST.md section 2.2).
fn drive_model<S: Sink>(src: &str, _max_depth: usize, out: &mut S) -> Result<(), Fail> {
    assert!(out.depth() == 0);
    *out = kani::any();
    let r = if kani::any() {
        Ok(())
    } else {
        Err(kani::any())
    };
    kani::assume(drive_post(src.len(), out, &r));
    r
}

/// `json::parse_with_depth`, which `parse` calls with `MAX_DEPTH`, on ANY bytes of ANY length up
/// to [`ANY_LEN`], any depth limit: no panic. `drive` is its model, which
/// `json_drive_of_any_length` checks (over `Depth`; `tree_is_a_sink_*` are about `Tree`).
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(std::str::from_utf8, model_from_utf8)]
#[kani::stub(sigil_witness::json::drive, drive_model)]
#[kani::stub(std::ptr::drop_in_place, leak_in_place)]
fn parse_of_any_length() {
    let input = any_str().as_bytes();
    let r = sigil_witness::json::parse_with_depth(input, kani::any());
    kani::cover!(r.is_ok() && input.len() > 1000, "a long text is read");
    kani::cover!(r.is_err(), "a text is refused");
    std::mem::forget(r);
}
