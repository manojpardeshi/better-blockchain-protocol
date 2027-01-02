//! Late bind on the evidence of a seal (SPEC §5.1 step 4a), the twin of `tests/test_late_bind.py`: a
//! member that never bound a transition binds and votes for it on an expired authorisation, if the
//! request carries a valid seal of exactly that transition from the member's own charter version.

use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::Arc;

use sigil_witness::charter::Registry;
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{obj, Json};
use sigil_witness::ratelimit::RateLimiter;
use sigil_witness::stamps::StampKey;
use sigil_witness::store::Store;
use sigil_witness::testkit::{genesis, seal_from_votes, spend_request, vote};
use sigil_witness::witness::{Error, Witness, MAX_SEAL_BYTES};

const EXPIRES: i128 = 1000;

struct World {
    keys: Vec<KeyPair>,
    cid: String,
    w: Witness,
    now: Arc<AtomicI64>,
    owner: KeyPair,
}

fn world(n: usize, who: usize) -> World {
    let keys: Vec<KeyPair> = (0..n)
        .map(|i| KeyPair::from_py_seed(format!("late{i}").as_bytes()))
        .collect();
    let (cid, regj) = genesis("late", &keys.iter().collect::<Vec<_>>());
    let now = Arc::new(AtomicI64::new(0));
    let n2 = now.clone();
    let w = Witness::open(
        KeyPair::from_py_seed(format!("late{who}").as_bytes()),
        Registry::from_json(&regj).unwrap(),
        &cid,
        Store::memory(),
        Default::default(),
        Box::new(move || n2.load(Ordering::SeqCst) as i128),
    )
    .unwrap();
    World {
        keys,
        cid,
        w,
        now,
        owner: KeyPair::from_py_seed(b"late-owner"),
    }
}

impl World {
    fn req(&self, gen: i128, memo: &str) -> (Json, String, String) {
        spend_request(&self.owner, &self.cid, "salt", gen, EXPIRES, memo)
    }
    /// A seal of `(sigil, gen, tid)` by the members `by` (indexes into the charter).
    fn seal(&self, by: &[usize], sigil: &str, gen: i128, tid: &str) -> Json {
        let votes: Vec<Json> = by
            .iter()
            .map(|&i| vote(&self.keys[i], &self.cid, sigil, gen, tid, 5))
            .collect();
        seal_from_votes(&votes)
    }
    fn late(&self) {
        self.now.store(5000, Ordering::SeqCst);
    }
}

fn with(req: &Json, seal: Json) -> Json {
    let mut r = req.clone();
    if let Json::Obj(m) = &mut r {
        m.insert("seal".into(), seal);
    }
    r
}

fn expired(r: &Result<Json, Error>) -> bool {
    matches!(r, Err(Error::Rejected(m)) if m == "authorisation expired")
}

#[test]
fn without_the_seal_an_expired_authorisation_binds_nothing() {
    let wd = world(4, 3);
    let (req, sigil, _) = wd.req(0, "a");
    wd.late();
    assert!(expired(&wd.w.spend(&req).0));
    assert!(wd.w.record(&sigil).is_none());
}

#[test]
fn a_valid_seal_of_the_transition_lets_an_unbound_member_bind_and_vote() {
    let wd = world(4, 3);
    let (req, sigil, tid) = wd.req(0, "a");
    wd.late();
    let seal = wd.seal(&[0, 1, 2], &sigil, 0, &tid);
    let v = wd.w.spend(&with(&req, seal.clone())).0.expect("late bind");
    assert_eq!(v.get("tid").and_then(Json::as_str), Some(tid.as_str()));
    assert_eq!(
        v.get("witness").and_then(Json::as_str),
        Some(wd.keys[3].pk.as_str())
    );
    let rec = wd.w.record(&sigil).unwrap();
    assert_eq!(rec.tid.as_deref(), Some(tid.as_str()));
    assert_eq!(
        rec.log.len(),
        1,
        "the binding is logged like any other (ADOPT keeps it)"
    );
    // The same vote again, with or without the seal.
    assert_eq!(wd.w.spend(&with(&req, seal)).0.unwrap(), v);
    assert_eq!(wd.w.spend(&req).0.unwrap(), v);
    assert_eq!(rec.votes.len(), 1);
}

#[test]
fn evidence_that_is_not_a_quorum_for_exactly_this_transition_binds_nothing() {
    let wd = world(4, 3);
    let (req, sigil, tid) = wd.req(0, "a");
    let (_, _, other) = wd.req(0, "b");
    wd.late();
    let good = wd.seal(&[0, 1, 2], &sigil, 0, &tid);
    let dup = {
        let v = vote(&wd.keys[0], &wd.cid, &sigil, 0, &tid, 5);
        seal_from_votes(&[v.clone(), v.clone(), v])
    };
    let mut cases: Vec<(&str, Json)> = vec![
        ("short", wd.seal(&[0, 1], &sigil, 0, &tid)),
        ("one member three times", dup),
        ("another tid", wd.seal(&[0, 1, 2], &sigil, 0, &other)),
        ("another generation", wd.seal(&[0, 1, 2], &sigil, 1, &tid)),
        (
            "another sigil",
            wd.seal(&[0, 1, 2], &"cd".repeat(32), 0, &tid),
        ),
        ("not a seal", Json::Int(7)),
        ("a string", Json::str("seal")),
        ("an empty object", obj([])),
        ("null", Json::Null),
    ];
    for (k, v) in [
        ("constellation", Json::str("ef".repeat(32))),
        ("version", Json::Int(1)),
        ("version", Json::Bool(false)),
        ("gen", Json::Bool(false)),
        ("votes", Json::Str("x".into())),
    ] {
        let mut s = good.clone();
        if let Json::Obj(m) = &mut s {
            m.insert(k.into(), v);
        }
        cases.push(("altered field", s));
    }
    for (name, seal) in cases {
        assert!(expired(&wd.w.spend(&with(&req, seal)).0), "{name}");
        assert!(wd.w.record(&sigil).is_none(), "{name}: nothing was stored");
    }
}

#[test]
fn a_seal_of_one_transition_does_not_bind_another_at_the_same_generation() {
    let wd = world(4, 3);
    let (_, sigil, tid) = wd.req(0, "a");
    let (req2, _, tid2) = wd.req(0, "b");
    wd.late();
    let seal = wd.seal(&[0, 1, 2], &sigil, 0, &tid);
    assert!(expired(&wd.w.spend(&with(&req2, seal)).0));
    assert!(wd.w.record(&sigil).is_none());
    assert_ne!(tid, tid2);
}

#[test]
fn a_member_bound_to_another_transition_stays_with_it() {
    let wd = world(4, 3);
    let (req, sigil, tid) = wd.req(0, "a");
    let (req2, _, tid2) = wd.req(0, "b");
    assert!(wd.w.spend(&req2).0.is_ok()); // live authorisation of the second transition
    wd.late();
    let seal = wd.seal(&[0, 1, 2], &sigil, 0, &tid);
    assert!(matches!(
        wd.w.spend(&with(&req, seal)).0,
        Err(Error::Conflict(_))
    ));
    assert_eq!(
        wd.w.record(&sigil).unwrap().tid.as_deref(),
        Some(tid2.as_str())
    );
}

#[test]
fn an_oversized_seal_is_no_evidence() {
    let wd = world(4, 3);
    let (req, sigil, tid) = wd.req(0, "a");
    wd.late();
    let mut seal = wd.seal(&[0, 1, 2], &sigil, 0, &tid);
    let pad = obj([
        ("witness", Json::str("00".repeat(32))),
        ("time", Json::Int(0)),
        ("sig", Json::str("00".repeat(64))),
    ]);
    if let Json::Obj(m) = &mut seal {
        if let Some(Json::Arr(vs)) = m.get_mut("votes") {
            for _ in 0..600 {
                vs.push(pad.clone());
            }
        }
    }
    assert!(seal.canonical().len() > MAX_SEAL_BYTES);
    assert!(expired(&wd.w.spend(&with(&req, seal)).0));
}

#[test]
fn a_bigger_home_needs_its_own_quorum() {
    // Seven members: f = 2, q = 5. Four votes are not a seal, five are.
    let wd = world(7, 6);
    let (req, sigil, tid) = wd.req(0, "a");
    wd.late();
    assert!(expired(
        &wd.w
            .spend(&with(&req, wd.seal(&[0, 1, 2, 3], &sigil, 0, &tid)))
            .0
    ));
    assert!(wd
        .w
        .spend(&with(&req, wd.seal(&[0, 1, 2, 3, 4], &sigil, 0, &tid)))
        .0
        .is_ok());
}

#[test]
fn a_late_request_that_is_not_late_never_looks_at_the_seal() {
    // Before the expiry the ordinary path binds, whatever the request carries.
    let wd = world(4, 3);
    let (req, sigil, _) = wd.req(0, "a");
    assert!(wd.w.spend(&with(&req, Json::Int(7))).0.is_ok());
    assert!(wd.w.record(&sigil).is_some());
}

// ---- SPEC §5.1 step 4b: the one request a stamped witness takes without a stamp

/// A stamped witness whose two shared budgets for unstamped requests both have `rate`/`burst`.
fn stamped_world(rate: f64, burst: u32) -> World {
    let limit = || RateLimiter::new(rate, burst).unwrap();
    let mut t = world(4, 3);
    t.w =
        t.w.with_stamps(StampKey::generate(512))
            .with_stampless_check_limit(limit())
            .with_stampless_limit(limit());
    t
}

fn unstamped(r: &Result<Json, Error>) -> bool {
    matches!(r, Err(Error::Rejected(m)) if m == "missing or spent stamp")
}

#[test]
fn a_full_quorum_seal_binds_without_a_stamp_live_or_expired() {
    for now in [0, 5000] {
        let t = stamped_world(1.0, 4);
        t.now.store(now, Ordering::SeqCst);
        let (r, s, tid) = t.req(0, "a");
        assert!(unstamped(&t.w.spend(&r).0), "no seal, no free spend");
        let good = with(&r, t.seal(&[0, 1, 2], &s, 0, &tid));
        assert!(t.w.spend(&good).0.is_ok());
        // Bound: no new work to do, so no free pass (the vote is public in STATUS).
        assert!(unstamped(&t.w.spend(&good).0));
    }
}

#[test]
fn short_padded_foreign_and_badly_stamped_requests_are_refused() {
    let t = stamped_world(1.0, 4);
    let (r, s, tid) = t.req(0, "a");
    for bad in [
        t.seal(&[0, 1], &s, 0, &tid),
        t.seal(&[0, 1, 1], &s, 0, &tid),
        t.seal(&[0, 1, 2, 0, 1], &s, 0, &tid),
        t.seal(&[0, 1, 2], &s, 1, &tid),
        t.seal(&[0, 1, 2], &s, 0, &"ab".repeat(32)),
        Json::str("seal"),
    ] {
        assert!(unstamped(&t.w.spend(&with(&r, bad)).0));
    }
    let mut stamped = with(&r, t.seal(&[0, 1, 2], &s, 0, &tid));
    if let Json::Obj(m) = &mut stamped {
        m.insert(
            "stamp".into(),
            obj([("serial", "00".into()), ("sig", "1".into())]),
        );
    }
    assert!(unstamped(&t.w.spend(&stamped).0));
}

/// `seal` with every vote signature replaced by one that depends on `n`: a forgery of its own.
fn forge(seal: &Json, n: u32) -> Json {
    let mut forged = seal.clone();
    if let Json::Obj(m) = &mut forged {
        if let Some(Json::Arr(votes)) = m.get_mut("votes") {
            for v in votes {
                if let Json::Obj(v) = v {
                    v.insert("sig".into(), Json::str(format!("{n:0128x}")));
                }
            }
        }
    }
    forged
}

#[test]
fn forged_seals_draw_on_a_bounded_budget_that_cheap_junk_does_not_touch() {
    let t = stamped_world(0.001, 2);
    let (r, s, tid) = t.req(0, "a");
    for _ in 0..20 {
        // short: refused on structure, no token taken
        assert!(unstamped(
            &t.w.spend(&with(&r, t.seal(&[0, 1], &s, 0, &tid))).0
        ));
    }
    let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
    for n in 1..=2 {
        assert!(unstamped(&t.w.spend(&with(&r, forge(&seal, n))).0));
    }
    // The budget is spent: even the good one waits, and binds nothing.
    assert!(unstamped(&t.w.spend(&with(&r, seal)).0));
    assert!(t.w.record(&s).is_none());
}

#[test]
fn a_repeated_bad_seal_takes_one_token_however_often_it_is_sent() {
    let t = stamped_world(0.001, 2);
    let (r, s, tid) = t.req(0, "a");
    let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
    let bad = with(&r, forge(&seal, 1));
    for i in 0..1000 {
        // from as many addresses as you like
        assert!(unstamped(&t.w.spend_for(&bad, Some(&format!("c{i}"))).0));
    }
    assert!(t.w.spend(&with(&r, seal)).0.is_ok());
}

/// The twin of `tests/test_stampless_budget.py` (the limiters refill too slowly to matter here).
#[test]
fn eight_addresses_cannot_use_up_the_shared_budget() {
    for (per_client, honest_gets_through) in [(1_000_000, false), (4, true)] {
        let mut t = stamped_world(0.001, 40);
        t.w =
            t.w.with_stampless_failure_limit(RateLimiter::new(0.001, per_client).unwrap());
        if per_client == 1_000_000 {
            // the control has no per-client measure at all: no client ever loses its standing
            t.w =
                t.w.with_stampless_standing_limit(RateLimiter::new(0.001, per_client).unwrap());
        }
        let (r, s, tid) = t.req(0, "a");
        let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
        for n in 0..400u32 {
            let who = format!("10.0.0.{}", n % 8);
            let bad = with(&r, forge(&seal, n + 1));
            assert!(unstamped(&t.w.spend_for(&bad, Some(&who)).0));
        }
        let good = t.w.spend_for(&with(&r, seal), Some("198.51.100.1")).0;
        assert_eq!(good.is_ok(), honest_gets_through, "{per_client}");
    }
}

#[test]
fn a_client_pays_only_for_work_that_ended_refused() {
    let mut t = stamped_world(0.001, 100);
    t.w =
        t.w.with_stampless_failure_limit(RateLimiter::new(0.001, 2).unwrap());
    let (r, s, tid) = t.req(0, "a");
    let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
    let bad = with(&r, forge(&seal, 1));
    assert!(unstamped(&t.w.spend_for(&bad, Some("me")).0)); // one of two
    assert!(t.w.spend_for(&with(&r, seal), Some("me")).0.is_ok()); // success is given back
    let (r2, s2, tid2) = t.req(1, "b");
    let seal2 = t.seal(&[0, 1, 2], &s2, 1, &tid2);
    assert_eq!(s, s2);
    // bound now, so refused on structure: nothing charged
    assert!(unstamped(&t.w.spend_for(&with(&r2, seal2), Some("me")).0));
}

#[test]
fn forgeries_and_bad_authorisations_take_nothing_from_the_budget_genuine_seals_use() {
    let mut t = stamped_world(0.001, 100);
    t.w =
        t.w.with_stampless_limit(RateLimiter::new(0.001, 1).unwrap());
    let (r, s, tid) = t.req(0, "a");
    let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
    for n in 1..=20 {
        assert!(unstamped(&t.w.spend(&with(&r, forge(&seal, n))).0));
    }
    // A genuine seal whose authorisation does not satisfy the lock: named as such, and free of it too.
    let mut bad = with(&r, seal.clone());
    if let Json::Obj(m) = &mut bad {
        if let Some(Json::Obj(u)) = m.get_mut("unlock") {
            u.insert("sigs".into(), Json::Obj(Default::default()));
        }
    }
    for _ in 0..2 {
        let got = t.w.spend(&bad).0;
        assert!(got.is_err());
    }
    assert!(t.w.spend(&with(&r, seal)).0.is_ok()); // the one token was still there
}

/// The twin of `test_one_refusal_moves_a_client_to_the_repeat_budget_for_an_hour`: after one refusal a
/// client also needs the smaller budget, which here holds one token that is already taken.
#[test]
fn a_client_with_a_refusal_is_served_only_above_the_reserve() {
    let mut t = stamped_world(0.001, 100);
    // one check more than the reserve (`STAMPLESS_CHECK_RESERVE`): the forgery takes it
    t.w =
        t.w.with_stampless_check_limit(RateLimiter::new(0.001, 65).unwrap())
            .with_stampless_standing_limit(RateLimiter::new(0.001, 1).unwrap())
            .with_stampless_failure_limit(RateLimiter::new(0.001, 2).unwrap());
    let (r, s, tid) = t.req(0, "a");
    let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
    let bad = with(&r, forge(&seal, 1));
    assert!(unstamped(&t.w.spend_for(&bad, Some("me")).0)); // its standing is gone
    let good = with(&r, seal);
    for _ in 0..5 {
        // no work, so no failure is charged either: the same answer each time
        assert!(unstamped(&t.w.spend_for(&good, Some("me")).0));
    }
    assert!(t.w.record(&s).is_none());
    assert!(t.w.spend_for(&good, Some("honest")).0.is_ok()); // good standing: into the reserve
}

#[test]
fn a_success_keeps_a_clients_good_standing() {
    let mut t = stamped_world(0.001, 100);
    t.w =
        t.w.with_stampless_check_limit(RateLimiter::new(0.001, 8).unwrap()) // all reserve
            .with_stampless_standing_limit(RateLimiter::new(0.001, 1).unwrap());
    for salt in ["one", "two", "three"] {
        // in turn after the first success: none of them could be served with a refusal to the name
        let (r, s, tid) = spend_request(&t.owner, &t.cid, salt, 0, EXPIRES, "a");
        let seal = t.seal(&[0, 1, 2], &s, 0, &tid);
        assert!(
            t.w.spend_for(&with(&r, seal), Some("me")).0.is_ok(),
            "{salt}"
        );
    }
}
