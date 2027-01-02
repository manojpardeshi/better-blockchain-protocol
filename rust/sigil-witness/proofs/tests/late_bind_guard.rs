//! The guard of the late bind (SPEC §5.1 step 4a) on the REAL witness: a SPEND on an expired
//! authorisation binds only if `req.seal` is a valid seal of exactly this binding. Every seal
//! below differs from a valid one in one respect; each must be refused and leave no record.
//! Kani proves the field comparison (`witness::seal_names`) for any values; this runs the whole
//! guard, signatures and size limit included.

use std::sync::atomic::AtomicI64;
use std::sync::Arc;

use sigil_witness::json::{Json, Map};
use sigil_witness::store::{Loaded, Store};
use sigil_witness::witness::MAX_SEAL_BYTES;
use sigil_witness_proofs::checker::open_witness;
use sigil_witness_proofs::world::{default_headers, signed_vote, World, C, D, NOW};

/// A seal over `(cid, version, sigil, gen, tid)` with votes of members `1..=n` of constellation
/// `by`.
#[allow(clippy::too_many_arguments)]
fn seal(
    world: &World,
    by: usize,
    n: usize,
    cid: &str,
    version: i128,
    sigil: &str,
    gen: i128,
    tid: &str,
) -> Json {
    let cons = &world.cons[by];
    let first = usize::from(by == C);
    let entries = cons.keys[first..first + n]
        .iter()
        .map(|k| {
            let v = signed_vote(k, cid, version, sigil, gen, tid, NOW);
            ["witness", "time", "sig"]
                .iter()
                .map(|f| (f.to_string(), v.get(f).cloned().expect("field")))
                .collect::<Map>()
        })
        .map(Json::Obj)
        .collect();
    let fields = [
        ("constellation", Json::str(cid)),
        ("version", Json::Int(version)),
        ("sigil", Json::str(sigil)),
        ("gen", Json::Int(gen)),
        ("tid", Json::str(tid)),
        ("votes", Json::Arr(entries)),
    ];
    Json::Obj(
        fields
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

#[test]
fn late_bind_only_for_a_seal_of_exactly_this_binding() {
    let world = World::new(&default_headers());
    let (c, d) = (&world.cons[C], &world.cons[D]);
    let (sigil, other_sigil) = (&world.sigils[0].sigil, &world.sigils[1].sigil);
    let (tid, other_tid) = (&world.headers[0].tid, &world.headers[1].tid);
    let good = seal(&world, C, c.q, &c.cid, 0, sigil, 0, tid);
    let without = |k: &str| {
        let mut s = good.clone();
        if let Json::Obj(m) = &mut s {
            m.remove(k);
        }
        s
    };
    let with = |k: &str, v: Json| {
        let mut s = good.clone();
        if let Json::Obj(m) = &mut s {
            m.insert(k.to_string(), v);
        }
        s
    };
    let mut bad = vec![
        ("none", None),
        ("not an object", Some(Json::str("seal"))),
        (
            "short of a quorum",
            Some(seal(&world, C, c.q - 1, &c.cid, 0, sigil, 0, tid)),
        ),
        (
            "another constellation",
            Some(seal(&world, D, d.q, &d.cid, 0, sigil, 0, tid)),
        ),
        (
            "another version",
            Some(seal(&world, C, c.q, &c.cid, 1, sigil, 0, tid)),
        ),
        (
            "another sigil",
            Some(seal(&world, C, c.q, &c.cid, 0, other_sigil, 0, tid)),
        ),
        (
            "another generation",
            Some(seal(&world, C, c.q, &c.cid, 0, sigil, 1, tid)),
        ),
        (
            "another transition",
            Some(seal(&world, C, c.q, &c.cid, 0, sigil, 0, other_tid)),
        ),
        (
            "too large",
            Some(with("pad", Json::str("x".repeat(MAX_SEAL_BYTES)))),
        ),
        // Genuine votes for something else under a header that claims this binding.
        (
            "claims another tid's votes",
            Some({
                let mut s = seal(&world, C, c.q, &c.cid, 0, sigil, 0, other_tid);
                if let Json::Obj(m) = &mut s {
                    m.insert("tid".into(), Json::str(tid));
                }
                s
            }),
        ),
    ];
    for k in ["constellation", "version", "sigil", "gen", "tid", "votes"] {
        bad.push(("a field missing", Some(without(k))));
        bad.push(("a field null", Some(with(k, Json::Null))));
    }
    let attempt = |s: Option<&Json>| {
        let clock = Arc::new(AtomicI64::new(NOW as i64));
        let w = open_witness(&world, Store::memory(), Loaded::default(), clock);
        let mut req = world.spend_request(0, 0, true, true);
        if let (Some(s), Json::Obj(m)) = (s, &mut req) {
            m.insert("seal".into(), s.clone());
        }
        let ok = w.spend(&req).0.is_ok();
        (ok, w.record(sigil).and_then(|r| r.tid))
    };
    for (name, s) in &bad {
        assert_eq!(attempt(s.as_ref()), (false, None), "bound late on: {name}");
    }
    assert_eq!(attempt(Some(&good)), (true, Some(tid.clone())));
}
