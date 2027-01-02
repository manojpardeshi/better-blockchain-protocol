//! Exhaustive bounded check of the REAL `proofs::votes_of_seal`, over the statement of the Kani
//! harnesses `votes_of_seal_shapes_*`, which do not finish: an entry never overrides the seal's
//! constellation/version/sigil/gen/tid, keeps its own witness/time/sig, and an entry that is not
//! exactly `{witness, time, sig}` refuses the whole seal. All 48 key shapes of one entry (each
//! subset of the own keys, with no extra key or one of the five seal fields), with values of
//! every JSON type, alone and in every ordered pair.

use sigil_witness::json::{obj, Json, Map};
use sigil_witness::proofs::votes_of_seal;

const COMMON: [&str; 5] = ["constellation", "version", "sigil", "gen", "tid"];
const OWN: [&str; 3] = ["witness", "time", "sig"];
const TYPES: usize = 6;

/// A value of type `kind`, distinct for each `tag` where the type allows it.
fn value(kind: usize, tag: i128) -> Json {
    match kind {
        0 => Json::Int(tag),
        1 => Json::str(format!("s{tag}")),
        2 => Json::Null,
        3 => Json::Bool(tag % 2 == 0),
        4 => Json::Arr(vec![Json::Int(tag)]),
        _ => obj([("v", Json::Int(tag))]),
    }
}

/// `(mask of own keys, extra seal field or 5 for none)`.
fn entry(mask: usize, extra: usize, kind: usize, tag: i128) -> Json {
    let mut m = Map::new();
    for (i, k) in OWN.iter().enumerate() {
        if mask & (1 << i) != 0 {
            m.insert(k.to_string(), value(kind, tag + i as i128));
        }
    }
    if extra < COMMON.len() {
        m.insert(COMMON[extra].to_string(), value(kind, tag + 7));
    }
    Json::Obj(m)
}

#[test]
fn entries_never_override_the_seal_and_must_be_exact() {
    let shapes: Vec<(usize, usize)> = (0..8).flat_map(|m| (0..6).map(move |x| (m, x))).collect();
    let mut n = 0u64;
    for kind in 0..TYPES {
        let mut common = Map::new();
        for (i, k) in COMMON.iter().enumerate() {
            common.insert(k.to_string(), value(kind, 100 + i as i128));
        }
        let check = |shape: &[(usize, usize)]| {
            let entries: Vec<Json> = shape
                .iter()
                .enumerate()
                .map(|(i, &(m, x))| entry(m, x, kind, 1000 * (i as i128 + 1)))
                .collect();
            let mut s = common.clone();
            s.insert("votes".into(), Json::Arr(entries.clone()));
            let exact = shape.iter().all(|&s| s == (0b111, COMMON.len()));
            match votes_of_seal(&Json::Obj(s.clone())) {
                Some(votes) => {
                    assert!(exact, "accepted {shape:?}");
                    assert_eq!(votes.len(), entries.len());
                    for (v, e) in votes.iter().zip(&entries) {
                        assert_eq!(v.as_obj().expect("object").len(), 8);
                        for k in COMMON {
                            assert_eq!(v.get(k), s.get(k));
                        }
                        for k in OWN {
                            assert_eq!(v.get(k), e.get(k));
                        }
                    }
                }
                None => assert!(!exact, "refused {shape:?}"),
            }
        };
        check(&[]);
        for &a in &shapes {
            check(&[a]);
            n += 1;
            for &b in &shapes {
                check(&[a, b]);
                n += 1;
            }
        }
        // A seal missing a field, or whose votes are not a list of objects.
        for k in COMMON.iter().chain(&["votes"]) {
            let mut s = common.clone();
            s.insert("votes".into(), Json::Arr(vec![]));
            s.remove(k);
            assert!(votes_of_seal(&Json::Obj(s)).is_none(), "without {k}");
        }
        for bad in (0..TYPES).map(|t| value(t, 1)) {
            let mut s = common.clone();
            if !matches!(bad, Json::Arr(_)) {
                s.insert("votes".into(), bad.clone());
                assert!(votes_of_seal(&Json::Obj(s.clone())).is_none());
            }
            if !matches!(bad, Json::Obj(_)) {
                s.insert("votes".into(), Json::Arr(vec![bad]));
                assert!(votes_of_seal(&Json::Obj(s)).is_none());
            }
        }
    }
    println!("{n} seals of one or two entries");
}

/// Seals of up to 12 entries (the harnesses over the real `collect_votes` stop at 4): all good,
/// or any one of them any other shape. Every vote, once, in order.
#[test]
fn a_seal_of_many_entries_gives_every_vote_in_order_or_nothing() {
    let mut common = Map::new();
    for (i, k) in COMMON.iter().enumerate() {
        common.insert(k.to_string(), value(0, 100 + i as i128));
    }
    for n in 0..=12usize {
        let good: Vec<Json> = (0..n)
            .map(|i| entry(0b111, COMMON.len(), 0, 1000 * (i as i128 + 1)))
            .collect();
        let seal = |entries: Vec<Json>| {
            let mut s = common.clone();
            s.insert("votes".into(), Json::Arr(entries));
            Json::Obj(s)
        };
        let votes = votes_of_seal(&seal(good.clone())).expect("good entries");
        assert_eq!(votes.len(), n);
        for (v, e) in votes.iter().zip(&good) {
            for k in OWN {
                assert_eq!(v.get(k), e.get(k));
            }
        }
        for at in 0..n {
            for mask in 0..8 {
                for extra in 0..6 {
                    if (mask, extra) == (0b111, COMMON.len()) {
                        continue;
                    }
                    let mut entries = good.clone();
                    entries[at] = entry(mask, extra, 0, 5);
                    assert!(votes_of_seal(&seal(entries)).is_none());
                }
            }
        }
    }
}
