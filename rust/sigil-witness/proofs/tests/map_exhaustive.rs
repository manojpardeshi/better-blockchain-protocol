//! Exhaustive bounded checks of the shipped `json::Map` and of the derived `Clone` of `Json`,
//! where Kani's harnesses stop: `Map` over heap `String` keys (Kani proves the lookup and insert
//! it is made of over `u8` pairs), and `Clone`, which no harness gets through. A separate, weaker
//! kind of evidence than a proof (docs/VERIFY_RUST.md section 2.5).

use std::collections::BTreeMap;

use sigil_witness::json::{obj, Json, Map};

const KEYS: [&str; 9] = ["", "a", "aa", "ab", "b", "é", "\u{ffff}", "😀", "z"];

fn same(m: &Map, want: &BTreeMap<String, Json>) {
    assert_eq!(m.len(), want.len());
    assert!(m.iter().eq(want.iter()));
    for k in KEYS {
        assert_eq!(m.get(k), want.get(k));
        assert_eq!(m.contains_key(k), want.contains_key(k));
    }
}

/// Every sequence of up to `left` inserts of the keys, against `BTreeMap`.
fn every_insert(m: &Map, want: &BTreeMap<String, Json>, left: usize, n: &mut u64) {
    *n += 1;
    same(m, want);
    for k in KEYS {
        let mut removed = m.clone();
        assert_eq!(removed.remove(k), want.clone().remove(k));
        assert!(!removed.contains_key(k));
    }
    if left == 0 {
        return;
    }
    for k in KEYS {
        let v = Json::Int(left as i128);
        let (mut m, mut want) = (m.clone(), want.clone());
        assert_eq!(
            m.insert(k.to_string(), v.clone()),
            want.insert(k.to_string(), v)
        );
        every_insert(&m, &want, left - 1, n);
    }
}

#[test]
fn insert_get_and_remove_agree_with_btreemap() {
    let mut n = 0;
    every_insert(&Map::new(), &BTreeMap::new(), 5, &mut n);
    println!("{n} objects");
}

/// Every order of inserting all the keys.
#[test]
fn every_insertion_order_of_nine_keys_gives_one_object() {
    fn go(m: &Map, left: &mut Vec<&'static str>, whole: &Map, n: &mut u64) {
        if left.is_empty() {
            *n += 1;
            assert!(m == whole);
            return;
        }
        for i in 0..left.len() {
            let k = left.remove(i);
            let mut m = m.clone();
            assert!(m.insert(k.to_string(), Json::str(k)).is_none());
            go(&m, left, whole, n);
            left.insert(i, k);
        }
    }
    let whole: Map = KEYS
        .iter()
        .map(|k| (k.to_string(), Json::str(*k)))
        .collect();
    let mut n = 0;
    go(&Map::new(), &mut KEYS.to_vec(), &whole, &mut n);
    assert_eq!(n, 362_880);
}

/// Every value of depth `<= depth` with at most two members per container.
fn values(depth: usize) -> Vec<Json> {
    let mut out = vec![
        Json::Null,
        Json::Bool(true),
        Json::Int(i128::MIN),
        Json::Float(-0.0),
        Json::str("é\0"),
        Json::Arr(vec![]),
        Json::Obj(Map::new()),
    ];
    if depth > 0 {
        let inner = values(depth - 1);
        // All pairs at the lower depths, a spread of them at the top.
        let step = (inner.len() / 60).max(1);
        let some: Vec<&Json> = inner.iter().step_by(step).collect();
        for a in &inner {
            out.push(Json::Arr(vec![a.clone()]));
            out.push(obj([("k", a.clone())]));
        }
        for a in &some {
            for b in &some {
                out.push(Json::Arr(vec![(*a).clone(), (*b).clone()]));
                out.push(obj([("k", (*a).clone()), ("l", (*b).clone())]));
            }
        }
    }
    out
}

#[test]
fn a_clone_is_equal() {
    let all = values(3);
    for v in &all {
        let c = v.clone();
        assert!(c == *v);
        assert_eq!(c.canonical(), v.canonical());
    }
    println!("{} values", all.len());
}
