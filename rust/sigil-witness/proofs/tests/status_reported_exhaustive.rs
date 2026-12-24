//! Exhaustive bounded check of the REAL `witness::status_reported`, the selection behind STATUS
//! evidence and the wallet proof's F1 (what a member holds, it reports) and its converse (it
//! names nothing else). Kani ran out of memory on it (a `Vec` of symbolic length).
//!
//! The function only compares generations and tids for equality, so a few distinct values stand
//! for any: every input with up to 2 candidates, 3 votes (each with or without a readable
//! generation and tid) and a binding or none, over generations {0, 1, 2} and tids {0, 1, 2}.

use sigil_witness::witness::status_reported;

/// Every list of up to `n` items.
fn lists<T: Copy>(items: &[T], n: usize) -> Vec<Vec<T>> {
    let mut out: Vec<Vec<T>> = vec![vec![]];
    let mut last = 0;
    for _ in 0..n {
        let end = out.len();
        for i in last..end {
            for &x in items {
                let mut l = out[i].clone();
                l.push(x);
                out.push(l);
            }
        }
        last = end;
    }
    out
}

#[test]
fn status_reports_exactly_what_is_held() {
    let pairs: Vec<(i128, u8)> = (0..3).flat_map(|g| (0..3).map(move |t| (g, t))).collect();
    let gens = [None, Some(0), Some(1), Some(2)];
    let tids = [None, Some(0u8), Some(1), Some(2)];
    let votes: Vec<(Option<i128>, Option<u8>)> = gens
        .iter()
        .flat_map(|&g| tids.iter().map(move |&t| (g, t)))
        .collect();
    let bindings: Vec<Option<(i128, u8)>> = std::iter::once(None)
        .chain(pairs.iter().copied().map(Some))
        .collect();
    let (cands, votes) = (lists(&pairs, 2), lists(&votes, 3));
    let gen = 1;
    let mut n = 0u64;
    for c in &cands {
        for v in &votes {
            for &b in &bindings {
                let got = status_reported(gen, c.iter().copied(), b, v.iter().copied());
                n += 1;
                for &(g, t) in &pairs {
                    let held = c.contains(&(g, t))
                        || (g == gen && b == Some((g, t)))
                        || (g == gen && v.contains(&(Some(g), Some(t))));
                    let listed = got.iter().filter(|&&x| x == (g, t)).count();
                    assert_eq!(listed, usize::from(held), "{c:?} {b:?} {v:?}: ({g}, {t})");
                }
                assert!(got.iter().all(|x| pairs.contains(x)));
            }
        }
    }
    println!("{n} inputs");
}
