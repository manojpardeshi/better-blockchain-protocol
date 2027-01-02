//! A hand-over in pages (`sigil_witness::paging`), fed what an admin-token holder may send.
//!
//! Input: one size byte, then bodies separated by 0xff (at most 8).
//!
//! * the first body, if a list of snapshots, is cut into pages: every page must be canonical, and
//!   the union ADOPT takes of the pages must equal the union of the snapshots;
//! * the same bytes as pages (canonical or not) must be grouped or refused, never panic;
//! * the bodies drive one `Staging` (`handover_begin`, then pages, then the commit's check): it
//!   completes only with every page it was told of.
#![no_main]
use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Instant;

use libfuzzer_sys::fuzz_target;
use sigil_witness::json::{obj, parse, Json};
use sigil_witness::paging::{cut, page_digest, Source, Staging};

fn union(from: Source<'_>) -> Option<BTreeMap<String, Vec<Vec<u8>>>> {
    let mut out = BTreeMap::new();
    from.for_each_group(|group| {
        for (sigil, (log, _)) in group {
            let log = log.iter().map(Json::canonical).collect();
            assert!(out.insert(sigil, log).is_none(), "a sigil in two groups");
        }
    })
    .ok()?;
    Some(out)
}

fuzz_target!(|data: &[u8]| {
    let Some((&size, rest)) = data.split_first() else {
        return;
    };
    let bodies: Vec<&[u8]> = rest.split(|&b| b == 0xff).take(8).collect();
    if let Ok(Json::Arr(snapshots)) = parse(bodies[0]) {
        let want = union(Source::Snapshots(&snapshots)).expect("snapshots are never refused");
        let logs: Vec<(String, Vec<Vec<u8>>)> = want.clone().into_iter().collect();
        let pages: Vec<Arc<Vec<u8>>> = cut(&logs, usize::from(size) + 1)
            .into_iter()
            .map(Arc::new)
            .collect();
        for p in &pages {
            assert_eq!(parse(p).expect("a page is JSON").canonical(), **p);
        }
        assert_eq!(
            union(Source::Pages(&pages)),
            Some(want),
            "pages lose nothing"
        );
    }
    let raw: Vec<Arc<Vec<u8>>> = bodies.iter().map(|b| Arc::new(b.to_vec())).collect();
    union(Source::Pages(&raw));

    let now = Instant::now();
    let mut staging = Staging::default();
    // The first body as a begin of its own, then one the other bodies are the pages of.
    if let Ok(b) = parse(bodies[0]) {
        let _ = staging.begin(&b, now);
        let _ = staging.page(&b, now);
    }
    let pages: Vec<Json> = bodies.iter().filter_map(|b| parse(b).ok()).collect();
    let canon: Vec<Vec<u8>> = pages.iter().map(Json::canonical).collect();
    let bytes: usize = canon.iter().map(Vec::len).sum();
    let begin = obj([
        ("constellation", Json::str("ab".repeat(32))),
        ("version", Json::Int(1)),
        ("charter", Json::str("cd".repeat(32))),
        (
            "pages",
            Json::Arr(canon.iter().map(|p| Json::str(page_digest(p))).collect()),
        ),
        ("bytes", Json::Int(bytes as i128)),
    ]);
    let Ok((name, _)) = staging.begin(&begin, now) else {
        return;
    };
    let mut accepted = true;
    for (i, page) in pages.iter().enumerate().skip(usize::from(size & 1)) {
        let body = obj([
            ("handover", Json::str(&name)),
            ("index", Json::Int(i as i128)),
            ("page", page.clone()),
        ]);
        accepted &= staging.page(&body, now).is_ok();
    }
    let done = staging.complete(&Json::str(&name), now);
    if let Ok((_, _, got)) = &done {
        assert!(got.len() == pages.len() && got.iter().zip(&canon).all(|(a, b)| **a == *b));
    }
    assert_eq!(
        done.is_ok(),
        accepted && (size & 1 == 0 || pages.is_empty())
    );
});
