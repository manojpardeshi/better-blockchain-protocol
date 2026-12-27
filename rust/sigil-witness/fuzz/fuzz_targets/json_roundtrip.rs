//! `json::parse` never panics; it gives the value or the error message that the recursive parser
//! it replaced gives (`../../tests/json_reference`); canonical output is ASCII, re-parses to the
//! same value, and is a fixpoint.
#![no_main]
use libfuzzer_sys::fuzz_target;
use sigil_witness::json::{parse, parse_with_depth, MAX_DEPTH};

#[path = "../../tests/json_reference/mod.rs"]
mod reference;

fn differ(data: &[u8], depth: usize) {
    let want = reference::parse_with_depth(data, depth);
    let got = parse_with_depth(data, depth);
    assert_eq!(got, want, "depth limit {depth}");
    if let (Ok(a), Ok(b)) = (got, want) {
        assert_eq!(a.canonical(), b.canonical(), "depth limit {depth}");
    }
}

fuzz_target!(|data: &[u8]| {
    // Before the known-bug filter: the inputs it skips are where a `\u` scanner can go wrong.
    differ(data, MAX_DEPTH);
    differ(data, data.len() % 4);
    if cfg!(feature = "skip_known_bugs")
        && sigil_witness_proofs::fuzzgen::hits_known_parser_panic(data)
    {
        return;
    }
    if let Ok(v) = parse(data) {
        let c = v.canonical();
        assert!(c.is_ascii(), "canonical output is not ASCII");
        let v2 = parse(&c).expect("canonical output must parse");
        assert_eq!(v2, v, "canonical output parses to another value");
        assert_eq!(v2.canonical(), c, "canonical encoding is not a fixpoint");
    }
});
