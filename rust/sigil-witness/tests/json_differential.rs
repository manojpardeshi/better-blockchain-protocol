//! The shipped JSON parser against the recursive parser it replaced (`json_reference`): the same
//! value or the same error message, on every input tried. A wire parser that starts to accept,
//! refuse or read something differently splits the witness from the reference implementation.
//!
//! `cargo test` runs the short corpus (seconds in a release build). The full one, as run when the
//! parser was replaced:
//! `cargo test --release --test json_differential -- --ignored --nocapture`.

mod json_reference;

use std::path::{Path, PathBuf};

use sigil_witness::json::{self, Json, MAX_DEPTH};

/// The limit the store reads its records with (`store.rs`).
const STORE_DEPTH: usize = MAX_DEPTH + 16;

/// The start of a result, for a failure message.
fn short(r: &Result<Json, json::ParseError>) -> String {
    format!("{r:?}").chars().take(300).collect()
}

fn check(input: &[u8], depth: usize) {
    let want = json_reference::parse_with_depth(input, depth);
    let got = json::parse_with_depth(input, depth);
    // `==` does not tell -0.0 from 0.0; the canonical encoding does.
    let same = match (&want, &got) {
        (Ok(a), Ok(b)) => a == b && a.canonical() == b.canonical(),
        (a, b) => a == b,
    };
    assert!(
        same,
        "depth limit {depth}, {} bytes starting {:?}: {} before, {} now",
        input.len(),
        String::from_utf8_lossy(&input[..input.len().min(200)]),
        short(&want),
        short(&got)
    );
}

/// Every concatenation of at most `n` of the `words`, after `prefix`.
fn words(words_: &[&[u8]], n: usize, prefix: &mut Vec<u8>, f: &mut dyn FnMut(&[u8])) {
    f(prefix);
    if n == 0 {
        return;
    }
    for w in words_ {
        let len = prefix.len();
        prefix.extend_from_slice(w);
        words(words_, n - 1, prefix, f);
        prefix.truncate(len);
    }
}

/// Every valid UTF-8 input of at most `max` bytes.
fn all_utf8(max: usize) -> u64 {
    fn go(chars: &[char], max: usize, buf: &mut [u8; 4], len: usize, n: &mut u64) {
        check(&buf[..len], MAX_DEPTH);
        *n += 1;
        for &c in chars {
            let w = c.len_utf8();
            if len + w > max {
                break; // `chars` are in order of width
            }
            c.encode_utf8(&mut buf[len..]);
            go(chars, max, buf, len + w, n);
        }
    }
    let chars: Vec<char> = (0..=0x10ffff).filter_map(char::from_u32).collect();
    let mut n = 0;
    go(&chars, max, &mut [0; 4], 0, &mut n);
    n
}

const FRAGMENTS: [&[u8]; 24] = [
    b"[",
    b"]",
    b"{",
    b"}",
    b",",
    b":",
    b" ",
    b"\"",
    b"\\",
    b"u",
    b"d800",
    b"dc00",
    b"00e9",
    b"0",
    b"1",
    b"-",
    b".",
    b"e",
    b"+",
    b"null",
    b"true",
    b"\"a\"",
    "é".as_bytes(),
    b"\x01",
];

fn fragment_strings(n: usize) -> u64 {
    let mut count = 0;
    words(&FRAGMENTS, n, &mut Vec::new(), &mut |w| {
        check(w, MAX_DEPTH);
        count += 1;
    });
    count
}

/// Every structure of at most `n` tokens at depth limits 0 to 3.
fn small_depths(n: usize) {
    let tokens: [&[u8]; 10] = [
        b"[", b"]", b"{", b"}", b",", b":", b"\"a\"", b"0", b" ", b"false",
    ];
    for depth in 0..4 {
        words(&tokens, n, &mut Vec::new(), &mut |w| check(w, depth));
    }
}

/// `count` random concatenations of larger fragments (xorshift with a fixed seed).
fn random_nestings(count: u64) {
    const TOKENS: [&str; 26] = [
        "[",
        "]",
        "{",
        "}",
        ",",
        ":",
        "\"k\"",
        "\"\\ud83d\\ude00\"",
        "\"\\u12",
        "1e400",
        "-0.5e-3",
        "170141183460469231731687303715884105728",
        "12",
        "true",
        "nul",
        " ",
        "\n",
        "[[[[",
        "]]]]",
        "{\"a\":",
        "\"",
        "é",
        "-0.0",
        "\t\r",
        "\\n",
        "{}",
    ];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    for _ in 0..count {
        let mut s = String::new();
        for _ in 0..next() % 30 {
            s.push_str(TOKENS[(next() % TOKENS.len() as u64) as usize]);
        }
        let depth = [2, 5, MAX_DEPTH][(next() % 3) as usize];
        check(s.as_bytes(), depth);
    }
}

/// Nestings around the two shipped limits, whole and cut short.
fn deep_nestings() {
    let around = [MAX_DEPTH - 1, MAX_DEPTH, MAX_DEPTH + 1, MAX_DEPTH + 2];
    let store = [
        STORE_DEPTH - 1,
        STORE_DEPTH,
        STORE_DEPTH + 1,
        STORE_DEPTH + 2,
    ];
    for d in around.into_iter().chain(store).chain([300, 5000]) {
        for (open, close) in [("[", "]"), ("{\"a\":", "}"), ("[{\"a\":", "}]")] {
            for leaf in ["", "1", "\"x\"", "[]", "{}"] {
                let text = format!("{}{leaf}{}", open.repeat(d), close.repeat(d));
                for limit in [MAX_DEPTH, STORE_DEPTH] {
                    check(text.as_bytes(), limit);
                    check(&text.as_bytes()[..text.len() - 1], limit);
                    check(&text.as_bytes()[..open.len() * d], limit);
                }
            }
        }
    }
}

fn files_under(dir: &Path, keep: &dyn Fn(&Path) -> bool, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for path in entries.filter_map(|e| e.ok()).map(|e| e.path()) {
        if path.is_dir() {
            files_under(&path, keep, out);
        } else if keep(&path) {
            out.push(path);
        }
    }
}

/// The document, its prefixes and one-byte changes of it: the near misses of a real message.
fn check_with_damage(text: &[u8]) {
    check(text, MAX_DEPTH);
    check(text, STORE_DEPTH);
    if text.len() > 400 {
        return;
    }
    for i in 0..text.len() {
        check(&text[..i], MAX_DEPTH);
        let mut t = text.to_vec();
        for c in *b"\"\\{}[],:0e.- x\x00\x80\xff" {
            t[i] = c;
            check(&t, MAX_DEPTH);
        }
    }
}

/// Every value inside a document, re-encoded, and every string in it read as a document.
fn check_parts(v: &Json, seen: &mut std::collections::HashSet<Vec<u8>>) {
    let text = v.canonical();
    if !seen.insert(text.clone()) {
        return;
    }
    check_with_damage(&text);
    match v {
        Json::Str(s) => check_with_damage(s.as_bytes()),
        Json::Arr(a) => a.iter().for_each(|x| check_parts(x, seen)),
        Json::Obj(m) => m.values().for_each(|x| check_parts(x, seen)),
        _ => {}
    }
}

/// The golden vectors, the other JSON files of the tests and the fuzz regression inputs.
#[test]
fn agrees_on_every_json_fixture() {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let is_json = |p: &Path| p.extension().is_some_and(|e| e == "json");
    let mut files = Vec::new();
    files_under(&here.join("tests"), &is_json, &mut files);
    files_under(&here.join("../../tests"), &is_json, &mut files);
    files_under(&here.join("fuzz/regressions"), &|_| true, &mut files);
    assert!(
        files.iter().any(|p| p.ends_with("vectors.json")),
        "the golden vectors are among {files:?}"
    );
    let mut seen = std::collections::HashSet::new();
    for file in files {
        let text = std::fs::read(&file).unwrap();
        check(&text, MAX_DEPTH);
        check(&text, STORE_DEPTH);
        if let Ok(v) = json_reference::parse(&text) {
            check_parts(&v, &mut seen);
        }
    }
    assert!(seen.len() > 1000, "only {} documents", seen.len());
}

#[test]
fn agrees_on_every_utf8_input_of_3_bytes() {
    assert!(all_utf8(3) > 2_000_000);
}

#[test]
fn agrees_on_fragment_strings_and_nestings() {
    fragment_strings(4);
    small_depths(5);
    random_nestings(200_000);
    deep_nestings();
}

#[test]
#[ignore = "the full corpus: minutes in a release build"]
fn agrees_on_the_full_corpus() {
    std::thread::scope(|s| {
        s.spawn(|| println!("utf8 <= 4 bytes: {}", all_utf8(4)));
        s.spawn(|| println!("fragment strings <= 6: {}", fragment_strings(6)));
        s.spawn(|| small_depths(7));
        s.spawn(|| random_nestings(5_000_000));
    });
    deep_nestings();
}
