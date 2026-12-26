//! Exhaustive bounded panic-freedom checks of the REAL `json::parse` (Kani could not finish
//! these: symbolic bytes through `from_utf8`, map and number code ran out of memory or time).
//!
//! The alphabet has JSON punctuation, escapes, digits, literal starts, whitespace and the bytes
//! of multi-byte UTF-8 characters (é = c3 a9, € = e2 82 ac) plus a stray continuation byte.

use std::panic;

const ALPHABET: [u8; 20] = [
    b'"', b'\\', b'u', b'0', b'1', b'a', b'[', b']', b'{', b'}', b':', b',', b'-', b'n', b' ',
    b'.', 0xc3, 0xa9, 0xe2, 0x82,
];

fn panics(input: &[u8]) -> bool {
    panic::catch_unwind(|| {
        if let Ok(v) = sigil_witness::json::parse(input) {
            let c = v.canonical();
            assert_eq!(sigil_witness::json::parse(&c).map(|w| w.canonical()), Ok(c));
        }
    })
    .is_err()
}

fn for_all(prefix: &[u8], n: usize, f: &mut dyn FnMut(&[u8])) {
    let mut buf = prefix.to_vec();
    fn go(buf: &mut Vec<u8>, left: usize, f: &mut dyn FnMut(&[u8])) {
        f(buf);
        if left == 0 {
            return;
        }
        for &b in &ALPHABET {
            buf.push(b);
            go(buf, left - 1, f);
            buf.pop();
        }
    }
    go(&mut buf, n, f);
}

/// Every input of up to 5 bytes over the alphabet: no panic, and canonical output round-trips.
#[test]
fn parse_never_panics_on_short_inputs() {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let mut n = 0u64;
    let mut bad = Vec::new();
    for_all(b"", 5, &mut |s| {
        n += 1;
        if panics(s) {
            bad.push(s.to_vec());
        }
    });
    panic::set_hook(hook);
    eprintln!("RESULT: {n} inputs of <= 5 bytes, {} panics", bad.len());
    assert!(bad.is_empty(), "panics on {:?}", &bad[..bad.len().min(5)]);
}

/// Every `"\u` followed by up to 5 alphabet bytes. Failed before the bug 1 fix
/// (e.g. `"\u11` + `é` ...).
#[test]
fn parse_never_panics_after_unicode_escape() {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let mut n = 0u64;
    let mut bad = Vec::new();
    for_all(b"\"\\u", 5, &mut |s| {
        n += 1;
        if panics(s) {
            bad.push(String::from_utf8_lossy(s).into_owned());
        }
    });
    panic::set_hook(hook);
    eprintln!(
        "RESULT: {n} inputs, {} panics, e.g. {:?}",
        bad.len(),
        &bad[..bad.len().min(3)]
    );
    assert!(bad.is_empty(), "{} of {n} inputs panic", bad.len());
}

/// Exactly the statement of the Kani harness `parse_no_panic_4`, which does not finish: the real
/// `json::parse` does not panic on any valid-UTF-8 input of up to 4 bytes (`.`, `e`, `E`
/// included here). Input that is not UTF-8 is refused by `from_utf8` before the parser sees it.
#[test]
fn parse_never_panics_on_any_utf8_of_4_bytes() {
    let chars: [Vec<char>; 4] = std::array::from_fn(|w| {
        ('\0'..=char::MAX)
            .filter(|c| c.len_utf8() == w + 1)
            .collect()
    });
    fn go(chars: &[Vec<char>; 4], buf: &mut [u8; 4], len: usize, n: &mut u64) {
        std::hint::black_box(sigil_witness::json::parse(&buf[..len])).ok();
        *n += 1;
        for of_width in chars.iter().take(4 - len) {
            for &c in of_width {
                let w = c.encode_utf8(&mut buf[len..]).len();
                go(chars, buf, len + w, n);
            }
        }
    }
    // Four threads, each taking every fourth first char of every width.
    let total: u64 = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|part| {
                let chars = &chars;
                scope.spawn(move || {
                    let mut n = 0u64;
                    let mut buf = [0u8; 4];
                    for of_width in chars {
                        for &c in of_width.iter().skip(part).step_by(4) {
                            let w = c.encode_utf8(&mut buf).len();
                            go(chars, &mut buf, w, &mut n);
                        }
                    }
                    n
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("panicked"))
            .sum()
    });
    eprintln!("RESULT: {} inputs of <= 4 bytes of valid UTF-8", total + 1);
    assert!(sigil_witness::json::parse(b"").is_err());
}

/// The shape of the Kani harness `parse_unicode_escape_finds_bug_1` (`"\u` and up to 5 more
/// bytes of UTF-8), over characters of every width and every class `hex4` and `string` tell apart.
#[test]
fn parse_never_panics_after_unicode_escape_any_width() {
    const CHARS: [&str; 16] = [
        "0", "9", "a", "f", "g", "D", "8", "u", "\"", "\\", " ", "\0", "é", "€", "\u{ffff}", "𝄞",
    ];
    fn go(buf: &mut Vec<u8>, left: usize, n: &mut u64) {
        std::hint::black_box(sigil_witness::json::parse(buf)).ok();
        *n += 1;
        for c in CHARS {
            if c.len() <= left {
                buf.extend_from_slice(c.as_bytes());
                go(buf, left - c.len(), n);
                buf.truncate(buf.len() - c.len());
            }
        }
    }
    let mut n = 0;
    go(&mut b"\"\\u".to_vec(), 5, &mut n);
    eprintln!("RESULT: {n} inputs");
}
