//! JSON values, a strict parser, and the canonical encoding of SPEC §2.
//!
//! The canonical form must be byte-identical to Python's
//! `json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)`
//! applied to the value Python's `json.loads` would produce from the same input:
//!
//! * object keys sorted by code point (Rust `String` ordering is UTF-8 byte order, which is the same);
//! * every character outside printable ASCII (0x20..=0x7e) escaped as `\uXXXX` (lowercase hex,
//!   UTF-16 surrogate pairs above U+FFFF), with the short escapes `\" \\ \n \r \t \b \f`;
//! * integers in decimal; a number with a fraction or exponent is a float, printed like Python's
//!   `repr(float)` (shortest round-trip digits, exponent form when the decimal point is at
//!   position <= -4 or > 16, `.0` appended to integral values);
//! * duplicate keys: the last one wins (as in Python).
//!
//! What cannot be represented here (lone UTF-16 surrogates, `NaN`/`Infinity`, integers beyond
//! i128, nesting deeper than [`MAX_DEPTH`], non-UTF-8 bytes) is refused. The reference refuses the
//! same request bodies (`sigil/encoding.py`, `load_wire_json` and `portable`; docs/WIRE.md
//! "Portable JSON"), so the two witnesses accept the same input.

use std::fmt::Write as _;

/// Deepest nesting the parser accepts (Python's limit is the interpreter recursion limit).
pub const MAX_DEPTH: usize = 256;

#[derive(Clone, Debug, PartialEq, Default)]
pub enum Json {
    #[default]
    Null,
    Bool(bool),
    Int(i128),
    Float(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Map),
}

/// A JSON object: its members sorted by key (code point order), keys unique.
///
/// A sorted vector instead of a `BTreeMap`: every vote, lock and header a witness keeps is a
/// small object, and a B-tree node costs about 600 bytes however few members it holds, which
/// made a Rust record about three times the size of the reference's (docs/COMPACTION.md §1).
/// Lookups are binary searches; objects are built in one go (`collect`, the parser), and the
/// rare `insert` into a large object costs a shift.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Map(Vec<(String, Json)>);

impl Map {
    pub fn new() -> Map {
        Map(Vec::new())
    }

    fn find(&self, k: &str) -> Result<usize, usize> {
        position(&self.0, |x| x.as_str().cmp(k))
    }

    pub fn get(&self, k: &str) -> Option<&Json> {
        lookup(&self.0, |x| x.as_str().cmp(k))
    }

    pub fn get_mut(&mut self, k: &str) -> Option<&mut Json> {
        self.find(k).ok().map(move |i| &mut self.0[i].1)
    }

    /// For Kani only: an object from members already in key order, without the sort (after which
    /// CBMC no longer knows the keys).
    #[cfg(kani)]
    pub fn of_sorted(v: Vec<(String, Json)>) -> Map {
        Map(v)
    }

    pub fn contains_key(&self, k: &str) -> bool {
        self.find(k).is_ok()
    }

    /// Insert or replace (the previous value is returned, as `BTreeMap::insert` does).
    pub fn insert(&mut self, k: String, v: Json) -> Option<Json> {
        let at = self.find(&k);
        place(&mut self.0, at, k, v)
    }

    pub fn remove(&mut self, k: &str) -> Option<Json> {
        self.find(k).ok().map(|i| self.0.remove(i).1)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&String, &Json)> + ExactSizeIterator + Clone {
        self.0.iter().map(|(k, v)| (k, v))
    }

    pub fn keys(&self) -> impl DoubleEndedIterator<Item = &String> + ExactSizeIterator + Clone {
        self.0.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &Json> + ExactSizeIterator + Clone {
        self.0.iter().map(|(_, v)| v)
    }
}

// The steps of `Map`'s lookup and insert, apart and generic so that Kani can check them for a
// symbolic number of members (it cannot make up a list of `String`s of symbolic length).

/// Where the member that `cmp` calls `Equal` is (`Ok`), or where it would go (`Err`), among
/// members sorted so that `cmp` answers `Less`, then at most one `Equal`, then `Greater`.
#[doc(hidden)]
pub fn position<K, V>(
    members: &[(K, V)],
    cmp: impl Fn(&K) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    members.binary_search_by(|(k, _)| cmp(k))
}

#[doc(hidden)]
pub fn lookup<K, V>(members: &[(K, V)], cmp: impl Fn(&K) -> std::cmp::Ordering) -> Option<&V> {
    position(members, cmp).ok().map(|i| &members[i].1)
}

/// Replace the value at `Ok(i)`, or insert `(k, v)` at `Err(i)`.
#[doc(hidden)]
pub fn place<K, V>(
    members: &mut Vec<(K, V)>,
    at: Result<usize, usize>,
    k: K,
    v: V,
) -> Option<V> {
    match at {
        Ok(i) => Some(std::mem::replace(&mut members[i].1, v)),
        Err(i) => {
            members.insert(i, (k, v));
            None
        }
    }
}

impl FromIterator<(String, Json)> for Map {
    /// Sorted by key; of duplicate keys the last one wins (as `BTreeMap` and Python's `dict`).
    fn from_iter<I: IntoIterator<Item = (String, Json)>>(it: I) -> Map {
        Map::of_members(it.into_iter().collect())
    }
}

impl Map {
    /// The object with these members: what `collect` builds. Apart from it so that the Kani
    /// harnesses can put a model in place of the sort, which is out of CBMC's reach.
    #[doc(hidden)]
    pub fn of_members(mut v: Vec<(String, Json)>) -> Map {
        v.sort_by(|a, b| a.0.cmp(&b.0)); // stable: duplicates keep their order
        let mut out: Vec<(String, Json)> = Vec::with_capacity(v.len());
        for (k, x) in v {
            match out.last_mut() {
                Some(last) if last.0 == k => last.1 = x,
                _ => out.push((k, x)),
            }
        }
        out.shrink_to_fit();
        Map(out)
    }
}

impl std::ops::Index<&str> for Map {
    type Output = Json;
    fn index(&self, k: &str) -> &Json {
        self.get(k).expect("no such key")
    }
}

impl<'a> IntoIterator for &'a Map {
    type Item = (&'a String, &'a Json);
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (String, Json)>,
        fn(&'a (String, Json)) -> (&'a String, &'a Json),
    >;
    fn into_iter(self) -> Self::IntoIter {
        fn pair(e: &(String, Json)) -> (&String, &Json) {
            (&e.0, &e.1)
        }
        self.0
            .iter()
            .map(pair as fn(&'a (String, Json)) -> (&'a String, &'a Json))
    }
}

impl IntoIterator for Map {
    type Item = (String, Json);
    type IntoIter = std::vec::IntoIter<(String, Json)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl Json {
    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    /// An integer (booleans are not integers, as in SPEC §2).
    pub fn as_int(&self) -> Option<i128> {
        match self {
            Json::Int(i) => Some(*i),
            _ => None,
        }
    }

    pub fn as_obj(&self) -> Option<&Map> {
        match self {
            Json::Obj(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&Vec<Json>> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }

    /// `obj[key]` for objects; `None` for a missing key or a non-object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        self.as_obj().and_then(|m| m.get(key))
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }

    /// Canonical encoding (SPEC §2).
    pub fn canonical(&self) -> Vec<u8> {
        let mut out = String::with_capacity(128);
        write_canonical(self, &mut out);
        out.into_bytes()
    }

    pub fn canonical_string(&self) -> String {
        let mut out = String::with_capacity(128);
        write_canonical(self, &mut out);
        out
    }
}

impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::Str(s.to_string())
    }
}
impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::Str(s)
    }
}
impl From<i128> for Json {
    fn from(i: i128) -> Json {
        Json::Int(i)
    }
}
impl From<bool> for Json {
    fn from(b: bool) -> Json {
        Json::Bool(b)
    }
}
impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(o: Option<T>) -> Json {
        o.map(Into::into).unwrap_or(Json::Null)
    }
}

/// Build an object from `(key, value)` pairs.
pub fn obj<const N: usize>(pairs: [(&str, Json); N]) -> Json {
    Json::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

// ------------------------------------------------------------------ encoding

pub fn write_canonical(v: &Json, out: &mut String) {
    match v {
        Json::Null => out.push_str("null"),
        Json::Bool(true) => out.push_str("true"),
        Json::Bool(false) => out.push_str("false"),
        Json::Int(i) => {
            let _ = write!(out, "{i}");
        }
        Json::Float(f) => out.push_str(&py_float_repr(*f)),
        Json::Str(s) => write_str(s, out),
        Json::Arr(a) => {
            out.push('[');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canonical(x, out);
            }
            out.push(']');
        }
        Json::Obj(m) => {
            out.push('{');
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_str(k, out);
                out.push(':');
                write_canonical(x, out);
            }
            out.push('}');
        }
    }
}

/// A string as Python's `ensure_ascii=True` encoder writes it.
pub fn write_str(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{:04x}", unit);
                }
            }
        }
    }
    out.push('"');
}

/// Python's `repr(float)` for a finite float.
pub fn py_float_repr(x: f64) -> String {
    debug_assert!(x.is_finite());
    if x == 0.0 {
        return if x.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    // Rust's `{:e}` gives the shortest digits that round-trip, e.g. "1.2345e-7".
    let s = format!("{:e}", x);
    let (mant, exp) = s.split_once('e').expect("LowerExp always has an exponent");
    let (neg, mant) = match mant.strip_prefix('-') {
        Some(m) => (true, m),
        None => (false, mant),
    };
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let exp: i32 = exp.parse().expect("integer exponent");
    let (digits, exp) = round_half_even(x, digits, exp);
    let decpt = exp + 1; // value = 0.DIGITS * 10^decpt
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if decpt <= -4 || decpt > 16 {
        out.push_str(&digits[..1]);
        if digits.len() > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        let e = decpt - 1;
        let _ = write!(out, "e{}{:02}", if e < 0 { '-' } else { '+' }, e.abs());
    } else if decpt <= 0 {
        out.push_str("0.");
        for _ in 0..(-decpt) {
            out.push('0');
        }
        out.push_str(&digits);
    } else if decpt as usize >= digits.len() {
        out.push_str(&digits);
        for _ in 0..(decpt as usize - digits.len()) {
            out.push('0');
        }
        out.push_str(".0");
    } else {
        out.push_str(&digits[..decpt as usize]);
        out.push('.');
        out.push_str(&digits[decpt as usize..]);
    }
    out
}

/// Python's `repr` breaks exact ties between two shortest round-tripping digit strings by
/// taking the even last digit (round-half-even); Rust's shortest formatting may take the odd
/// one. `digits`/`exp` are Rust's choice (`d.ddd x 10^exp`). There is a tie exactly when x's
/// exact decimal expansion is those digits' common prefix followed by a single 5.
fn round_half_even(x: f64, digits: String, exp: i32) -> (String, i32) {
    // A double's exact decimal expansion has at most 767 significant digits.
    let exact = format!("{:.767e}", x.abs());
    let Some((mant, e)) = exact.split_once('e') else {
        return (digits, exp);
    };
    let Ok(e) = e.parse::<i32>() else {
        return (digits, exp);
    };
    let full: String = mant.chars().filter(|c| *c != '.').collect();
    let full = full.trim_end_matches('0');
    let k = digits.len();
    if e != exp || full.len() != k + 1 || !full.ends_with('5') {
        return (digits, exp);
    }
    let low = &full[..k];
    if low.as_bytes()[k - 1].is_multiple_of(2) {
        return checked(x, low.trim_end_matches('0'), exp).unwrap_or((digits, exp));
    }
    // low + 1 in the last place, carrying; a carry out of the top digit raises the exponent.
    let mut up: Vec<u8> = low.bytes().collect();
    let mut i = k;
    loop {
        if i == 0 {
            up.insert(0, b'1');
            break;
        }
        i -= 1;
        if up[i] == b'9' {
            up[i] = b'0';
        } else {
            up[i] += 1;
            break;
        }
    }
    let (up_exp, up) = if up.len() > k {
        (exp + 1, &up[..k])
    } else {
        (exp, &up[..])
    };
    let up = String::from_utf8(up.to_vec()).expect("ASCII digits");
    let up = up.trim_end_matches('0');
    checked(x, up, up_exp).unwrap_or((digits, exp))
}

/// `digits x 10^exp` (as `d.ddd`) if it parses back to exactly `x`.
fn checked(x: f64, digits: &str, exp: i32) -> Option<(String, i32)> {
    if digits.is_empty() {
        return None;
    }
    let text = format!(
        "{}{}.{}0e{}",
        if x < 0.0 { "-" } else { "" },
        &digits[..1],
        &digits[1..],
        exp
    );
    (text.parse::<f64>().ok()? == x).then(|| (digits.to_string(), exp))
}

// ------------------------------------------------------------------- parsing

#[derive(Debug, Clone, PartialEq)]
pub struct ParseError(pub String);

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "invalid JSON: {}", self.0)
    }
}

impl std::error::Error for ParseError {}

pub fn parse(input: &[u8]) -> Result<Json, ParseError> {
    parse_with_depth(input, MAX_DEPTH)
}

/// [`parse`] with a different nesting limit. The store uses a larger one: a record nests what
/// a request carried a few levels deeper, and must always load again after a restart.
pub fn parse_with_depth(input: &[u8], max_depth: usize) -> Result<Json, ParseError> {
    let text = std::str::from_utf8(input).map_err(|_| ParseError("not UTF-8".into()))?;
    let mut tree = Tree::default();
    drive(text, max_depth, &mut tree).map_err(|e| error(e.what, e.at))?;
    Ok(tree.done)
}

pub fn parse_str(input: &str) -> Result<Json, ParseError> {
    parse(input.as_bytes())
}

// The three pure steps of the string scanner, apart so that Kani can check them (the parser as
// a whole is out of its reach).

/// Where the run of characters a string holds as written ends: the first `"`, `\` or control
/// byte at or after `i`, else the end of `s`. Those bytes are ASCII, so in UTF-8 the result is a
/// character boundary whenever `i` is one.
pub fn plain_run_end(s: &[u8], mut i: usize) -> usize {
    #[cfg_attr(kani, kani::loop_invariant(i >= on_entry(i) && i <= s.len()))]
    while i < s.len() && s[i] != b'"' && s[i] != b'\\' && s[i] >= 0x20 {
        i += 1;
    }
    i
}

/// The value of four hex digits (`b` is the four bytes after `\u`); `None` for anything else.
pub fn hex_quad(b: &[u8]) -> Option<u32> {
    let mut n = 0;
    for &c in b {
        match (c as char).to_digit(16) {
            Some(d) if c.is_ascii() => n = n * 16 + d,
            _ => return None,
        }
    }
    Some(n)
}

/// The code point of a surrogate pair whose first unit `hi` is a high surrogate; `None` unless
/// `lo` is a low one.
pub fn surrogate_pair(hi: u32, lo: u32) -> Option<u32> {
    (0xdc00..0xe000)
        .contains(&lo)
        .then(|| 0x10000 + ((hi - 0xd800) << 10) + (lo - 0xdc00))
}

/// Why a step of the parser failed, and at which byte.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fail {
    pub what: &'static str,
    pub at: usize,
}

/// What Kani needs to make up any result of a function it replaces by its contract. No control
/// flow reads the message.
#[cfg(kani)]
impl kani::Arbitrary for Fail {
    fn any() -> Fail {
        Fail {
            what: "",
            at: kani::any(),
        }
    }
}

/// The pre- and postconditions of the parser's steps, for Kani only: the contracts of
/// `number_end` and `escape` below, and what the harnesses and models of `string_body`, `step`
/// and `drive` assert and assume (proofs/src/kani_proofs.rs).
#[cfg(kani)]
pub mod contract {
    use super::{state_ok, Expect, Fail, Sink};

    /// A failure is at or after the start and inside the input.
    pub fn failed_inside(len: usize, i: usize, f: &Fail) -> bool {
        i <= f.at && f.at <= len
    }

    /// A token ended: further on, inside the input, just after an ASCII byte (so, in a `str`,
    /// on a character boundary).
    pub fn ended(s: &[u8], i: usize, j: usize) -> bool {
        i < j && j <= s.len() && s[j - 1] < 0x80
    }

    pub fn number_post(s: &[u8], i: usize, r: &Result<(usize, bool), Fail>) -> bool {
        match r {
            Ok((j, _)) => ended(s, i, *j) && s[*j - 1].is_ascii_digit(),
            Err(f) => failed_inside(s.len(), i, f),
        }
    }

    pub fn escape_post(s: &[u8], i: usize, r: &Result<(char, usize), Fail>) -> bool {
        match r {
            Ok((_, end)) => ended(s, i, *end),
            Err(f) => failed_inside(s.len(), i, f),
        }
    }

    /// What `string_body` is called with: just after an ASCII byte (the quote).
    pub fn string_pre(s: &[u8], i: usize) -> bool {
        1 <= i && i <= s.len() && s[i - 1] < 0x80
    }

    pub fn string_post(s: &[u8], i: usize, r: &Result<usize, Fail>) -> bool {
        match r {
            Ok(end) => ended(s, i, *end) && s[*end - 1] == b'"',
            Err(f) => failed_inside(s.len(), i, f),
        }
    }

    /// What of a sink the parser reads back: the number of open containers, and whether the
    /// innermost is an object (`false` when none is open).
    pub fn nesting(out: &impl Sink) -> (usize, bool) {
        let depth = out.depth();
        (depth, depth > 0 && out.in_object())
    }

    /// What `step` is called with: a position and a state that satisfies the invariant.
    pub fn step_pre(
        s: &[u8],
        i: usize,
        expect: Expect,
        max_depth: usize,
        out: &impl Sink,
    ) -> bool {
        i <= s.len() && state_ok(expect, out, max_depth)
    }

    /// The text is complete, with every container closed, or a step failed inside it.
    pub fn drive_post(len: usize, out: &impl Sink, r: &Result<(), Fail>) -> bool {
        match r {
            Ok(()) => out.depth() == 0,
            Err(f) => f.at <= len,
        }
    }

    /// `before` is the depth the step was called with.
    pub fn step_post(
        s: &[u8],
        i: usize,
        expect: Expect,
        max_depth: usize,
        (before, out): (usize, &impl Sink),
        r: &Result<Option<(usize, Expect)>, Fail>,
    ) -> bool {
        let after = out.depth();
        // One token opens or closes at most one container.
        let depth = after <= before.saturating_add(1) && before <= after.saturating_add(1);
        depth
            && match r {
                Ok(Some((j, next))) => ended(s, i, *j) && state_ok(*next, out, max_depth),
                Ok(None) => expect == Expect::AfterValue && after == 0,
                Err(f) => failed_inside(s.len(), i, f),
            }
    }
}

/// Under Kani a sink can be havocked: what a model of a function that writes to one does to it,
/// so that the model covers every write. Nothing in the witness build.
#[cfg(kani)]
pub use kani::Arbitrary as SinkBound;
#[cfg(not(kani))]
pub trait SinkBound {}
#[cfg(not(kani))]
impl<T> SinkBound for T {}

fn fail<T>(what: &'static str, at: usize) -> Result<T, Fail> {
    Err(Fail { what, at })
}

fn error(what: &str, at: usize) -> ParseError {
    // Under Kani the position is left out of the message: `format!` pulls the whole
    // formatting machinery into the model, which CBMC cannot finish the parser proofs with
    // (proofs/src/kani_proofs.rs). No control flow depends on the message.
    #[cfg(kani)]
    {
        let _ = at;
        ParseError(what.to_string())
    }
    #[cfg(not(kani))]
    ParseError(format!("{what} at byte {at}"))
}

// The lexing steps. Each takes the input and a position and says where it ends: none of them
// builds a value or recurses, so Kani checks each on its own.

/// Past the JSON whitespace at `i`.
pub fn ws_end(s: &[u8], mut i: usize) -> usize {
    #[cfg_attr(kani, kani::loop_invariant(
        i >= on_entry(i) && i <= s.len() && (i == on_entry(i) || s[i - 1] < 0x80)
    ))]
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | b'\r') {
        i += 1;
    }
    i
}

/// Past the digits at `i`.
fn digits_end(s: &[u8], mut i: usize) -> usize {
    #[cfg_attr(kani, kani::loop_invariant(
        i >= on_entry(i) && i <= s.len() && (i == on_entry(i) || s[i - 1].is_ascii_digit())
    ))]
    while i < s.len() && s[i].is_ascii_digit() {
        i += 1;
    }
    i
}

/// The end of the number that starts at `i`, and whether it is a float (has a fraction or an
/// exponent). Its text is not converted here.
#[cfg_attr(kani, kani::requires(start <= s.len()))]
#[cfg_attr(kani, kani::ensures(|r| contract::number_post(s, start, r)))]
pub fn number_end(s: &[u8], start: usize) -> Result<(usize, bool), Fail> {
    // (The contract speaks of `start`, which stays what it was.)
    let mut i = start;
    if s.get(i) == Some(&b'-') {
        i += 1;
    }
    match s.get(i) {
        Some(b'0') => i += 1,
        Some(c) if c.is_ascii_digit() => i = digits_end(s, i),
        _ => return fail("invalid number", i),
    }
    let mut float = false;
    if s.get(i) == Some(&b'.') {
        let end = digits_end(s, i + 1);
        if end == i + 1 {
            // Python's scanner stops before a bare '.', which then fails as extra data.
            return fail("invalid number", i);
        }
        (i, float) = (end, true);
    }
    if matches!(s.get(i), Some(b'e' | b'E')) {
        let sign = usize::from(matches!(s.get(i + 1), Some(b'+' | b'-')));
        let end = digits_end(s, i + 1 + sign);
        if end == i + 1 + sign {
            return fail("invalid number", i);
        }
        (i, float) = (end, true);
    }
    Ok((i, float))
}

/// The four hex digits at `i`: their value and the position after them.
fn hex4(src: &str, i: usize) -> Result<(u32, usize), Fail> {
    let s = src.as_bytes();
    if i + 4 > s.len() {
        return fail("truncated \\u escape", i);
    }
    // Bytes, not `str`: a multi-byte character here must be an error, not a slice panic.
    let Some(n) = hex_quad(&s[i..i + 4]) else {
        return fail("invalid \\u escape", i);
    };
    Ok((n, i + 4))
}

/// The escape whose letter is at `i` (just past the `\`): the character and the position after it.
#[cfg_attr(kani, kani::requires(i <= src.len()))]
#[cfg_attr(kani, kani::ensures(|r| contract::escape_post(src.as_bytes(), i, r)))]
pub fn escape(src: &str, i: usize) -> Result<(char, usize), Fail> {
    let s = src.as_bytes();
    let Some(&c) = s.get(i) else {
        return fail("unterminated escape", i);
    };
    let i = i + 1;
    let ch = match c {
        b'"' => '"',
        b'\\' => '\\',
        b'/' => '/',
        b'b' => '\u{8}',
        b'f' => '\u{c}',
        b'n' => '\n',
        b'r' => '\r',
        b't' => '\t',
        b'u' => {
            let (u, mut i) = hex4(src, i)?;
            let cp = if (0xd800..0xdc00).contains(&u) {
                // A high surrogate must be followed by an escaped low surrogate;
                // Python would keep a lone surrogate, which no Rust string can hold.
                if !s[i..].starts_with(b"\\u") {
                    return fail("lone surrogate", i);
                }
                let (lo, end) = hex4(src, i + 2)?;
                i = end;
                match surrogate_pair(u, lo) {
                    Some(cp) => cp,
                    None => return fail("lone surrogate", i),
                }
            } else if (0xdc00..0xe000).contains(&u) {
                return fail("lone surrogate", i);
            } else {
                u
            };
            let Some(ch) = char::from_u32(cp) else {
                return fail("invalid code point", i);
            };
            return Ok((ch, i));
        }
        _ => return fail("invalid escape", i),
    };
    Ok((ch, i))
}

/// Where the parser puts what it reads. [`Tree`] builds the [`Json`]; the Kani harnesses give
/// [`step`] one that only keeps the nesting depth.
pub trait Sink: SinkBound {
    /// How many arrays and objects are open.
    fn depth(&self) -> usize;
    /// Whether the innermost of them is an object (asked only when `depth() > 0`).
    fn in_object(&self) -> bool;
    fn open(&mut self, object: bool);
    /// Close the innermost container.
    fn close(&mut self);
    fn null_or_bool(&mut self, v: Option<bool>);
    /// The text of a number; a float has a fraction or an exponent.
    fn number(&mut self, text: &str, float: bool) -> Result<(), &'static str>;
    /// A run of characters of the string being read, taken as written.
    fn run(&mut self, run: &str);
    /// One character of it, from an escape.
    fn escaped(&mut self, c: char);
    /// The string is complete: an object key, or a value.
    fn end_string(&mut self, key: bool);
}

/// Does nothing. In a `str` the byte after an ASCII byte never continues a character, so when
/// `src[i - 1]` is ASCII, `i` is a character boundary. The Kani harnesses over inputs of any
/// length (whose input is any bytes) stub this to assume exactly that before `src` is sliced
/// at `i`.
pub fn utf8_fact(_src: &str, _i: usize) {}

/// The string whose opening quote is just before `i`, into `out`; returns the position after
/// the closing quote. Every turn of the loop takes a run and an escape, or ends.
pub fn string_body(src: &str, mut i: usize, out: &mut impl Sink) -> Result<usize, Fail> {
    let s = src.as_bytes();
    #[cfg_attr(kani, kani::loop_invariant(
        i >= on_entry(i) && i <= s.len() && i >= 1 && s[i - 1] < 0x80
    ))]
    loop {
        let start = i;
        utf8_fact(src, start);
        i = plain_run_end(s, i);
        out.run(&src[start..i]);
        match s.get(i) {
            None => return fail("unterminated string", i),
            Some(b'"') => return Ok(i + 1),
            Some(b'\\') => {
                let (c, end) = escape(src, i + 1)?;
                out.escaped(c);
                i = end;
            }
            Some(_) => return fail("control character in string", i),
        }
    }
}

/// What the parser expects next: the state of the structure, with the sink's open containers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expect {
    /// A value: the whole text, or what follows `:` or a `,` in an array.
    Value,
    /// What follows `[`: a value or `]`.
    FirstElement,
    /// What follows `{`: a key or `}`.
    FirstKey,
    /// The key that follows a `,` in an object.
    Key,
    Colon,
    /// What follows a value: `,` or the closing bracket, or nothing at the top level.
    AfterValue,
}

/// One step of the parser: the whitespace and then one token (with a string, all of it) at `i`.
/// `Ok(Some((j, next)))` with `j > i`; `Ok(None)` when the text is complete. Nothing here
/// recurses: the open containers are in `out`, and none opens deeper than `max_depth + 1`.
pub fn step(
    src: &str,
    i: usize,
    expect: Expect,
    max_depth: usize,
    out: &mut impl Sink,
) -> Result<Option<(usize, Expect)>, Fail> {
    let s = src.as_bytes();
    let i = ws_end(s, i);
    let peek = s.get(i).copied();
    match expect {
        Expect::FirstElement if peek == Some(b']') => {
            out.close();
            Ok(Some((i + 1, Expect::AfterValue)))
        }
        Expect::Value | Expect::FirstElement => {
            if out.depth() > max_depth {
                return fail("nesting too deep", i);
            }
            let lit: Option<(&[u8], Option<bool>)> = match peek {
                Some(b'n') => Some((b"null", None)),
                Some(b't') => Some((b"true", Some(true))),
                Some(b'f') => Some((b"false", Some(false))),
                _ => None,
            };
            if let Some((word, v)) = lit {
                if !s[i..].starts_with(word) {
                    return fail("unexpected token", i);
                }
                out.null_or_bool(v);
                return Ok(Some((i + word.len(), Expect::AfterValue)));
            }
            match peek {
                None => fail("unexpected end", i),
                Some(b'"') => {
                    let end = string_body(src, i + 1, out)?;
                    out.end_string(false);
                    Ok(Some((end, Expect::AfterValue)))
                }
                Some(b'[') => {
                    out.open(false);
                    Ok(Some((i + 1, Expect::FirstElement)))
                }
                Some(b'{') => {
                    out.open(true);
                    Ok(Some((i + 1, Expect::FirstKey)))
                }
                Some(c) if c == b'-' || c.is_ascii_digit() => {
                    let (end, float) = number_end(s, i)?;
                    utf8_fact(src, end);
                    out.number(&src[i..end], float)
                        .map_err(|what| Fail { what, at: end })?;
                    Ok(Some((end, Expect::AfterValue)))
                }
                Some(_) => fail("unexpected character", i),
            }
        }
        Expect::FirstKey if peek == Some(b'}') => {
            out.close();
            Ok(Some((i + 1, Expect::AfterValue)))
        }
        Expect::Key | Expect::FirstKey => {
            if peek != Some(b'"') {
                return fail("expected a string key", i);
            }
            let end = string_body(src, i + 1, out)?;
            out.end_string(true);
            Ok(Some((end, Expect::Colon)))
        }
        Expect::Colon => {
            if peek != Some(b':') {
                return fail("expected ':'", i);
            }
            Ok(Some((i + 1, Expect::Value)))
        }
        Expect::AfterValue => {
            if out.depth() == 0 {
                return match peek {
                    None => Ok(None),
                    Some(_) => fail("extra data", i),
                };
            }
            let object = out.in_object();
            match peek {
                Some(b',') => Ok(Some((
                    i + 1,
                    if object { Expect::Key } else { Expect::Value },
                ))),
                Some(c) if c == if object { b'}' } else { b']' } => {
                    out.close();
                    Ok(Some((i + 1, Expect::AfterValue)))
                }
                _ => fail(
                    if object {
                        "expected ',' or '}'"
                    } else {
                        "expected ',' or ']'"
                    },
                    i,
                ),
            }
        }
    }
}

/// What holds between two steps of the parser: the states inside a container have one open, of
/// their kind, and no more than `max_depth + 1` are open. The loop invariant of [`drive`], for
/// Kani only.
#[cfg(kani)]
pub fn state_ok(expect: Expect, out: &impl Sink, max_depth: usize) -> bool {
    let depth = out.depth();
    let inside = match expect {
        Expect::FirstElement => depth > 0 && !out.in_object(),
        Expect::FirstKey | Expect::Key | Expect::Colon => depth > 0 && out.in_object(),
        Expect::Value | Expect::AfterValue => true,
    };
    inside && depth <= max_depth.saturating_add(1)
}

/// The parser: [`step`] from the start of `src` until the text is complete or a step fails.
pub fn drive(src: &str, max_depth: usize, out: &mut impl Sink) -> Result<(), Fail> {
    let (mut i, mut expect) = (0, Expect::Value);
    #[cfg_attr(kani, kani::loop_invariant(
        // (Kani makes `expect` any byte before it assumes this: it must still be a variant.)
        i <= src.len()
            && (expect as u8) <= Expect::AfterValue as u8
            && state_ok(expect, out, max_depth)
    ))]
    while let Some(next) = step(src, i, expect, max_depth, out)? {
        // With the invariant `i <= src.len()`, this is why the loop ends (Kani checks it).
        debug_assert!(next.0 > i, "a step moves forward");
        (i, expect) = next;
    }
    Ok(())
}

/// An open container, with the members read so far.
enum Frame {
    Arr(Vec<Json>),
    /// The members, and the key whose value is being read.
    Obj(Vec<(String, Json)>, String),
}

/// The [`Sink`] that builds the [`Json`].
#[derive(Default)]
struct Tree {
    open: Vec<Frame>,
    /// The string being read.
    text: String,
    done: Json,
}

impl Tree {
    fn value(&mut self, v: Json) {
        match self.open.last_mut() {
            None => self.done = v,
            Some(Frame::Arr(a)) => a.push(v),
            // The last duplicate wins (Map::from_iter), as in Python.
            Some(Frame::Obj(m, k)) => m.push((std::mem::take(k), v)),
        }
    }
}

/// Any tree the parser's result can be read from, for the model of [`drive`]: `parse` reads
/// `done` alone after it.
#[cfg(kani)]
impl kani::Arbitrary for Tree {
    fn any() -> Tree {
        Tree {
            done: Json::Int(kani::any()),
            ..Tree::default()
        }
    }
}

impl Sink for Tree {
    fn depth(&self) -> usize {
        self.open.len()
    }
    fn in_object(&self) -> bool {
        matches!(self.open.last(), Some(Frame::Obj(..)))
    }
    fn open(&mut self, object: bool) {
        self.open.push(if object {
            Frame::Obj(Vec::new(), String::new())
        } else {
            Frame::Arr(Vec::new())
        });
    }
    fn close(&mut self) {
        match self.open.pop() {
            Some(Frame::Arr(a)) => self.value(Json::Arr(a)),
            Some(Frame::Obj(m, _)) => self.value(Json::Obj(m.into_iter().collect())),
            None => {}
        }
    }
    fn null_or_bool(&mut self, v: Option<bool>) {
        self.value(v.into());
    }
    fn number(&mut self, text: &str, float: bool) -> Result<(), &'static str> {
        if float {
            let f: f64 = text.parse().map_err(|_| "invalid float")?;
            if !f.is_finite() {
                return Err("float out of range");
            }
            self.value(Json::Float(f));
        } else {
            let n = text.parse::<i128>().map_err(|_| "integer out of range")?;
            self.value(Json::Int(n));
        }
        Ok(())
    }
    fn run(&mut self, run: &str) {
        self.text.push_str(run);
    }
    fn escaped(&mut self, c: char) {
        self.text.push(c);
    }
    fn end_string(&mut self, key: bool) {
        let s = std::mem::take(&mut self.text);
        match self.open.last_mut() {
            Some(Frame::Obj(_, k)) if key => *k = s,
            _ => self.value(Json::Str(s)),
        }
    }
}

/// For Kani only: the sink `parse` uses, with these containers open (innermost last; `true` for
/// an object), none with a member yet.
#[cfg(kani)]
pub fn kani_tree(objects: &[bool]) -> impl Sink {
    if objects.is_empty() {
        // As `parse` starts it. (CBMC does not get through the `collect` of nothing.)
        return Tree::default();
    }
    let open = objects
        .iter()
        .map(|&object| {
            if object {
                Frame::Obj(Vec::new(), String::new())
            } else {
                Frame::Arr(Vec::new())
            }
        })
        .collect();
    Tree {
        open,
        ..Tree::default()
    }
}

/// The most containers [`kani_deep_tree`] has open (with many more CBMC runs out of memory).
#[cfg(kani)]
pub const KANI_DEEPEST: usize = 16;

/// For Kani only: a [`Tree`] with any number of containers open up to [`KANI_DEEPEST`], of which only the innermost
/// are initialised, of the kinds in `top` (outermost first). The memory of the ones below them
/// holds anything, so a method that read or wrote one of them would be caught.
#[cfg(kani)]
pub fn kani_deep_tree(below: usize, top: &[bool]) -> impl Sink {
    let n = below + top.len();
    assert!(n <= KANI_DEEPEST);
    // Of one size, whatever `below` is: CBMC runs out of memory on a symbolic one.
    let mut open: Vec<Frame> = Vec::with_capacity(KANI_DEEPEST + 1);
    for (i, &object) in top.iter().enumerate() {
        // SAFETY: `below + i < n < capacity`.
        unsafe {
            open.as_mut_ptr().add(below + i).write(if object {
                Frame::Obj(Vec::new(), String::new())
            } else {
                Frame::Arr(Vec::new())
            })
        };
    }
    // SAFETY: for Kani; the first `below` are never to be read (that is what is checked) and
    // the tree is never dropped.
    unsafe { open.set_len(n) };
    Tree {
        open,
        ..Tree::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn canon(s: &str) -> String {
        parse_str(s).unwrap().canonical_string()
    }

    #[test]
    fn basics() {
        assert_eq!(
            canon(r#"{"b": [1, 2.5, null, true], "a": "x"}"#),
            r#"{"a":"x","b":[1,2.5,null,true]}"#
        );
        assert_eq!(
            canon(r#""é😀\u0001\u007f/""#),
            r#""\u00e9\ud83d\ude00\u0001\u007f/""#
        );
        assert_eq!(canon("-0"), "0");
        assert_eq!(canon("1E5"), "100000.0");
        assert_eq!(canon("1e16"), "1e+16");
        assert_eq!(canon("0.00001"), "1e-05");
        assert_eq!(canon("0.0001"), "0.0001");
        assert_eq!(canon(r#"{"a":1,"a":2}"#), r#"{"a":2}"#);
    }

    #[test]
    fn rejects() {
        for bad in [
            "NaN",
            "1e400",
            "\"\\ud800\"",
            "01",
            "1.",
            "[1,]",
            "{\"a\" 1}",
            "\"\u{1}\"",
        ] {
            assert!(parse_str(bad).is_err(), "{bad}");
        }
    }
}
