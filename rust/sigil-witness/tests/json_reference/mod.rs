//! The reference for the differential tests of the JSON parser: the recursive parser that
//! `src/json.rs` had at commit 05e9c60, before it became a step machine. **Test-only**: it is
//! included by `tests/json_differential.rs` and by the `json_roundtrip` fuzz target, and is part
//! of no build of the witness.
//!
//! Everything below the `use` is copied from `rust/sigil-witness/src/json.rs` of that commit,
//! unchanged (`git show 05e9c60:rust/sigil-witness/src/json.rs`): `parse`, `parse_with_depth`,
//! the three pure string steps and the parser. The value types (`Json`, `Map`, `ParseError`,
//! `MAX_DEPTH`) are the shipped crate's, so the two results compare directly. Do not edit it to
//! follow the shipped parser: change it only when the accepted language or a message is meant to
//! change, and say so here.

use sigil_witness::json::{Json, Map, ParseError, MAX_DEPTH};

pub fn parse(input: &[u8]) -> Result<Json, ParseError> {
    parse_with_depth(input, MAX_DEPTH)
}

/// [`parse`] with a different nesting limit. The store uses a larger one: a record nests what
/// a request carried a few levels deeper, and must always load again after a restart.
pub fn parse_with_depth(input: &[u8], max_depth: usize) -> Result<Json, ParseError> {
    let text = std::str::from_utf8(input).map_err(|_| ParseError("not UTF-8".into()))?;
    let mut p = Parser {
        s: text.as_bytes(),
        src: text,
        i: 0,
        max_depth,
    };
    p.ws();
    let v = p.value(0)?;
    p.ws();
    if p.i != p.s.len() {
        return Err(p.err("extra data"));
    }
    Ok(v)
}

// The three pure steps of the string scanner, apart so that Kani can check them (the parser as
// a whole is out of its reach).

/// Where the run of characters a string holds as written ends: the first `"`, `\` or control
/// byte at or after `i`, else the end of `s`. Those bytes are ASCII, so in UTF-8 the result is a
/// character boundary whenever `i` is one.
pub fn plain_run_end(s: &[u8], mut i: usize) -> usize {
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

struct Parser<'a> {
    s: &'a [u8],
    src: &'a str,
    i: usize,
    max_depth: usize,
}

impl<'a> Parser<'a> {
    fn err(&self, what: &str) -> ParseError {
        // Under Kani the position is left out of the message: `format!` pulls the whole
        // formatting machinery into the model, which CBMC cannot finish the parser proofs with
        // (proofs/src/kani_proofs.rs). No control flow depends on the message.
        #[cfg(kani)]
        return ParseError(what.to_string());
        #[cfg(not(kani))]
        ParseError(format!("{what} at byte {}", self.i))
    }

    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.s.get(self.i).copied()
    }

    fn lit(&mut self, word: &str, v: Json) -> Result<Json, ParseError> {
        if self.s[self.i..].starts_with(word.as_bytes()) {
            self.i += word.len();
            Ok(v)
        } else {
            Err(self.err("unexpected token"))
        }
    }

    fn value(&mut self, depth: usize) -> Result<Json, ParseError> {
        if depth > self.max_depth {
            return Err(self.err("nesting too deep"));
        }
        match self.peek() {
            None => Err(self.err("unexpected end")),
            Some(b'n') => self.lit("null", Json::Null),
            Some(b't') => self.lit("true", Json::Bool(true)),
            Some(b'f') => self.lit("false", Json::Bool(false)),
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b'[') => {
                self.i += 1;
                let mut out = Vec::new();
                self.ws();
                if self.peek() == Some(b']') {
                    self.i += 1;
                    return Ok(Json::Arr(out));
                }
                loop {
                    self.ws();
                    out.push(self.value(depth + 1)?);
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(Json::Arr(out));
                        }
                        _ => return Err(self.err("expected ',' or ']'")),
                    }
                }
            }
            Some(b'{') => {
                self.i += 1;
                let mut out: Vec<(String, Json)> = Vec::new();
                self.ws();
                if self.peek() == Some(b'}') {
                    self.i += 1;
                    return Ok(Json::Obj(Map::new()));
                }
                loop {
                    self.ws();
                    if self.peek() != Some(b'"') {
                        return Err(self.err("expected a string key"));
                    }
                    let k = self.string()?;
                    self.ws();
                    if self.peek() != Some(b':') {
                        return Err(self.err("expected ':'"));
                    }
                    self.i += 1;
                    self.ws();
                    let v = self.value(depth + 1)?;
                    out.push((k, v)); // the last duplicate wins (Map::from_iter), as in Python
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            return Ok(Json::Obj(out.into_iter().collect()));
                        }
                        _ => return Err(self.err("expected ',' or '}'")),
                    }
                }
            }
            Some(c) if c == b'-' || c.is_ascii_digit() => self.number(),
            Some(_) => Err(self.err("unexpected character")),
        }
    }

    fn digits(&mut self) -> usize {
        let start = self.i;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.i += 1;
        }
        self.i - start
    }

    fn number(&mut self) -> Result<Json, ParseError> {
        let start = self.i;
        if self.peek() == Some(b'-') {
            self.i += 1;
        }
        match self.peek() {
            Some(b'0') => self.i += 1,
            Some(c) if c.is_ascii_digit() => {
                self.digits();
            }
            _ => return Err(self.err("invalid number")),
        }
        let mut float = false;
        if self.peek() == Some(b'.') {
            let save = self.i;
            self.i += 1;
            if self.digits() == 0 {
                // Python's scanner stops before a bare '.', which then fails as extra data.
                self.i = save;
                return Err(self.err("invalid number"));
            }
            float = true;
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            let save = self.i;
            self.i += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.i += 1;
            }
            if self.digits() == 0 {
                self.i = save;
                return Err(self.err("invalid number"));
            }
            float = true;
        }
        let text = &self.src[start..self.i];
        if float {
            let f: f64 = text.parse().map_err(|_| self.err("invalid float"))?;
            if !f.is_finite() {
                return Err(self.err("float out of range"));
            }
            Ok(Json::Float(f))
        } else {
            text.parse::<i128>()
                .map(Json::Int)
                .map_err(|_| self.err("integer out of range"))
        }
    }

    fn hex4(&mut self) -> Result<u32, ParseError> {
        if self.i + 4 > self.s.len() {
            return Err(self.err("truncated \\u escape"));
        }
        // Bytes, not `str`: a multi-byte character here must be an error, not a slice panic.
        let Some(n) = hex_quad(&self.s[self.i..self.i + 4]) else {
            return Err(self.err("invalid \\u escape"));
        };
        self.i += 4;
        Ok(n)
    }

    fn string(&mut self) -> Result<String, ParseError> {
        self.i += 1; // opening quote
        let mut out = String::new();
        loop {
            let start = self.i;
            self.i = plain_run_end(self.s, self.i);
            out.push_str(&self.src[start..self.i]);
            match self.peek() {
                None => return Err(self.err("unterminated string")),
                Some(b'"') => {
                    self.i += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.i += 1;
                    let c = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    self.i += 1;
                    match c {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let u = self.hex4()?;
                            let cp = if (0xd800..0xdc00).contains(&u) {
                                // A high surrogate must be followed by an escaped low surrogate;
                                // Python would keep a lone surrogate, which no Rust string can hold.
                                if !self.s[self.i..].starts_with(b"\\u") {
                                    return Err(self.err("lone surrogate"));
                                }
                                self.i += 2;
                                let lo = self.hex4()?;
                                surrogate_pair(u, lo).ok_or_else(|| self.err("lone surrogate"))?
                            } else if (0xdc00..0xe000).contains(&u) {
                                return Err(self.err("lone surrogate"));
                            } else {
                                u
                            };
                            out.push(
                                char::from_u32(cp).ok_or_else(|| self.err("invalid code point"))?,
                            );
                        }
                        _ => return Err(self.err("invalid escape")),
                    }
                }
                Some(_) => return Err(self.err("control character in string")),
            }
        }
    }
}
