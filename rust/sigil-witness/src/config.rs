//! The operator files both witness daemons read, in the one form each may take (docs/WIRE.md
//! "Files"). `sigil/configfiles.py` accepts exactly the same forms, and
//! `tests/config_file_cases.json` holds the cases both are tested with. No message quotes a file's
//! content: most of these are secrets.

use std::collections::HashSet;
use std::io::Read;

use crate::json::{parse, Json};

/// A key, stamp key, token, public key or desk config.
pub const MAX_SECRET_FILE: usize = 64 << 10;
pub const MAX_TOKEN: usize = 4096;
pub const MAX_STAMP_BITS: usize = 8192;

const TOKEN_FORM: &str =
    "a token file is one line of 1 to 4096 visible ASCII characters (no blanks), then at most one newline";
const KEY_FORM: &str = "a key file is {\"seed\": 64 lowercase hex digits, \"pk\": 64 lowercase hex digits}, \"pk\" optional, nothing else";
const PUB_FORM: &str =
    "a public key file is 64 lowercase hex digits and at most one newline, or a key file";
const DESK_FORM: &str = "a desk config is {url, pk, asset, amount, max_batch}: an http(s) url without a trailing slash, \
     a 64-hex-digit pk, a string asset, positive integer amount, max_batch in 1..1024";

/// The file's bytes, refused when longer than `cap`.
pub fn read_file(path: &str, cap: Option<usize>) -> Result<Vec<u8>, String> {
    let mut data = Vec::new();
    let read = std::fs::File::open(path).and_then(|f| match cap {
        Some(cap) => f.take(cap as u64 + 1).read_to_end(&mut data),
        None => { f }.read_to_end(&mut data),
    });
    read.map_err(|e| format!("{path}: {e}"))?;
    if cap.is_some_and(|cap| data.len() > cap) {
        return Err(format!("{path}: file too large"));
    }
    Ok(data)
}

/// Whether an object of the (already parsed, so well formed) document repeats a key.
fn repeats_a_key(data: &[u8]) -> bool {
    let mut open: Vec<HashSet<String>> = Vec::new();
    let mut i = 0;
    while i < data.len() {
        match data[i] {
            b'{' | b'[' => open.push(HashSet::new()),
            b'}' | b']' => {
                open.pop();
            }
            b'"' => {
                let from = i;
                i += 1;
                while i < data.len() && data[i] != b'"' {
                    i += if data[i] == b'\\' { 2 } else { 1 };
                }
                let after = data[(i + 1).min(data.len())..]
                    .iter()
                    .find(|c| !matches!(c, b' ' | b'\t' | b'\n' | b'\r'));
                if after == Some(&b':') {
                    // A string followed by a colon is a key of the innermost object.
                    let Ok(Json::Str(key)) = parse(&data[from..=i]) else {
                        return true;
                    };
                    if open.last_mut().is_some_and(|keys| !keys.insert(key)) {
                        return true;
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// One JSON document as [`parse`] takes it (UTF-8, no byte order mark), with no key twice in an
/// object.
pub fn strict_json(data: &[u8]) -> Result<Json, String> {
    let v = parse(data).map_err(|e| e.to_string())?;
    if repeats_a_key(data) {
        return Err("a key is repeated".into());
    }
    Ok(v)
}

/// `data` without its one final newline (LF or CRLF), if it has one.
fn one_line(data: &[u8]) -> &[u8] {
    match data.strip_suffix(b"\n") {
        Some(line) => line.strip_suffix(b"\r").unwrap_or(line),
        None => data,
    }
}

pub fn parse_token(data: &[u8]) -> Result<String, String> {
    let line = one_line(data);
    if line.is_empty() {
        return Err(format!("empty admin token ({TOKEN_FORM})"));
    }
    if line.len() > MAX_TOKEN || !line.iter().all(u8::is_ascii_graphic) {
        return Err(TOKEN_FORM.into());
    }
    Ok(String::from_utf8_lossy(line).into_owned())
}

/// 32 bytes as 64 lowercase hex digits.
fn is_hash(s: &str) -> bool {
    crate::charter::is_hash_str(s)
}

/// `(seed, pk)` of a key file; whether they belong together is the caller's check.
pub fn parse_key(data: &[u8]) -> Result<([u8; 32], Option<String>), String> {
    let v = strict_json(data).map_err(|e| format!("{e} ({KEY_FORM})"))?;
    let bad = || KEY_FORM.to_string();
    let m = v.as_obj().ok_or_else(bad)?;
    let text = |k: &str| m.get(k).and_then(Json::as_str).filter(|s| is_hash(s));
    let seed = text("seed").ok_or_else(bad)?;
    let pk = match m.get("pk") {
        None => None,
        Some(_) => Some(text("pk").ok_or_else(bad)?.to_string()),
    };
    if m.len() != 1 + usize::from(pk.is_some()) {
        return Err(bad());
    }
    let seed = hex::decode(seed)
        .ok()
        .and_then(|b| b.try_into().ok())
        .ok_or_else(bad)?;
    Ok((seed, pk))
}

pub fn parse_public_key(data: &[u8]) -> Result<String, String> {
    if data.starts_with(b"{") {
        return parse_key(data)?.1.ok_or_else(|| PUB_FORM.into());
    }
    std::str::from_utf8(one_line(data))
        .ok()
        .filter(|s| is_hash(s))
        .map(str::to_string)
        .ok_or_else(|| PUB_FORM.into())
}

/// `{cid: [charter, …]}`; the chains themselves are verified by the registry.
pub fn parse_registry(data: &[u8]) -> Result<Json, String> {
    let v = strict_json(data)?;
    if !v
        .as_obj()
        .is_some_and(|m| m.iter().all(|(_, chain)| chain.as_arr().is_some()))
    {
        return Err("a registry is an object of charter lists".into());
    }
    Ok(v)
}

/// The stamp-desk advertisement of `--desk-config`: exactly `{url, pk, asset, amount, max_batch}`
/// in the shape clients accept (`sigil.server._desk_advert`); anything else would be ignored by
/// every client, so it is refused here.
pub fn parse_desk_config(data: &[u8]) -> Result<Json, String> {
    let bad = || DESK_FORM.to_string();
    let v = strict_json(data).map_err(|e| format!("{e} ({DESK_FORM})"))?;
    let m = v.as_obj().ok_or_else(bad)?;
    let text_of = |k: &str| m.get(k).and_then(Json::as_str).filter(|s| !s.is_empty());
    let int_of = |k: &str| match m.get(k) {
        Some(Json::Int(i)) => Some(*i),
        _ => None,
    };
    let ok = m.len() == 5
        && text_of("url").is_some_and(|u| {
            (u.starts_with("http://") || u.starts_with("https://")) && !u.ends_with('/')
        })
        && text_of("pk").is_some_and(is_hash)
        && text_of("asset").is_some()
        && int_of("amount").is_some_and(|a| a > 0)
        && int_of("max_batch").is_some_and(|b| (1..=1024).contains(&b));
    if ok {
        Ok(v)
    } else {
        Err(bad())
    }
}

/// `parse` of the file at `path`; a refusal names the file.
pub fn load<T>(
    path: &str,
    cap: Option<usize>,
    parse: impl FnOnce(&[u8]) -> Result<T, String>,
) -> Result<T, String> {
    parse(&read_file(path, cap)?).map_err(|e| format!("{path}: {e}"))
}
