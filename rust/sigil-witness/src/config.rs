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

// ------------------------------------------------------------------- TLS files

/// A certificate, key or CA file (a system CA bundle is about 200 KiB).
pub const MAX_TLS_FILE: usize = 4 << 20;
const TLS_KEY_LABELS: [&str; 3] = ["PRIVATE KEY", "RSA PRIVATE KEY", "EC PRIVATE KEY"];
/// OpenSSL takes these labels, rustls does not.
const OTHER_CERT_LABELS: [&str; 2] = ["TRUSTED CERTIFICATE", "X509 CERTIFICATE"];
pub const TLS_KEY_TYPES: &str = "RSA of 2048, 3072 or 4096 bits, ECDSA P-256 or P-384, or Ed25519";

fn contains(line: &[u8], what: &[u8]) -> bool {
    line.windows(what.len()).any(|w| w == what)
}

/// The label of a well-formed `-----BEGIN <label>-----` line.
fn pem_begin(line: &[u8]) -> Option<&str> {
    let label = line.strip_prefix(b"-----BEGIN ")?.strip_suffix(b"-----")?;
    let ok = !label.is_empty()
        && label
            .iter()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == b' ');
    std::str::from_utf8(label).ok().filter(|_| ok)
}

/// Standard base64 with its padding, and nothing else.
fn base64(text: &[u8]) -> Option<Vec<u8>> {
    let pad = text.iter().rev().take_while(|&&c| c == b'=').count();
    if text.is_empty() || text.len() % 4 != 0 || pad > 2 {
        return None;
    }
    let (mut out, mut bits, mut n) = (Vec::with_capacity(text.len() / 4 * 3), 0u32, 0);
    for &c in &text[..text.len() - pad] {
        let v = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return None,
        };
        bits = bits << 6 | u32::from(v);
        n += 6;
        if n >= 8 {
            n -= 8;
            out.push((bits >> n) as u8);
        }
    }
    Some(out)
}

/// `(label, DER)` of the PEM blocks in `data`; text around them is ignored. As the reference's
/// `configfiles.pem_blocks`, strict where OpenSSL and rustls differ (docs/WIRE.md "Files"): a
/// boundary starts its line and is complete, every block is closed, and inside one there are only
/// lines of base64.
pub fn pem_blocks(data: &[u8]) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut out = vec![];
    let mut open: Option<(&str, Vec<u8>)> = None;
    for mut line in data.split(|&c| c == b'\n') {
        while let [rest @ .., b' ' | b'\t' | b'\r'] = line {
            line = rest;
        }
        let Some((label, body)) = &mut open else {
            if contains(line, b"-----BEGIN") || line.starts_with(b"-----END") {
                let label = pem_begin(line).ok_or(
                    "malformed PEM boundary (a byte order mark, indentation or CR line endings?)",
                )?;
                open = Some((label, vec![]));
            }
            continue;
        };
        if line == format!("-----END {label}-----").as_bytes() {
            let der = base64(body).ok_or_else(|| format!("a {label} block is not base64"))?;
            out.push((label.to_string(), der));
            open = None;
        } else if line.contains(&b':') {
            // the headers of a legacy encrypted key
            return Err(if contains(line, b"ENCRYPTED") {
                "an encrypted private key is not supported".into()
            } else {
                "PEM headers are not supported".into()
            });
        } else if line.is_empty()
            || line.starts_with(b"-----")
            || line.iter().any(|c| matches!(c, b' ' | b'\t' | b'\r'))
        {
            return Err(format!("a {label} block is cut off or is not base64"));
        } else {
            body.extend_from_slice(line);
        }
    }
    match open {
        Some((label, _)) => Err(format!("a {label} block is cut off")),
        None => Ok(out),
    }
}

/// The DER of every `CERTIFICATE` block of a certificate file or CA bundle, at least one.
pub fn pem_certificates(data: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let (mut out, mut other) = (vec![], None);
    for (label, der) in pem_blocks(data)? {
        if OTHER_CERT_LABELS.contains(&label.as_str()) {
            other = Some(format!(
                "a {label} block is not supported: give CERTIFICATE blocks"
            ));
        }
        if label == "CERTIFICATE" {
            out.push(der);
        }
    }
    match other {
        Some(e) if out.is_empty() => Err(format!("no PEM certificate found: {e}")),
        Some(e) => Err(e),
        None if out.is_empty() => Err("no PEM certificate found".into()),
        None => Ok(out),
    }
}

/// The one private key of a `--tls-key` file: its label and DER.
pub fn pem_private_key(data: &[u8]) -> Result<(String, Vec<u8>), String> {
    let mut keys: Vec<_> = pem_blocks(data)?
        .into_iter()
        .filter(|(label, _)| label.ends_with("PRIVATE KEY"))
        .collect();
    if keys.iter().any(|(l, _)| l == "ENCRYPTED PRIVATE KEY") {
        return Err("an encrypted private key is not supported".into());
    }
    if keys.len() > 1 {
        return Err("more than one private key".into());
    }
    let key = keys.pop().ok_or("no PEM private key found")?;
    if !TLS_KEY_LABELS.contains(&key.0.as_str()) {
        return Err(format!("unsupported private key (give {TLS_KEY_TYPES})"));
    }
    Ok(key)
}

/// One DER value: its tag, its contents and what follows it.
fn der(data: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, rest) = data.split_first()?;
    let (&first, mut rest) = rest.split_first()?;
    let mut len = usize::from(first);
    if first >= 0x80 {
        let n = usize::from(first & 0x7f);
        if n == 0 || n > 4 || n > rest.len() {
            return None;
        }
        len = rest[..n].iter().fold(0, |a, &b| a << 8 | usize::from(b));
        rest = &rest[n..];
    }
    (len <= rest.len()).then(|| (tag, &rest[..len], &rest[len..]))
}

/// A `UTCTime` (0x17) or `GeneralizedTime` (0x18) ending in `Z`, in Unix seconds.
fn der_time(tag: u8, text: &[u8]) -> Option<i64> {
    let digits = text.strip_suffix(b"Z")?;
    let years = match tag {
        0x17 => 2,
        0x18 => 4,
        _ => return None,
    };
    if digits.len() != years + 10 || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let num = |d: &[u8]| d.iter().fold(0i64, |a, &c| a * 10 + i64::from(c - b'0'));
    let mut year = num(&digits[..years]);
    if years == 2 {
        year += if year < 50 { 2000 } else { 1900 }; // RFC 5280 4.1.2.5.1
    }
    let part = |i: usize| num(&digits[years + 2 * i..years + 2 * i + 2]);
    let (month, day) = (part(0), part(1));
    // Days since 1970-01-01 in the proleptic Gregorian calendar, years counted from March.
    let y = if month <= 2 { year - 1 } else { year };
    let yoe = y.rem_euclid(400);
    let doy = (153 * ((month + 9) % 12) + 2) / 5 + day - 1;
    let days = y.div_euclid(400) * 146_097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719_468;
    Some(days * 86_400 + part(2) * 3600 + part(3) * 60 + part(4))
}

/// `(notBefore, notAfter)` of a DER certificate, in Unix seconds.
pub fn certificate_validity(cert: &[u8]) -> Option<(i64, i64)> {
    let (_, cert, _) = der(cert)?;
    let (_, mut tbs, _) = der(cert)?;
    if tbs.first() == Some(&0xa0) {
        tbs = der(tbs)?.2; // version
    }
    for _ in 0..3 {
        tbs = der(tbs)?.2; // serial number, signature algorithm, issuer
    }
    let (_, validity, _) = der(tbs)?;
    let (tag, before, rest) = der(validity)?;
    let (tag2, after, _) = der(rest)?;
    Some((der_time(tag, before)?, der_time(tag2, after)?))
}
