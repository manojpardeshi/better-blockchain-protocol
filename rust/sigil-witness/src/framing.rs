//! The request framing both witnesses accept (docs/WIRE.md "Request framing").
//!
//! hyper reads a request leniently, and differently from Python's `http.server`: it decodes chunked
//! bodies, takes bare line feeds, an empty line before the request, any method and a request without
//! `Host`, and serves pipelined requests. So the raw head is judged here first, and only a head that
//! passes is handed on. `sigil/httpframe.py` holds the same rules in the same order with the same
//! refusals; change both together (`tests/integration/test_wire_framing.py` compares them).
//!
//! One request is served per connection, so no two parties can disagree on where a second one starts.

use std::io;
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::Duration;

use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt, ReadBuf};

use crate::json::{obj, Json};

/// Request line, header lines and the closing empty line.
pub const MAX_HEAD: usize = 16 << 10;
/// Header lines.
pub const MAX_HEADERS: usize = 64;
/// Digits of a `Content-Length`: more than any limit, far less than a parser overflows at.
pub const MAX_LENGTH_DIGITS: usize = 10;
/// How long, after a reply, what the client still sends is read and dropped, and how much of it.
const LINGER: Duration = Duration::from_secs(1);
const LINGER_BYTES: usize = 4 << 20;
/// An authorised operator's large body (FREEZE, ADOPT, ...) may take longer than the idle timeout:
/// each read must still make progress within it, and the whole body must arrive within
/// [`large_body_deadline`]. 64 KiB/s (512 kbit/s) puts a full 256 MiB hand-over at 4126 s.
/// `sigil/httpframe.py` holds the same numbers.
pub const MIN_BODY_RATE: u64 = 64 << 10;

/// How long a large body of `length` declared bytes may take in all.
pub fn large_body_deadline(idle: Duration, length: usize) -> Duration {
    idle + Duration::from_secs_f64(length as f64 / MIN_BODY_RATE as f64)
}

/// A request head outside the rules.
#[derive(Debug, PartialEq, Eq)]
pub struct Refused {
    pub status: u16,
    pub message: String,
    /// The request was a `HEAD`: its reply has no body.
    pub head: bool,
}

fn refuse(status: u16, message: &str) -> Refused {
    Refused {
        status,
        message: message.to_string(),
        head: false,
    }
}

/// Scan `data` from `start` (the beginning of a line) for the empty line that ends a head: the
/// head's length, or where to resume. Refuses a line feed without a carriage return, an empty line
/// before the request line, and a head that is too long.
pub fn head_end(data: &[u8], mut start: usize) -> Result<Result<usize, usize>, Refused> {
    loop {
        let found = data[start..].iter().position(|&c| c == b'\n');
        let i = match found.map(|i| i + start) {
            Some(i) if i < MAX_HEAD => i,
            found => {
                if found.is_some() || data.len() >= MAX_HEAD {
                    return Err(refuse(431, "request head too large"));
                }
                return Ok(Err(start));
            }
        };
        if i == start || data[i - 1] != b'\r' {
            return Err(refuse(400, "bare line feed"));
        }
        if i == start + 1 {
            if start == 0 {
                return Err(refuse(400, "malformed request line"));
            }
            return Ok(Ok(i + 1));
        }
        start = i + 1;
    }
}

fn is_token(s: &[u8]) -> bool {
    !s.is_empty()
        && s.iter()
            .all(|c| c.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(c))
}

/// Judge a complete head (it ends with an empty line).
pub fn check_head(head: &[u8]) -> Result<(), Refused> {
    // The lines, without their CRLF and without the closing empty line.
    let mut lines = Vec::new();
    let mut rest = &head[..head.len().saturating_sub(2)];
    while let Some(i) = rest.windows(2).position(|w| w == b"\r\n") {
        lines.push(&rest[..i]);
        rest = &rest[i + 2..];
    }
    let request = lines.first().copied().unwrap_or(b"");
    let parts: Vec<&[u8]> = request.split(|&c| c == b' ').collect();
    let is_head = parts[0] == b"HEAD";
    let no = |status, message: &str| Refused {
        head: is_head,
        ..refuse(status, message)
    };
    if parts.len() != 3 || !is_token(parts[0]) {
        return Err(no(400, "malformed request line"));
    }
    let (method, target, version) = (parts[0], parts[1], parts[2]);
    if !(version.len() == 8
        && version.starts_with(b"HTTP/")
        && version[5].is_ascii_digit()
        && version[6] == b'.'
        && version[7].is_ascii_digit())
    {
        return Err(no(400, "malformed request line"));
    }
    if version != b"HTTP/1.0" && version != b"HTTP/1.1" {
        return Err(no(505, "HTTP version not supported"));
    }
    if method != b"GET" && method != b"POST" {
        return Err(no(405, "method not allowed"));
    }
    // RFC 3986 pchar, "/" and "?": no "#", space, control or non-ASCII byte, none of "<>\^`{|}
    if !target.starts_with(b"/")
        || !target
            .iter()
            .all(|c| c.is_ascii_alphanumeric() || b"-._~!$&'()*+,;=:@/?%".contains(c))
    {
        return Err(no(400, "malformed request target"));
    }
    let query_at = target.iter().position(|&c| c == b'?');
    let path = &target[..query_at.unwrap_or(target.len())];
    if path.contains(&b'%') || (method == b"POST" && query_at.is_some()) {
        return Err(no(404, "unknown path"));
    }
    if lines.len() - 1 > MAX_HEADERS {
        return Err(no(431, "too many header fields"));
    }
    let mut headers: Vec<(Vec<u8>, &[u8])> = Vec::with_capacity(lines.len());
    for line in &lines[1..] {
        let Some(colon) = line.iter().position(|&c| c == b':') else {
            return Err(no(400, "malformed header line"));
        };
        let (name, value) = (&line[..colon], &line[colon + 1..]);
        if !is_token(name) || value.iter().any(|&c| (c < 0x20 && c != b'\t') || c == 0x7f) {
            return Err(no(400, "malformed header line"));
        }
        let blank = |c: &u8| *c == b' ' || *c == b'\t';
        let from = value.iter().position(|c| !blank(c)).unwrap_or(value.len());
        let to = value
            .iter()
            .rposition(|c| !blank(c))
            .map_or(from, |i| i + 1);
        headers.push((name.to_ascii_lowercase(), &value[from..to]));
    }
    let count = |name: &str| {
        headers
            .iter()
            .filter(|(n, _)| n.as_slice() == name.as_bytes())
            .count()
    };
    let first = |name: &str| {
        headers
            .iter()
            .find(|(n, _)| n.as_slice() == name.as_bytes())
            .map(|(_, v)| *v)
    };
    if first("transfer-encoding").is_some() {
        return Err(no(400, "Transfer-Encoding is not supported"));
    }
    for name in ["content-length", "host", "authorization", "expect"] {
        if count(name) > 1 {
            return Err(no(400, &format!("repeated {name} header")));
        }
    }
    let modern = version == b"HTTP/1.1";
    if modern && first("host").is_none() {
        return Err(no(400, "missing host header"));
    }
    let length = first("content-length");
    if length.is_some_and(|v| {
        v.is_empty() || v.len() > MAX_LENGTH_DIGITS || !v.iter().all(u8::is_ascii_digit)
    }) {
        return Err(no(400, "bad Content-Length"));
    }
    if method == b"POST" && length.is_none() {
        return Err(no(411, "Content-Length required"));
    }
    if method == b"GET" && length.is_some_and(|v| v.iter().any(|&c| c != b'0')) {
        return Err(no(400, "GET takes no body"));
    }
    if modern && first("expect").is_some_and(|v| !v.eq_ignore_ascii_case(b"100-continue")) {
        return Err(no(417, "expectation not supported"));
    }
    Ok(())
}

/// The whole reply to a refused head, as `sigil.httpframe.StrictHandler._refuse` writes it.
pub fn refusal(e: &Refused) -> Vec<u8> {
    let body = obj([
        ("error", Json::str("bad_request")),
        ("message", Json::str(&e.message)),
        ("vote", Json::Null),
    ])
    .canonical();
    let reason = match e.status {
        404 => "Not Found",
        405 => "Method Not Allowed",
        411 => "Length Required",
        417 => "Expectation Failed",
        431 => "Request Header Fields Too Large",
        505 => "HTTP Version Not Supported",
        _ => "Bad Request",
    };
    let allow = if e.status == 405 {
        "Allow: GET, POST\r\n"
    } else {
        ""
    };
    let mut out = format!(
        "HTTP/1.1 {} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n{allow}\r\n",
        e.status,
        body.len()
    )
    .into_bytes();
    if !e.head {
        out.extend_from_slice(&body);
    }
    out
}

/// What [`read_head`] found.
pub enum Head {
    /// A head that passed, with whatever of the body came with it.
    Ok(Vec<u8>),
    Refused(Refused),
    /// The client closed (or the read failed) before a head was complete: nothing to answer.
    Gone,
}

/// Read and judge one request head. The caller bounds the time it may take.
pub async fn read_head<S: AsyncRead + Unpin>(io: &mut S) -> Head {
    let (mut data, mut start) = (Vec::new(), 0);
    let mut chunk = [0u8; 4096];
    loop {
        match io.read(&mut chunk).await {
            Ok(0) | Err(_) => return Head::Gone,
            Ok(n) => data.extend_from_slice(&chunk[..n]),
        }
        match head_end(&data, start) {
            Err(e) => return Head::Refused(e),
            Ok(Err(resume)) => start = resume,
            Ok(Ok(end)) => {
                return match check_head(&data[..end]) {
                    Ok(()) => Head::Ok(data),
                    Err(e) => Head::Refused(e),
                }
            }
        }
    }
}

/// Say we are done, then read and drop what the client still sends (bounded): closing on unread
/// bytes would reset the connection and could cost the client the reply.
pub async fn linger<S: AsyncRead + AsyncWrite + Unpin>(io: &mut S) {
    if io.shutdown().await.is_err() {
        return;
    }
    let _ = tokio::time::timeout(LINGER, async {
        let mut chunk = vec![0u8; 16 << 10];
        let mut seen = 0;
        while seen < LINGER_BYTES {
            match io.read(&mut chunk).await {
                Ok(0) | Err(_) => break,
                Ok(n) => seen += n,
            }
        }
    })
    .await;
}

/// A stream that first yields `prefix` (the bytes already read), then the stream itself.
pub struct Prefixed<S> {
    prefix: Vec<u8>,
    at: usize,
    io: S,
}

impl<S> Prefixed<S> {
    pub fn new(prefix: Vec<u8>, io: S) -> Prefixed<S> {
        Prefixed { prefix, at: 0, io }
    }

    pub fn into_inner(self) -> S {
        self.io
    }
}

impl<S: AsyncRead + Unpin> AsyncRead for Prefixed<S> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        if self.at < self.prefix.len() {
            let n = buf.remaining().min(self.prefix.len() - self.at);
            buf.put_slice(&self.prefix[self.at..self.at + n]);
            self.at += n;
            return Poll::Ready(Ok(()));
        }
        Pin::new(&mut self.io).poll_read(cx, buf)
    }
}

impl<S: AsyncWrite + Unpin> AsyncWrite for Prefixed<S> {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.io).poll_write(cx, buf)
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_flush(cx)
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_shutdown(cx)
    }
}
