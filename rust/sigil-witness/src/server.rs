//! Wire protocol v0 (docs/WIRE.md): JSON over HTTP/1.1, the same calls as `sigil/server.py`.
//!
//! | Method | Path            | Body                | `ok` result            |
//! |--------|-----------------|---------------------|------------------------|
//! | GET    | `/v0/info`      | —                   | `{pk, constellation, version, frozen, stamps: {n, e} \| null, features, desk}` |
//! | GET    | `/v0/charters`  | —                   | `{cid: [charter, …]}`  |
//! | GET    | `/v0/charters/<cid>` | —              | `[charter, …]`, `[]` if unknown |
//! | POST   | `/v0/spend`     | `{request}`         | vote                   |
//! | POST   | `/v0/release`   | `{sigil, proof}`    | new generation         |
//! | POST   | `/v0/status`    | `{sigil, gen?}`    | `{gen, tid, votes, auths?}` |
//! | POST   | `/v0/sell_stamp`| `{blinded: hex}` (admin or stamp token) | blind signature (hex)  |
//! | GET    | `/v0/proofs`    | —                   | `{proofs, forks}`      |
//! | GET    | `/v0/bonds`     | —                   | the signed bonds document, or `null` (docs/design/BONDS.md) |
//! | POST   | `/v0/gossip`    | `{charters?, proofs?, forks?}` | `{charters, proofs, forks}` (counts accepted) |
//! | POST   | `/v0/freeze`    | `{charter}` (admin) | `{sig, snapshot}`      |
//! | POST   | `/v0/adopt`     | `{constellation, version, snapshots}` (admin) | `{constellation, version}` |
//! | POST   | `/v0/heartbeat` | `{challenge}`       | signed heartbeat (SPEC §5.5) |
//!
//! A standby member (SPEC §5.5, [`standby_router`]) serves `/v0/info`, `/v0/charters`,
//! `/v0/proofs`, `/v0/gossip`, `/v0/mirror` (`{request}` → mirror ack), `/v0/note_release`
//! (`{sigil, entry}` → whether it was new) and the operator calls `/v0/standby`
//! (`{constellation, version, snapshots}`), `/v0/succeed` (`{charter, sigs?}` → `{sig, snapshot}`)
//! and `/v0/probe` (`{urls?}` → `{answered}`).
//!
//! Replies are `{"ok": result}` or `{"error": kind, "message": str, "vote": vote|null}` with
//! HTTP 409 (`conflict`), 403 (`rejected`), 400 (`bad_request`) or 500 (`internal`). Unlike
//! the reference, calls are served concurrently; the persist-before-answer rule is kept by
//! waiting for the store's group commit before any reply leaves. Everything that verifies
//! signatures (SPEND, RELEASE, gossip, FREEZE, ADOPT) runs on the blocking pool, never on the
//! async workers.
//!
//! The operator calls (`freeze`, `adopt`, `settled`, `sell_stamp`) need `Authorization: Bearer
//! <admin token>`; without a configured token they are refused. `sell_stamp`, the stamp desk's
//! call, is also authorised by the scoped stamp token, which opens nothing else. Their bodies
//! may be up to [`MAX_ADMIN_BODY`] (`sell_stamp`: [`MAX_BODY`]), read only after the token was
//! checked.
//!
//! Transport security (docs/WIRE.md "Transport security"): [`load_tls`] reads a PEM certificate
//! chain and key into a rustls acceptor (TLS 1.2 minimum) that [`serve_tls`] handshakes every
//! connection with, under the idle timeout and the connection caps; [`require_secure_exposure`]
//! refuses plain HTTP on a non-loopback address; [`gate_operator_calls`] splits the operator
//! calls onto a second, admin listener.
//!
//! Admission control (docs/WIRE.md, [`crate::ratelimit`]): [`router_with_limits`] answers a
//! client over its token bucket with HTTP 429 `rejected` before the call runs, and [`serve`]
//! caps open connections and closes those that wait on their client too long.

// A handler's error is the HTTP response it answers with, so the large `Err` is by design.
#![allow(clippy::result_large_err)]

use std::future::Future;
use std::io;
use std::net::SocketAddr;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

use axum::body::{to_bytes, Body, HttpBody};
use axum::extract::{ConnectInfo, Path, RawQuery, Request, State};
use axum::http::{header, HeaderMap, HeaderValue, StatusCode};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::Extension;
use axum::Router;
use tokio::io::{AsyncRead, AsyncWrite, AsyncWriteExt, ReadBuf};
pub use tokio_rustls::TlsAcceptor;

use crate::charter::{charter_hash, is_hash};
use crate::config;
use crate::framing;
use crate::json::{obj, parse, parse_with_depth, Json, MAX_DEPTH};
use crate::paging::{self, Source, Staging};
use crate::ratelimit::{
    client_key, ConnectionGuard, ConnectionLimiter, RateLimiter, TrustedProxies, IDLE_TIMEOUT,
    MAX_CONNECTIONS, STAMPLESS_CLIENT_BURST, STAMPLESS_CLIENT_RATE,
};
use crate::succession::Standby;
use crate::witness::{Error, Outcome, Witness};

pub const MAX_BODY: usize = 1 << 20;
/// ADOPT carries every predecessor's evidence.
pub const MAX_ADMIN_BODY: usize = 256 << 20;
pub const ADMIN_METHODS: [&str; 9] = [
    "freeze",
    "adopt",
    "settled",
    "handover_size",
    "sell_stamp",
    "handover_begin",
    "handover_page",
    "handover_commit",
    "snapshot_page",
];
/// The operator calls the scoped stamp token authorises.
pub const SCOPED_METHODS: [&str; 1] = ["sell_stamp"];
/// A standby member's operator calls (SPEC §5.5).
pub const STANDBY_ADMIN_METHODS: [&str; 9] = [
    "standby",
    "succeed",
    "probe",
    "settled",
    "handover_size",
    "handover_begin",
    "handover_page",
    "handover_commit",
    "snapshot_page",
];

pub fn reply(code: StatusCode, v: &Json) -> Response {
    (
        code,
        [(header::CONTENT_TYPE, "application/json")],
        v.canonical(),
    )
        .into_response()
}

fn error(code: StatusCode, kind: &str, message: &str, vote: Option<Json>) -> Response {
    reply(
        code,
        &obj([
            ("error", Json::str(kind)),
            ("message", Json::str(message)),
            ("vote", vote.unwrap_or(Json::Null)),
        ]),
    )
}

fn bad_request(message: &str) -> Response {
    error(StatusCode::BAD_REQUEST, "bad_request", message, None)
}

/// A `POST` to a path that answers `GET` only.
async fn get_only() -> Response {
    let mut r = error(
        StatusCode::METHOD_NOT_ALLOWED,
        "bad_request",
        "method not allowed",
        None,
    );
    r.headers_mut()
        .insert(header::ALLOW, HeaderValue::from_static("GET"));
    r
}

fn internal() -> Response {
    error(
        StatusCode::INTERNAL_SERVER_ERROR,
        "internal",
        "internal error",
        None,
    )
}

fn result_response(r: Result<Json, Error>) -> Response {
    match r {
        Ok(v) => reply(StatusCode::OK, &obj([("ok", v)])),
        Err(Error::Conflict(vote)) => error(
            StatusCode::CONFLICT,
            "conflict",
            "sigil bound to a different transition",
            vote,
        ),
        Err(Error::Rejected(m)) => error(StatusCode::FORBIDDEN, "rejected", &m, None),
        Err(Error::BadRequest(m)) => bad_request(&m),
    }
}

#[derive(Clone)]
struct App {
    w: Arc<Witness>,
    /// The hand-over in pages being received (docs/WIRE.md).
    staging: Arc<Mutex<Staging>>,
    admin_token: Option<Arc<str>>,
    stamp_token: Option<Arc<str>>,
    /// The signed bonds document served at `GET /v0/bonds`, re-read on every request.
    bonds: Option<Arc<str>>,
    /// Each client's budget for unstamped seal requests at a stamped witness (SPEC §5.1 step 4b);
    /// present exactly when there is a rate limit.
    stampless: Option<Arc<RateLimiter>>,
}

/// The client a request was counted against by [`admit`].
#[derive(Clone)]
struct ClientKey(String);

/// The largest bonds document served (docs/design/BONDS.md 3.2).
pub const MAX_BONDS_FILE: usize = 4 << 20;

/// The body of `GET /v0/bonds`: `{"ok":` + the file's bytes (surrounding whitespace trimmed) + `}`
/// if it is a JSON object within [`MAX_BONDS_FILE`], else `{"ok":null}`. The witness neither
/// interprets nor trusts the document: whoever reads it verifies it. The Python daemon
/// returns the same bytes for the same file.
pub fn bonds_body(path: Option<&str>) -> Vec<u8> {
    use std::io::Read;
    const NONE: &[u8] = b"{\"ok\":null}";
    let Some(path) = path else {
        return NONE.to_vec();
    };
    let mut raw = Vec::new();
    let read = std::fs::File::open(path)
        .and_then(|f| f.take(MAX_BONDS_FILE as u64 + 1).read_to_end(&mut raw));
    if read.is_err() {
        return NONE.to_vec();
    }
    // The Python daemon strips the same five bytes.
    let ws = |c: &u8| matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0c);
    let start = raw.iter().position(|c| !ws(c)).unwrap_or(raw.len());
    let end = raw.iter().rposition(|c| !ws(c)).map_or(start, |i| i + 1);
    let doc = &raw[start..end];
    if doc.len() > MAX_BONDS_FILE || !matches!(parse_with_depth(doc, 64), Ok(Json::Obj(_))) {
        return NONE.to_vec();
    }
    let mut out = b"{\"ok\":".to_vec();
    out.extend_from_slice(doc);
    out.push(b'}');
    out
}

/// The router without rotation calls (no admin token).
pub fn router(w: Arc<Witness>) -> Router {
    router_with_admin(w, None)
}

/// The router; `admin_token` enables `/v0/freeze` and `/v0/adopt` for requests carrying it.
pub fn router_with_admin(w: Arc<Witness>, admin_token: Option<String>) -> Router {
    router_with_limits(w, admin_token, None)
}

/// [`router_with_admin`], with every call but the rotation calls charged to its client's token
/// bucket in `limiter` (the client is the peer address [`serve`] records; without one, all
/// requests share one bucket).
pub fn router_with_limits(
    w: Arc<Witness>,
    admin_token: Option<String>,
    limiter: Option<Arc<RateLimiter>>,
) -> Router {
    router_with_bonds(w, admin_token, None, limiter, None)
}

/// [`router_with_limits`], with a scoped `stamp_token` that authorises `/v0/sell_stamp` alone.
pub fn router_with_tokens(
    w: Arc<Witness>,
    admin_token: Option<String>,
    stamp_token: Option<String>,
    limiter: Option<Arc<RateLimiter>>,
) -> Router {
    router_with_bonds(w, admin_token, stamp_token, limiter, None)
}

/// [`router_with_tokens`], serving the signed bonds document in `bonds` (a file) at `GET /v0/bonds`.
pub fn router_with_bonds(
    w: Arc<Witness>,
    admin_token: Option<String>,
    stamp_token: Option<String>,
    limiter: Option<Arc<RateLimiter>>,
    bonds: Option<String>,
) -> Router {
    let r = Router::new()
        .route("/v0/info", get(info).post(get_only))
        .route("/v0/charters", get(charters).post(get_only))
        .route("/v0/charters/:cid", get(charter_chain).post(get_only))
        .route("/v0/proofs", get(proofs).post(get_only))
        .route("/v0/bonds", get(bonds_doc).post(get_only))
        .route(
            "/v0/:method",
            post(call).fallback(|| async {
                error(StatusCode::NOT_FOUND, "bad_request", "unknown path", None)
            }),
        )
        .fallback(|| async { error(StatusCode::NOT_FOUND, "bad_request", "unknown path", None) })
        .with_state(App {
            w,
            staging: Default::default(),
            admin_token: admin_token.map(Arc::from),
            stamp_token: stamp_token.map(Arc::from),
            bonds: bonds.map(Arc::from),
            stampless: limiter.as_ref().map(|_| {
                Arc::new(
                    RateLimiter::new(STAMPLESS_CLIENT_RATE, STAMPLESS_CLIENT_BURST)
                        .expect("valid limit"),
                )
            }),
        });
    limited(r, limiter, &ADMIN_METHODS)
}

/// Which listener a router serves, when the operator calls have a listener of their own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Listener {
    /// The main listener: the operator calls are refused (`403 rejected`), token or not.
    Public,
    /// The admin listener: only the operator calls and `GET /v0/info` are served.
    Admin,
}

/// `r` restricted to what `listener` serves, given the operator calls `admin` (docs/WIRE.md
/// "Transport security"). Applied outermost, so a refused call is answered before its token or
/// body is read and without being charged to a rate limit.
pub fn gate_operator_calls(
    r: Router,
    listener: Listener,
    admin: &'static [&'static str],
) -> Router {
    r.layer(middleware::from_fn_with_state((listener, admin), gate))
}

async fn gate(
    State((listener, admin)): State<(Listener, &'static [&'static str])>,
    req: Request,
    next: Next,
) -> Response {
    let path = req.uri().path();
    let operator = req.method() == axum::http::Method::POST
        && admin.contains(&path.strip_prefix("/v0/").unwrap_or(path));
    match listener {
        Listener::Public if operator => error(
            StatusCode::FORBIDDEN,
            "rejected",
            "operator calls are served on the admin listener only",
            None,
        ),
        Listener::Admin
            if !operator && !(req.method() == axum::http::Method::GET && path == "/v0/info") =>
        {
            error(StatusCode::NOT_FOUND, "bad_request", "unknown path", None)
        }
        _ => next.run(req).await,
    }
}

/// `r` with every call but the operator calls `admin` charged to its client's token bucket.
fn limited(r: Router, limiter: Option<Arc<RateLimiter>>, admin: &'static [&'static str]) -> Router {
    let r = r.layer(middleware::from_fn(plain_method_path));
    match limiter {
        Some(l) => r.layer(middleware::from_fn_with_state((l, admin), admit)),
        None => r,
    }
}

/// A call's method is the path segment as written. The router would decode `/v0/%73ettled` to
/// `settled` for the handler while the listener gate and the rate limiter, which read the raw path,
/// saw an unknown method: an operator call walked past the admin-listener gate. The Python daemon
/// never decodes the method, so a percent-encoded method is an unknown path here too.
async fn plain_method_path(req: Request, next: Next) -> Response {
    if req.method() == axum::http::Method::POST && req.uri().path().contains('%') {
        return error(StatusCode::NOT_FOUND, "bad_request", "unknown path", None);
    }
    next.run(req).await
}

/// Charge the client one token; answer 429 `rejected` (with `Retry-After`) if it has none left.
/// The body of a refused request is read and dropped, so the client reliably gets the answer.
async fn admit(
    State((limiter, admin)): State<(Arc<RateLimiter>, &'static [&'static str])>,
    req: Request,
    next: Next,
) -> Response {
    let path = req.uri().path();
    if admin.contains(&path.strip_prefix("/v0/").unwrap_or(path)) {
        return next.run(req).await; // refused before their body is read, unless authorised
    }
    let forwarded: Vec<&str> = req
        .headers()
        .get_all("x-forwarded-for")
        .iter()
        .map(|v| v.to_str().unwrap_or("?"))
        .collect(); // a non-text value is malformed: not skipped
    let key = req
        .extensions()
        .get::<ConnectInfo<SocketAddr>>()
        .map(|c| limiter.key_for(c.0.ip(), &forwarded))
        .unwrap_or_default();
    let wait = limiter.admit(&key);
    if wait == 0 {
        let mut req = req;
        req.extensions_mut().insert(ClientKey(key));
        return next.run(req).await;
    }
    let _ = tokio::time::timeout(IDLE_TIMEOUT, to_bytes(req.into_body(), MAX_BODY)).await;
    let mut r = error(
        StatusCode::TOO_MANY_REQUESTS,
        "rejected",
        "rate limited",
        None,
    );
    r.headers_mut()
        .insert(header::RETRY_AFTER, HeaderValue::from(wait));
    r
}

async fn info(State(app): State<App>, RawQuery(query): RawQuery) -> Response {
    // A buyer's challenge, taken as sent (no percent-decoding), as by the reference.
    let nonce = query
        .as_deref()
        .and_then(|q| q.split('&').find_map(|p| p.strip_prefix("nonce=")));
    reply(StatusCode::OK, &obj([("ok", app.w.info_for(nonce))]))
}

async fn charters(State(app): State<App>) -> Response {
    reply(StatusCode::OK, &obj([("ok", app.w.registry().to_json())]))
}

/// One constellation's chain (`[]` if unknown): what a client needs, however many other
/// chains gossip has handed this witness.
async fn charter_chain(State(app): State<App>, Path(cid): Path<String>) -> Response {
    reply(
        StatusCode::OK,
        &obj([("ok", Json::Arr(app.w.registry().raw_chain(&cid).to_vec()))]),
    )
}

async fn bonds_doc(State(app): State<App>) -> Response {
    let path = app.bonds.clone();
    let body = tokio::task::spawn_blocking(move || bonds_body(path.as_deref()))
        .await
        .unwrap_or_else(|_| bonds_body(None));
    (
        StatusCode::OK,
        [(header::CONTENT_TYPE, "application/json")],
        body,
    )
        .into_response()
}

async fn proofs(State(app): State<App>) -> Response {
    reply(StatusCode::OK, &obj([("ok", app.w.proofs())]))
}

fn field<'a>(body: &'a Json, k: &str) -> Result<&'a Json, Response> {
    body.get(k).ok_or_else(|| bad_request(&format!("'{k}'")))
}

/// Constant-time comparison of the `Authorization` header with `Bearer <token>`, for every
/// token that authorises `method`: the admin token, and for a scoped method the stamp token.
fn check_admin(
    method: &str,
    admin: Option<&str>,
    stamp: Option<&str>,
    headers: &HeaderMap,
) -> Result<(), Response> {
    let scoped = SCOPED_METHODS.contains(&method);
    let tokens: Vec<&str> = admin.into_iter().chain(stamp.filter(|_| scoped)).collect();
    if tokens.is_empty() {
        return Err(error(
            StatusCode::FORBIDDEN,
            "rejected",
            "admin calls are disabled on this witness (no admin token)",
            None,
        ));
    }
    let got = headers
        .get(header::AUTHORIZATION)
        .map(|v| v.as_bytes())
        .unwrap_or(b"");
    let mut same = false;
    for token in tokens {
        let want = format!("Bearer {token}");
        // every token is compared, whatever the first said
        same |= got.len() == want.len()
            && got
                .iter()
                .zip(want.as_bytes())
                .fold(0u8, |acc, (a, b)| acc | (a ^ b))
                == 0;
    }
    if same {
        Ok(())
    } else {
        Err(error(
            StatusCode::FORBIDDEN,
            "rejected",
            "bad admin token",
            None,
        ))
    }
}

/// Run `f` on the blocking pool (signature checks must never stall the async workers).
async fn blocking(f: impl FnOnce() -> Outcome + Send + 'static) -> Result<Outcome, Response> {
    tokio::task::spawn_blocking(f).await.map_err(|_| internal())
}

/// Read an authorised operator's body: every read within [`IDLE_TIMEOUT`], all of it within
/// [`framing::large_body_deadline`] of the declared length. `Err(())`: too slow; `Ok(Err(()))`:
/// it ended early or is over `limit`.
async fn read_large(
    mut body: Body,
    limit: usize,
    length: usize,
) -> Result<Result<Vec<u8>, ()>, ()> {
    let end = tokio::time::Instant::now() + framing::large_body_deadline(IDLE_TIMEOUT, length);
    let mut data = Vec::new(); // grown as it arrives: the declared length reserves nothing
    loop {
        let next = std::future::poll_fn(|cx| Pin::new(&mut body).poll_frame(cx));
        let until = end.min(tokio::time::Instant::now() + IDLE_TIMEOUT);
        match tokio::time::timeout_at(until, next).await {
            Err(_) => return Err(()),
            Ok(None) => return Ok(Ok(data)),
            Ok(Some(Err(_))) => return Ok(Err(())),
            Ok(Some(Ok(frame))) => {
                if let Ok(chunk) = frame.into_data() {
                    if data.len() + chunk.len() > limit {
                        return Ok(Err(()));
                    }
                    data.extend_from_slice(&chunk);
                }
            }
        }
    }
}

/// The `page_bytes` of a FREEZE or SUCCEED: the size of page the caller takes a larger snapshot in.
fn page_bytes(body: &Json) -> Result<Option<usize>, Response> {
    match body.get("page_bytes") {
        None | Some(Json::Null) => Ok(None),
        Some(Json::Int(n)) if *n >= 1 => Ok(Some((*n).min(paging::PAGE_BYTES as i128) as usize)),
        Some(_) => Err(bad_request("page_bytes must be a positive integer")),
    }
}

/// A member that a paged hand-over can bring into a charter version: a witness (ADOPT) or a
/// standby member (STANDBY).
trait Joiner {
    /// Is it already of this version (a retried call)? An error if it can never join it.
    fn joined(&self, cid: &str, version: i128) -> Result<bool, Error>;
    /// Is it named by that version, and is that version's charter `charter`?
    fn check_named(&self, cid: &str, version: i128, charter: &Json) -> Result<(), Error>;
    fn join(
        &self,
        cid: &str,
        version: i128,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Outcome;
}

impl Joiner for Witness {
    fn joined(&self, cid: &str, version: i128) -> Result<bool, Error> {
        match self.cid() {
            None => Ok(false),
            Some(c) if c == cid && self.version() == Some(version) => Ok(true),
            Some(_) => Err(Error::Rejected(
                "already a member of a charter version: ADOPT runs once, on a fresh witness".into(),
            )),
        }
    }

    fn check_named(&self, cid: &str, version: i128, charter: &Json) -> Result<(), Error> {
        match self.registry().charter(cid, version) {
            Some(c) if c.is_member(&self.pk) => same_charter(&c.body, charter),
            _ => Err(Error::BadRequest("not a member of this charter".into())),
        }
    }

    fn join(
        &self,
        cid: &str,
        version: i128,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Outcome {
        self.adopt_from(&Json::str(cid), &Json::Int(version), from, checkpoint)
    }
}

impl Joiner for Standby {
    fn joined(&self, cid: &str, version: i128) -> Result<bool, Error> {
        match self.member() {
            None => Ok(false),
            Some((c, v)) if c == cid && v == version => Ok(true),
            Some((c, v)) if c != cid || version <= v => Err(Error::Rejected(
                "already standing by for another version".into(),
            )),
            Some(_) => Ok(false),
        }
    }

    fn check_named(&self, cid: &str, version: i128, charter: &Json) -> Result<(), Error> {
        match self.registry().charter(cid, version) {
            Some(c) if c.successor.as_ref().is_some_and(|k| k.is_member(&self.pk)) => {
                same_charter(&c.body, charter)
            }
            _ => Err(Error::BadRequest(
                "not a member of this version's successor committee".into(),
            )),
        }
    }

    fn join(
        &self,
        cid: &str,
        version: i128,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Outcome {
        self.enter_from(&Json::str(cid), &Json::Int(version), from, checkpoint)
    }
}

fn same_charter(body: &Json, named: &Json) -> Result<(), Error> {
    if named.as_str() == Some(charter_hash(body).as_str()) {
        Ok(())
    } else {
        Err(Error::Rejected(
            "the hand-over is for another charter of this version".into(),
        ))
    }
}

/// `handover_begin`, `_page` and `_commit` (docs/WIRE.md "Hand-over in pages"). One at a time:
/// the staging lock is held across the commit.
fn handover(w: &dyn Joiner, staging: &Arc<Mutex<Staging>>, method: &str, body: &Json) -> Outcome {
    let mut held = staging.lock().expect("staging lock");
    let now = Instant::now();
    let answer = |cid: &str, version: i128, more: Option<bool>| {
        let mut out = vec![
            ("constellation".to_string(), Json::str(cid)),
            ("version".to_string(), Json::Int(version)),
        ];
        if let Some(adopted) = more {
            out.push(("adopted".to_string(), Json::Bool(adopted)));
        }
        Json::Obj(out.into_iter().collect())
    };
    let field = |k: &str| {
        body.get(k)
            .ok_or_else(|| Error::BadRequest(format!("'{k}'")))
    };
    let mut seq = 0;
    let result = (|| match method {
        "handover_begin" => {
            let (cid, version) = (field("constellation")?, field("version")?);
            let (Some(cid), &Json::Int(version)) = (cid.as_str().filter(|_| is_hash(cid)), version)
            else {
                return Err(Error::BadRequest(
                    "constellation or version malformed".into(),
                ));
            };
            if w.joined(cid, version)? {
                return Ok(answer(cid, version, Some(true)));
            }
            w.check_named(cid, version, field("charter")?)?;
            let (name, staged) = held.begin(body, now)?;
            // An abandoned hand-over does not stay in memory.
            expire_staging(staging.clone(), held.idle());
            Ok(obj([
                ("handover", Json::str(name)),
                ("staged", Json::Arr(staged)),
                ("adopted", Json::Bool(false)),
            ]))
        }
        "handover_page" => held.page(body, now),
        _ => {
            let (cid, version, pages) = held.complete(field("handover")?, now)?;
            if !w.joined(&cid, version)? {
                let (r, s) = w.join(&cid, version, Source::Pages(&pages), body.get("checkpoint"));
                seq = s;
                r?;
            }
            held.clear();
            Ok(answer(&cid, version, None))
        }
    })();
    (result, seq)
}

/// Sweep the staging until it holds nothing.
fn expire_staging(staging: Arc<Mutex<Staging>>, idle: Duration) {
    let Ok(rt) = tokio::runtime::Handle::try_current() else {
        return;
    };
    rt.spawn(async move {
        let step = idle.min(Duration::from_secs(30));
        loop {
            tokio::time::sleep(step).await;
            // Busy means in use.
            if let Ok(mut s) = staging.try_lock() {
                if s.sweep(Instant::now()) {
                    return;
                }
            }
        }
    });
}

/// Check the token of an operator call (before its body is read), then read and parse the body:
/// a JSON object of at most [`MAX_BODY`] bytes ([`MAX_ADMIN_BODY`] for an operator call).
async fn read_body(
    method: &str,
    admin: bool,
    tokens: (Option<&str>, Option<&str>),
    headers: &HeaderMap,
    body: Body,
) -> Result<Json, Response> {
    if admin {
        check_admin(method, tokens.0, tokens.1, headers)?;
    }
    // A client that stops sending is dropped, never waited on forever. An authorised operator's
    // evidence is given more time, in proportion to its length (`framing::large_body_deadline`).
    // `sell_stamp` carries one number.
    let big = admin && !SCOPED_METHODS.contains(&method);
    let limit = if big {
        paging::body_limit(method).unwrap_or(MAX_ADMIN_BODY)
    } else {
        MAX_BODY
    };
    // The head's check left at most ten ASCII digits.
    let declared = headers
        .get(header::CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok())
        .map(|v| v.parse::<usize>().unwrap_or(usize::MAX));
    if declared.is_some_and(|n| n > limit) {
        return Err(bad_request("body too large"));
    }
    let read = async {
        if big {
            // Without a Content-Length (no wire request: the head's check requires one) the
            // limit stands in for it.
            read_large(body, limit, declared.unwrap_or(limit)).await
        } else {
            tokio::time::timeout(IDLE_TIMEOUT, to_bytes(body, limit))
                .await
                .map(|r| r.map(Vec::from).map_err(drop))
                .map_err(drop)
        }
    };
    let bytes = match read.await {
        Ok(Ok(b)) => b,
        // Within the limit, what fails is a body that ends before its Content-Length.
        Ok(Err(_)) if declared.is_some() => {
            return Err(bad_request("body shorter than Content-Length"))
        }
        Ok(Err(_)) => return Err(bad_request("body too large")),
        Err(_) => return Err(bad_request("body not received in time")),
    };
    let body = if bytes.is_empty() {
        Json::Obj(Default::default())
    } else {
        // Evidence nests what requests carried a few levels deeper (as in the store).
        match if big {
            parse_with_depth(&bytes, MAX_DEPTH + 16)
        } else {
            parse(&bytes)
        } {
            Ok(v) => v,
            Err(e) => return Err(bad_request(&e.to_string())),
        }
    };
    if body.as_obj().is_none() {
        return Err(bad_request("body must be an object"));
    }
    Ok(body)
}

/// A SPEND without a stamp that asks a stamped witness to verify a seal (SPEC §5.1 step 4b) is
/// also charged to its client's much smaller budget for those: 0 if admitted (or not one), else
/// the seconds to wait.
fn unstamped_wait(app: &App, req: &Json, client: Option<&Extension<ClientKey>>) -> u64 {
    let absent = |k| matches!(req.get(k), None | Some(Json::Null));
    match (&app.stampless, client) {
        (Some(l), Some(c))
            if app.w.stamp_key().is_some()
                && req.as_obj().is_some()
                && absent("stamp")
                && !absent("seal") =>
        {
            l.admit(&c.0 .0)
        }
        _ => 0,
    }
}

async fn call(
    State(app): State<App>,
    Path(method): Path<String>,
    client: Option<Extension<ClientKey>>,
    headers: HeaderMap,
    body: Body,
) -> Response {
    let admin = ADMIN_METHODS.contains(&method.as_str());
    let body = match read_body(
        &method,
        admin,
        (app.admin_token.as_deref(), app.stamp_token.as_deref()),
        &headers,
        body,
    )
    .await
    {
        Ok(b) => b,
        Err(r) => return r,
    };
    let w = app.w.clone();
    let outcome: Result<Outcome, Response> = match method.as_str() {
        "spend" => match field(&body, "request") {
            Ok(req) => match unstamped_wait(&app, req, client.as_ref()) {
                0 => {
                    let req = req.clone();
                    // The witness is told who asks only where unstamped requests are limited.
                    let who = client.filter(|_| app.stampless.is_some()).map(|c| c.0 .0);
                    blocking(move || w.spend_for(&req, who.as_deref())).await
                }
                wait => {
                    let mut r = error(
                        StatusCode::TOO_MANY_REQUESTS,
                        "rejected",
                        "rate limited",
                        None,
                    );
                    r.headers_mut()
                        .insert(header::RETRY_AFTER, HeaderValue::from(wait));
                    Err(r)
                }
            },
            Err(r) => Err(r),
        },
        "release" => match (field(&body, "sigil"), field(&body, "proof")) {
            (Ok(s), Ok(p)) => {
                let (sigil, proof) = (s.clone(), p.clone());
                // Death proofs can carry many signatures.
                blocking(move || w.release(&sigil, &proof)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "status" => field(&body, "sigil").map(|s| w.status_at(s, body.get("gen"))),
        "unheld" => match field(&body, "request") {
            Ok(req) => {
                let req = req.clone();
                blocking(move || w.unheld(&req)).await
            }
            Err(r) => Err(r),
        },
        "expire" => match (field(&body, "sigil"), field(&body, "certificate")) {
            (Ok(s), Ok(c)) => {
                let (sigil, cert) = (s.clone(), c.clone());
                // A certificate carries a signature per member.
                blocking(move || w.expire(&sigil, &cert)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "receipt" => match (field(&body, "sigil"), field(&body, "certificate")) {
            (Ok(x), Ok(c)) => {
                let (sigil, cert) = (x.clone(), c.clone());
                blocking(move || w.receipt(&sigil, &cert)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "settle" => match field(&body, "settlement") {
            Ok(c) => {
                let c = c.clone();
                // A certificate carries a seal per input.
                blocking(move || w.settle(&c)).await
            }
            Err(r) => Err(r),
        },
        "settled" => Ok((Ok(w.settled_records()), 0)),
        "handover_size" => {
            let ck = body.get("checkpoint").cloned();
            blocking(move || w.handover_size(ck.as_ref())).await
        }
        "heartbeat" => field(&body, "challenge").map(|c| w.heartbeat(c)),
        "sell_stamp" => field(&body, "blinded").map(|b| w.sell_stamp(b)),
        "gossip" => blocking(move || w.gossip(&body)).await,
        "freeze" => match (field(&body, "charter"), page_bytes(&body)) {
            (Ok(c), Ok(page)) => {
                let (c, ck) = (c.clone(), body.get("checkpoint").cloned());
                blocking(move || w.freeze_paged(&c, ck.as_ref(), page)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "snapshot_page" => blocking(move || w.snapshot_page(&body)).await,
        "handover_begin" | "handover_page" | "handover_commit" => {
            let staging = app.staging.clone();
            blocking(move || handover(&*w, &staging, &method, &body)).await
        }
        "adopt" => {
            let checked = field(&body, "constellation")
                .and_then(|_| field(&body, "version"))
                .and_then(|_| field(&body, "snapshots"))
                .and_then(|s| {
                    if s.as_arr().is_some() {
                        Ok(())
                    } else {
                        Err(bad_request("snapshots must be a list"))
                    }
                });
            match checked {
                Ok(()) => {
                    blocking(move || {
                        let null = Json::Null;
                        let (c, v) = (
                            body.get("constellation").unwrap_or(&null),
                            body.get("version").unwrap_or(&null),
                        );
                        let snaps = body
                            .get("snapshots")
                            .and_then(Json::as_arr)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        w.adopt_once_with(c, v, snaps, body.get("checkpoint"))
                    })
                    .await
                }
                Err(r) => Err(r),
            }
        }
        other => Err(bad_request(&format!("unknown method '{other}'"))),
    };
    let (result, seq) = match outcome {
        Ok(o) => o,
        Err(r) => return r,
    };
    #[cfg(feature = "failpoints")]
    let skip = crate::failpoint::mutant("reply_before_commit");
    #[cfg(not(feature = "failpoints"))]
    let skip = false;
    if !skip {
        app.w.store.wait_async(seq).await; // persist before answering (SPEC §5)
    }
    crate::failpoint!("server:after_wait");
    result_response(result)
}

// --------------------------------------------------------------------------- standby

#[derive(Clone)]
struct StandbyApp {
    s: Arc<Standby>,
    staging: Arc<Mutex<Staging>>,
    admin_token: Option<Arc<str>>,
    /// Member URLs `/v0/probe` challenges when its body names none.
    members: Arc<Vec<String>>,
}

/// The router of a standby member (SPEC §5.5), as the reference's `StandbyServer`: `admin_token`
/// enables the operator calls (`standby`, `succeed`, `probe`), every other call is charged to
/// `limiter`, and `members` are the witness URLs `/v0/probe` challenges by default.
pub fn standby_router(
    s: Arc<Standby>,
    admin_token: Option<String>,
    limiter: Option<Arc<RateLimiter>>,
    members: Vec<String>,
) -> Router {
    let r = Router::new()
        .route("/v0/info", get(sb_info).post(get_only))
        .route("/v0/charters", get(sb_charters).post(get_only))
        .route("/v0/charters/:cid", get(sb_charter_chain).post(get_only))
        .route("/v0/proofs", get(sb_proofs).post(get_only))
        .route(
            "/v0/:method",
            post(sb_call).fallback(|| async {
                error(StatusCode::NOT_FOUND, "bad_request", "unknown path", None)
            }),
        )
        .fallback(|| async { error(StatusCode::NOT_FOUND, "bad_request", "unknown path", None) })
        .with_state(StandbyApp {
            s,
            staging: Default::default(),
            admin_token: admin_token.map(Arc::from),
            members: Arc::new(members),
        });
    limited(r, limiter, &STANDBY_ADMIN_METHODS)
}

async fn sb_info(State(app): State<StandbyApp>) -> Response {
    reply(StatusCode::OK, &obj([("ok", app.s.info())]))
}

async fn sb_charters(State(app): State<StandbyApp>) -> Response {
    reply(StatusCode::OK, &obj([("ok", app.s.registry().to_json())]))
}

async fn sb_charter_chain(State(app): State<StandbyApp>, Path(cid): Path<String>) -> Response {
    reply(
        StatusCode::OK,
        &obj([("ok", Json::Arr(app.s.registry().raw_chain(&cid).to_vec()))]),
    )
}

async fn sb_proofs(State(app): State<StandbyApp>) -> Response {
    reply(StatusCode::OK, &obj([("ok", app.s.proofs())]))
}

async fn sb_call(
    State(app): State<StandbyApp>,
    Path(method): Path<String>,
    headers: HeaderMap,
    body: Body,
) -> Response {
    let admin = STANDBY_ADMIN_METHODS.contains(&method.as_str());
    let body = match read_body(
        &method,
        admin,
        (app.admin_token.as_deref(), None),
        &headers,
        body,
    )
    .await
    {
        Ok(b) => b,
        Err(r) => return r,
    };
    let s = app.s.clone();
    let outcome: Result<Outcome, Response> = match method.as_str() {
        "mirror" => match field(&body, "request") {
            Ok(req) => {
                let req = req.clone();
                blocking(move || s.mirror_bind(&req)).await
            }
            Err(r) => Err(r),
        },
        "note_release" => match (field(&body, "sigil"), field(&body, "entry")) {
            (Ok(x), Ok(e)) => {
                let (sigil, entry) = (x.clone(), e.clone());
                blocking(move || s.note_release(&sigil, &entry)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "gossip" => blocking(move || s.gossip(&body)).await,
        "status" => field(&body, "sigil").map(|x| s.status_at(x, body.get("gen"))),
        "unheld" => match field(&body, "request") {
            Ok(req) => {
                let req = req.clone();
                blocking(move || s.unheld(&req)).await
            }
            Err(r) => Err(r),
        },
        "expire" => match (field(&body, "sigil"), field(&body, "certificate")) {
            (Ok(x), Ok(c)) => {
                let (sigil, cert) = (x.clone(), c.clone());
                blocking(move || s.expire(&sigil, &cert)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "receipt" => match (field(&body, "sigil"), field(&body, "certificate")) {
            (Ok(x), Ok(c)) => {
                let (sigil, cert) = (x.clone(), c.clone());
                blocking(move || s.receipt(&sigil, &cert)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "settled" => Ok((Ok(s.settled_records()), 0)),
        "handover_size" => {
            let ck = body.get("checkpoint").cloned();
            blocking(move || s.handover_size(ck.as_ref())).await
        }
        "standby" => {
            let checked = field(&body, "constellation")
                .and_then(|_| field(&body, "version"))
                .and_then(|_| field(&body, "snapshots"))
                .and_then(|x| {
                    if x.as_arr().is_some() {
                        Ok(())
                    } else {
                        Err(bad_request("snapshots must be a list"))
                    }
                });
            match checked {
                Ok(()) => {
                    blocking(move || {
                        let null = Json::Null;
                        let (c, v) = (
                            body.get("constellation").unwrap_or(&null),
                            body.get("version").unwrap_or(&null),
                        );
                        let snaps = body
                            .get("snapshots")
                            .and_then(Json::as_arr)
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        s.enter(c, v, snaps, body.get("checkpoint"))
                    })
                    .await
                }
                Err(r) => Err(r),
            }
        }
        "succeed" => match (field(&body, "charter"), page_bytes(&body)) {
            (Ok(c), Ok(page)) => {
                let (c, sigs, ck) = (
                    c.clone(),
                    body.get("sigs").cloned(),
                    body.get("checkpoint").cloned(),
                );
                blocking(move || s.succeed_paged(&c, sigs.as_ref(), ck.as_ref(), page)).await
            }
            (Err(r), _) | (_, Err(r)) => Err(r),
        },
        "snapshot_page" => blocking(move || s.snapshot_page(&body)).await,
        "handover_begin" | "handover_page" | "handover_commit" => {
            let staging = app.staging.clone();
            blocking(move || handover(&*s, &staging, &method, &body)).await
        }
        "probe" => {
            let urls: Option<Vec<String>> = match body.get("urls") {
                None => Some(app.members.as_ref().clone()),
                Some(Json::Arr(a)) => a.iter().map(|u| u.as_str().map(str::to_string)).collect(),
                Some(_) => None,
            };
            match urls {
                None => Err(bad_request("urls must be a list of strings")),
                Some(urls) => match crate::probe_url::validate_probe_urls(&urls) {
                    Err(e) => Err(bad_request(&e)),
                    Ok(()) => {
                        blocking(move || {
                            let n = s.probe(&urls);
                            (Ok(obj([("answered", Json::Int(n as i128))])), 0)
                        })
                        .await
                    }
                },
            }
        }
        other => Err(bad_request(&format!("unknown method '{other}'"))),
    };
    let (result, seq) = match outcome {
        Ok(o) => o,
        Err(r) => return r,
    };
    #[cfg(feature = "failpoints")]
    let skip = crate::failpoint::mutant("reply_before_commit");
    #[cfg(not(feature = "failpoints"))]
    let skip = false;
    if !skip {
        app.s.store.wait_async(seq).await; // persist before answering (SPEC §5)
    }
    crate::failpoint!("server:after_wait");
    result_response(result)
}

// --------------------------------------------------------------------------- serving

/// Serve `app` on `listener` until `shutdown` resolves, then finish the open connections.
///
/// At most [`MAX_CONNECTIONS`] connections are open at once, and at most `per_client` from one
/// client ([`client_key`]); a connection over a cap is closed unread. A connection is closed if
/// its client takes longer than [`IDLE_TIMEOUT`] to send a request's headers (also between
/// requests), to send its body (see `call`), or to accept the reply. Each request carries the
/// peer address as `ConnectInfo<SocketAddr>`, which the rate limit uses.
pub async fn serve<F>(
    listener: tokio::net::TcpListener,
    app: Router,
    per_client: Option<usize>,
    shutdown: F,
) -> io::Result<()>
where
    F: Future<Output = ()> + Send + 'static,
{
    serve_with(
        listener,
        app,
        ConnectionLimiter::new(MAX_CONNECTIONS, per_client),
        IDLE_TIMEOUT,
        shutdown,
    )
    .await
}

/// [`serve`] over TLS when `tls` is given: each accepted connection must finish its handshake
/// within [`IDLE_TIMEOUT`] (it holds a connection slot meanwhile), and is then served exactly
/// as a plain one.
pub async fn serve_tls<F>(
    listener: tokio::net::TcpListener,
    app: Router,
    per_client: Option<usize>,
    tls: Option<TlsAcceptor>,
    shutdown: F,
) -> io::Result<()>
where
    F: Future<Output = ()> + Send + 'static,
{
    serve_inner(
        listener,
        app,
        ConnectionLimiter::new(MAX_CONNECTIONS, per_client),
        IDLE_TIMEOUT,
        tls,
        TrustedProxies::default(),
        shutdown,
    )
    .await
}

/// [`serve_tls`] where connections from `proxies` (`--trusted-proxy`) share their address among all
/// their clients, so they are exempt from the per-client cap (the total still holds).
pub async fn serve_tls_proxied<F>(
    listener: tokio::net::TcpListener,
    app: Router,
    per_client: Option<usize>,
    tls: Option<TlsAcceptor>,
    proxies: TrustedProxies,
    shutdown: F,
) -> io::Result<()>
where
    F: Future<Output = ()> + Send + 'static,
{
    serve_inner(
        listener,
        app,
        ConnectionLimiter::new(MAX_CONNECTIONS, per_client),
        IDLE_TIMEOUT,
        tls,
        proxies,
        shutdown,
    )
    .await
}

/// A rustls acceptor for the PEM certificate chain in `cert` and the private key in `key`
/// (PKCS#8, PKCS#1 or SEC1): TLS 1.2 at the least, no client certificates, HTTP/1.1 only. The
/// files are judged as the reference judges them (docs/WIRE.md "Files",
/// `tests/tls_file_cases.json`): the first certificate is the server's and has not expired, and
/// the key file holds exactly one unencrypted key.
pub fn load_tls(cert: &str, key: &str) -> Result<TlsAcceptor, String> {
    use rustls_pki_types::{CertificateDer, PrivateKeyDer};
    use rustls_pki_types::{PrivatePkcs1KeyDer, PrivatePkcs8KeyDer, PrivateSec1KeyDer};
    let in_file = |path: &str, e: String| format!("{path}: {e}");
    let certs: Vec<CertificateDer<'static>> =
        config::pem_certificates(&config::read_file(cert, Some(config::MAX_TLS_FILE))?)
            .map_err(|e| in_file(cert, e))?
            .into_iter()
            .map(CertificateDer::from)
            .collect();
    for (i, c) in certs.iter().enumerate() {
        let validity = config::certificate_validity(c);
        let parses = tokio_rustls::rustls::RootCertStore::empty().add(c.clone());
        let (Some((_, not_after)), Ok(())) = (validity, parses) else {
            return Err(in_file(
                cert,
                "a CERTIFICATE block holds no certificate".into(),
            ));
        };
        if i == 0 && not_after < crate::client::unix_now() {
            return Err(in_file(cert, "the certificate expired".into()));
        }
    }
    let (label, der) =
        config::pem_private_key(&config::read_file(key, Some(config::MAX_TLS_FILE))?)
            .map_err(|e| in_file(key, e))?;
    let der = match label.as_str() {
        "RSA PRIVATE KEY" => PrivateKeyDer::Pkcs1(PrivatePkcs1KeyDer::from(der)),
        "EC PRIVATE KEY" => PrivateKeyDer::Sec1(PrivateSec1KeyDer::from(der)),
        _ => PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(der)),
    };
    #[allow(deprecated)]
    // the ring provider's own default list; the PQ-capable defaults need aws-lc
    let provider = Arc::new(tokio_rustls::rustls::crypto::ring::default_provider());
    let mut config = tokio_rustls::rustls::ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[
            &tokio_rustls::rustls::version::TLS13,
            &tokio_rustls::rustls::version::TLS12,
        ])
        .map_err(|e| e.to_string())?
        .with_no_client_auth()
        .with_single_cert(certs, der)
        .map_err(|e| match e {
            tokio_rustls::rustls::Error::General(_) => format!(
                "{key}: unsupported private key (give {}): {e}",
                config::TLS_KEY_TYPES
            ),
            e => format!("{cert}, {key}: {e}"),
        })?;
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    Ok(TlsAcceptor::from(Arc::new(config)))
}

/// Refuse a non-loopback listener without TLS unless `insecure_http` (docs/WIRE.md "Transport
/// security"). `listeners` are `(flag, host)` pairs.
pub fn require_secure_exposure(
    listeners: &[(&str, &str)],
    tls: bool,
    insecure_http: bool,
) -> Result<(), String> {
    if tls || insecure_http {
        return Ok(());
    }
    for (flag, host) in listeners {
        if !crate::ratelimit::is_loopback(host) {
            return Err(format!(
                "{flag} {host} is not a loopback address and TLS is not configured: refusing to serve plain HTTP \
                 (give --tls-cert and --tls-key, or --insecure-http if TLS terminates in front of this daemon)"
            ));
        }
    }
    Ok(())
}

/// [`serve`] with explicit connection caps and idle timeout (for tests).
pub async fn serve_with<F>(
    listener: tokio::net::TcpListener,
    app: Router,
    conns: Arc<ConnectionLimiter>,
    idle: Duration,
    shutdown: F,
) -> io::Result<()>
where
    F: Future<Output = ()> + Send + 'static,
{
    serve_inner(
        listener,
        app,
        conns,
        idle,
        None,
        TrustedProxies::default(),
        shutdown,
    )
    .await
}

async fn serve_inner<F>(
    listener: tokio::net::TcpListener,
    app: Router,
    conns: Arc<ConnectionLimiter>,
    idle: Duration,
    tls: Option<TlsAcceptor>,
    proxies: TrustedProxies,
    shutdown: F,
) -> io::Result<()>
where
    F: Future<Output = ()> + Send + 'static,
{
    let (stop_tx, stop_rx) = tokio::sync::watch::channel(false);
    let mut tasks = tokio::task::JoinSet::new();
    tokio::pin!(shutdown);
    loop {
        let (stream, addr) = tokio::select! {
            r = listener.accept() => match r {
                Ok(x) => x,
                Err(e) => {
                    // Out of descriptors and the like: back off instead of spinning.
                    if !matches!(e.kind(), io::ErrorKind::ConnectionAborted | io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionRefused) {
                        tokio::time::sleep(Duration::from_millis(100)).await;
                    }
                    continue;
                }
            },
            _ = &mut shutdown => break,
        };
        while tasks.try_join_next().is_some() {}
        let slot = if proxies.is_proxy(addr.ip()) {
            conns.acquire_proxy(&client_key(addr.ip()))
        } else {
            conns.acquire(&client_key(addr.ip()))
        };
        let Some(slot) = slot else {
            drop(stream); // over a cap: closed unread
            continue;
        };
        let _ = stream.set_nodelay(true);
        let app = app.clone();
        let stop = stop_rx.clone();
        let tls = tls.clone();
        tasks.spawn(async move {
            let slot = Arc::new(slot);
            match tls {
                None => serve_connection(stream, addr, app, idle, stop, slot).await,
                Some(acceptor) => {
                    // The handshake is the client's first words: it gets no more patience than a
                    // request's headers, and a failed one (a plain-HTTP client, a stall) just ends.
                    if let Ok(Ok(stream)) =
                        tokio::time::timeout(idle, acceptor.accept(stream)).await
                    {
                        serve_connection(stream, addr, app, idle, stop, slot).await
                    }
                }
            }
        });
    }
    drop(listener);
    let _ = stop_tx.send(true);
    while tasks.join_next().await.is_some() {}
    Ok(())
}

/// One connection's HTTP exchanges (plain or TLS), until the client leaves or `stop` fires.
async fn serve_connection<S>(
    stream: S,
    addr: SocketAddr,
    app: Router,
    idle: Duration,
    mut stop: tokio::sync::watch::Receiver<bool>,
    slot: Arc<ConnectionGuard>,
) where
    S: AsyncRead + AsyncWrite + Unpin + Send + 'static,
{
    let mut io = WriteTimeout::new(stream, idle);
    // The head is judged before hyper sees it (`crate::framing`); a silent or trickling client is
    // dropped after `idle`, and at a stop a connection that has sent no whole request is just closed.
    let head = tokio::select! {
        h = tokio::time::timeout(idle, framing::read_head(&mut io)) => h.unwrap_or(framing::Head::Gone),
        _ = stop.changed() => return,
    };
    let data = match head {
        framing::Head::Ok(data) => data,
        framing::Head::Refused(e) => {
            slot.answered();
            if io.write_all(&framing::refusal(&e)).await.is_ok() {
                framing::linger(&mut io).await;
            }
            return;
        }
        framing::Head::Gone => return,
    };
    let svc = hyper::service::service_fn(move |mut req: hyper::Request<hyper::body::Incoming>| {
        req.extensions_mut().insert(ConnectInfo(addr));
        let mut app = app.clone();
        let slot = slot.clone();
        // Boxed so that the connection is `Unpin`, which `poll_without_shutdown` needs.
        Box::pin(async move {
            let reply = tower_service::Service::call(&mut app, req.map(Body::new)).await;
            slot.answered();
            reply
        })
    });
    let mut builder = hyper::server::conn::http1::Builder::new();
    // One request per connection; a client that half-closes after it still gets its answer.
    builder.keep_alive(false).half_close(true);
    let io = hyper_util::rt::TokioIo::new(framing::Prefixed::new(data, io));
    let mut conn = builder.serve_connection(io, svc);
    let done = {
        let exchange = std::future::poll_fn(|cx| conn.poll_without_shutdown(cx));
        tokio::pin!(exchange);
        tokio::select! {
            r = exchange.as_mut() => Some(r),
            _ = stop.changed() => None,
        }
    };
    let done = match done {
        Some(r) => r,
        None => {
            Pin::new(&mut conn).graceful_shutdown();
            std::future::poll_fn(|cx| conn.poll_without_shutdown(cx)).await
        }
    };
    if done.is_ok() {
        let mut io = conn.into_parts().io.into_inner().into_inner();
        framing::linger(&mut io).await;
    }
}

/// A stream whose writes fail once the peer has accepted nothing for `timeout` (a client that
/// never reads its reply would otherwise hold its connection forever). Reads are untouched:
/// hyper times out reading headers, and `call` times out reading bodies.
struct WriteTimeout<S> {
    io: S,
    timeout: Duration,
    deadline: Option<Pin<Box<tokio::time::Sleep>>>,
}

impl<S> WriteTimeout<S> {
    fn new(io: S, timeout: Duration) -> WriteTimeout<S> {
        WriteTimeout {
            io,
            timeout,
            deadline: None,
        }
    }

    /// After a write returned `Pending`: fail if the deadline has passed, else keep waiting.
    fn stalled(&mut self, cx: &mut Context<'_>) -> Poll<io::Error> {
        let timeout = self.timeout;
        let d = self
            .deadline
            .get_or_insert_with(|| Box::pin(tokio::time::sleep(timeout)));
        match d.as_mut().poll(cx) {
            Poll::Ready(()) => Poll::Ready(io::Error::new(
                io::ErrorKind::TimedOut,
                "client stopped reading",
            )),
            Poll::Pending => Poll::Pending,
        }
    }
}

impl<S: AsyncRead + Unpin> AsyncRead for WriteTimeout<S> {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_read(cx, buf)
    }
}

impl<S: AsyncWrite + Unpin> AsyncWrite for WriteTimeout<S> {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        match Pin::new(&mut self.io).poll_write(cx, buf) {
            Poll::Pending => self.stalled(cx).map(Err),
            done => {
                self.deadline = None;
                done
            }
        }
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        match Pin::new(&mut self.io).poll_flush(cx) {
            Poll::Pending => self.stalled(cx).map(Err),
            done => {
                self.deadline = None;
                done
            }
        }
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.io).poll_shutdown(cx)
    }
}
