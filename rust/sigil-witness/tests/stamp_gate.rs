//! `sell_stamp` is an operator call (docs/design/PAID_STAMPS.md, tests A1-A6 on the Rust side):
//! the admin token and the scoped stamp token authorise it, the stamp token authorises nothing
//! else, an unauthorised call is refused before its body is read and is never rate limited like a
//! public call, and `/v0/info` carries the advertised desk.

use std::sync::Arc;

use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{obj, parse, Json};
use sigil_witness::ratelimit::RateLimiter;
use sigil_witness::stamps::{blind, parse_hex, to_hex, unblind, StampKey};
use sigil_witness::store::Store;
use sigil_witness::testkit::{genesis, spend_request};
use sigil_witness::witness::{system_clock, Witness};

fn witness(tag: &str) -> (Arc<Witness>, StampKey, String, KeyPair) {
    witness_with(tag, None)
}

fn witness_with(tag: &str, desk: Option<Json>) -> (Arc<Witness>, StampKey, String, KeyPair) {
    let keys: Vec<KeyPair> = (0..4)
        .map(|i| KeyPair::from_py_seed(format!("{tag}{i}").as_bytes()))
        .collect();
    let (cid, regj) = genesis(tag, &keys.iter().collect::<Vec<_>>());
    let reg = sigil_witness::charter::Registry::from_json(&regj).unwrap();
    let key = StampKey::generate(512);
    let w = Witness::open(
        KeyPair::from_py_seed(format!("{tag}0").as_bytes()),
        reg,
        &cid,
        Store::memory(),
        Default::default(),
        system_clock(),
    )
    .unwrap()
    .with_stamps(StampKey::from_json(&key.numbers_json()).unwrap());
    let w = match desk {
        Some(d) => w.with_desk(d),
        None => w,
    };
    (Arc::new(w), key, cid, KeyPair::from_py_seed(b"gate-owner"))
}

async fn http(
    addr: std::net::SocketAddr,
    method: &str,
    path: &str,
    auth: Option<&str>,
    body: &str,
) -> (u16, Json) {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    let mut s = tokio::net::TcpStream::connect(addr).await.unwrap();
    let auth = auth
        .map(|a| format!("Authorization: {a}\r\n"))
        .unwrap_or_default();
    let req = format!(
        "{method} {path} HTTP/1.1\r\nHost: t\r\nConnection: close\r\nContent-Type: application/json\r\n{auth}Content-Length: {}\r\n\r\n{body}",
        body.len()
    );
    s.write_all(req.as_bytes()).await.unwrap();
    let mut out = Vec::new();
    s.read_to_end(&mut out).await.unwrap();
    let text = String::from_utf8(out).unwrap();
    let code = text[9..12].parse().unwrap();
    let json = text.split_once("\r\n\r\n").map(|(_, b)| b).unwrap_or("");
    (code, parse(json.as_bytes()).unwrap_or(Json::Null))
}

async fn serve(
    w: Arc<Witness>,
    admin: Option<&str>,
    stamp: Option<&str>,
    limiter: Option<Arc<RateLimiter>>,
) -> std::net::SocketAddr {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let app = sigil_witness::server::router_with_tokens(
        w,
        admin.map(str::to_string),
        stamp.map(str::to_string),
        limiter,
    );
    tokio::spawn(sigil_witness::server::serve(
        listener,
        app,
        None,
        std::future::pending(),
    ));
    addr
}

fn msg(r: &Json) -> Option<&str> {
    r.get("message").and_then(Json::as_str)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sell_stamp_requires_a_token_and_the_signature_is_a_valid_stamp() {
    let (w, key, cid, owner) = witness("gate-a");
    let addr = serve(w.clone(), Some("adm"), Some("stp"), None).await;
    let r = num_bigint_dig::BigUint::from(123_456_789u64);
    let blinded = to_hex(&blind(&key.n, &key.e, "feed", &r));
    let body = obj([("blinded", Json::str(&blinded))]).canonical_string();
    for bad in [
        None,
        Some("Bearer nope"),
        Some("Bearer adm2"),
        Some("adm"),
        Some("bearer adm"),
    ] {
        let (c, r) = http(addr, "POST", "/v0/sell_stamp", bad, &body).await;
        assert_eq!(
            (c, r.get("error").and_then(Json::as_str), msg(&r)),
            (403, Some("rejected"), Some("bad admin token")),
            "{bad:?}"
        );
    }
    for token in ["Bearer adm", "Bearer stp"] {
        let (c, reply) = http(addr, "POST", "/v0/sell_stamp", Some(token), &body).await;
        assert_eq!(c, 200, "{}", reply.canonical_string());
        let bsig = parse_hex(reply.get("ok").unwrap().as_str().unwrap()).unwrap();
        let sig = unblind(&key.n, &bsig, &r).unwrap();
        let stamp = obj([
            ("serial", Json::str("feed")),
            ("sig", Json::str(to_hex(&sig))),
        ]);
        assert!(key.verify(&stamp));
        // A5: the stamp obtained through the operator path is redeemed once.
        let (mut req, _, _) =
            spend_request(&owner, &cid, &format!("aa{}", token.len()), 0, 1 << 40, "m");
        if let Json::Obj(m) = &mut req {
            m.insert("stamp".into(), stamp);
        }
        let first = http(
            addr,
            "POST",
            "/v0/spend",
            None,
            &obj([("request", req.clone())]).canonical_string(),
        )
        .await;
        if token == "Bearer adm" {
            assert_eq!(first.0, 200, "{}", first.1.canonical_string());
            // A second sigil with the same stamp: refused.
            let (mut req2, _, _) = spend_request(&owner, &cid, "bb", 0, 1 << 40, "m");
            if let Json::Obj(m) = &mut req2 {
                m.insert(
                    "stamp".into(),
                    obj([
                        ("serial", Json::str("feed")),
                        ("sig", Json::str(to_hex(&sig))),
                    ]),
                );
            }
            let (c, spent) = http(
                addr,
                "POST",
                "/v0/spend",
                None,
                &obj([("request", req2)]).canonical_string(),
            )
            .await;
            assert_eq!((c, msg(&spent)), (403, Some("missing or spent stamp")));
        }
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn the_scoped_token_only_signs_stamps() {
    let (w, _key, _cid, _) = witness("gate-b");
    let addr = serve(w.clone(), Some("adm"), Some("stp"), None).await;
    let (c, r) = http(addr, "POST", "/v0/freeze", Some("Bearer stp"), "{}").await;
    assert_eq!((c, msg(&r)), (403, Some("bad admin token")));
    let (c, r) = http(addr, "POST", "/v0/adopt", Some("Bearer stp"), "{}").await;
    assert_eq!((c, msg(&r)), (403, Some("bad admin token")));
    let (c, r) = http(addr, "POST", "/v0/settled", Some("Bearer stp"), "{}").await;
    assert_eq!((c, msg(&r)), (403, Some("bad admin token")));
    assert!(!w.frozen(), "the witness is unchanged");
    // A witness with a stamp token only has its other operator calls disabled.
    let only = serve(w.clone(), None, Some("stp"), None).await;
    let (c, r) = http(only, "POST", "/v0/freeze", Some("Bearer stp"), "{}").await;
    assert_eq!(
        (c, msg(&r)),
        (
            403,
            Some("admin calls are disabled on this witness (no admin token)")
        )
    );
    // And one with no token at all refuses sell_stamp the same way.
    let none = serve(w, None, None, None).await;
    let (c, r) = http(
        none,
        "POST",
        "/v0/sell_stamp",
        Some("Bearer stp"),
        "{\"blinded\":\"2\"}",
    )
    .await;
    assert_eq!(
        (c, msg(&r)),
        (
            403,
            Some("admin calls are disabled on this witness (no admin token)")
        )
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sell_stamp_is_not_rate_limited_like_a_public_call() {
    let (w, key, _, _) = witness("gate-c");
    let limiter = Arc::new(RateLimiter::new(0.001, 1).unwrap());
    let addr = serve(w, Some("adm"), Some("stp"), Some(limiter)).await;
    let blinded = to_hex(&blind(
        &key.n,
        &key.e,
        "s",
        &num_bigint_dig::BigUint::from(99u64),
    ));
    let body = obj([("blinded", Json::str(&blinded))]).canonical_string();
    for _ in 0..4 {
        let (c, _) = http(addr, "POST", "/v0/sell_stamp", Some("Bearer stp"), &body).await;
        assert_eq!(c, 200, "an authorised sell_stamp is exempt");
    }
    // Unauthenticated calls are refused (403) before the body is read, not charged 429s.
    for _ in 0..4 {
        let (c, r) = http(addr, "POST", "/v0/sell_stamp", None, &body).await;
        assert_eq!((c, msg(&r)), (403, Some("bad admin token")));
    }
    // A public call is limited as usual: the bucket of one token is spent by the first.
    let status = obj([("sigil", Json::str("00".repeat(32)))]).canonical_string();
    assert_eq!(http(addr, "POST", "/v0/status", None, &status).await.0, 200);
    assert_eq!(http(addr, "POST", "/v0/status", None, &status).await.0, 429);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn info_advertises_the_desk() {
    let (w, _key, _cid, _) = witness("gate-d");
    let addr = serve(w.clone(), Some("adm"), None, None).await;
    let (_, info) = http(addr, "GET", "/v0/info", None, "").await;
    assert_eq!(info.get("ok").unwrap().get("desk"), Some(&Json::Null));
    let desk =
        parse(br#"{"url":"http://127.0.0.1:9","pk":"ab","asset":"cd","amount":5,"max_batch":64}"#)
            .unwrap();
    let (w, ..) = witness_with("gate-e", Some(desk.clone()));
    let addr = serve(w, Some("adm"), None, None).await;
    let (_, info) = http(addr, "GET", "/v0/info", None, "").await;
    assert_eq!(info.get("ok").unwrap().get("desk"), Some(&desk));
}
