//! The real axum router, as the daemon serves it: raw method, path, `Authorization` header and
//! body through `router_with_tokens` with and without `gate_operator_calls` (public and admin
//! listener), checked against the access rules of docs/WIRE.md "Transport security":
//!
//! * a percent-encoded path is never an operator call: every POST whose path contains `%` is 404;
//! * the public listener answers every operator call 403, with any token (or none);
//! * an operator call is only ever answered 200 with the admin token, or with the stamp token
//!   for `sell_stamp`; with no valid token it is 403, and the stamp token opens nothing else;
//! * the admin listener serves only the operator calls and `GET /v0/info` (all else 404);
//! * a 200 body is a JSON object with an `ok` member; nothing panics or hangs.
//!
//! Input: one config byte, then requests separated by 0xff (at most 6). A request is a method
//! byte, a path selector byte, an encoding mask byte, an auth selector byte (each taken
//! modulo 128), then the body.
#![no_main]
use std::sync::{Arc, OnceLock};

use axum::body::{to_bytes, Body};
use axum::http::{header, HeaderValue, Method, Request};
use axum::Router;
use libfuzzer_sys::fuzz_target;
use sigil_witness::crypto::KeyPair;
use sigil_witness::json::{parse, Json};
use sigil_witness::ratelimit::RateLimiter;
use sigil_witness::server::{self, Listener, ADMIN_METHODS, SCOPED_METHODS};
use sigil_witness::stamps::StampKey;
use sigil_witness::store::Store;
use sigil_witness::testkit::genesis;
use sigil_witness::witness::{system_clock, Witness};
use tower_service::Service;

const ADMIN: &str = "adm";
const STAMP: &str = "stp";

struct Fx {
    rt: tokio::runtime::Runtime,
    /// (router, listener it is gated to, whether an admin token is configured)
    routers: Vec<(Router, Option<Listener>, bool)>,
    limited: Router,
}

static FX: OnceLock<Fx> = OnceLock::new();

fn fx() -> &'static Fx {
    FX.get_or_init(|| {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let keys: Vec<KeyPair> = (0..1)
            .map(|i| KeyPair::from_py_seed(format!("fz{i}").as_bytes()))
            .collect();
        let (cid, regj) = genesis("fz", &keys.iter().collect::<Vec<_>>());
        let reg = sigil_witness::charter::Registry::from_json(&regj).unwrap();
        let w = Witness::open(
            KeyPair::from_py_seed(b"fz0"),
            reg,
            &cid,
            Store::memory(),
            Default::default(),
            system_clock(),
        )
        .unwrap()
        .with_stamps(StampKey::generate(512));
        let w = Arc::new(w);
        // A small bonds document, so `GET /v0/bonds` serves a file (its parsing is the `bonds_body` target's).
        let dir = std::env::temp_dir().join(format!("sigil-fuzz-router-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let bonds = dir.join("bonds.json");
        std::fs::write(&bonds, b"{\"version\":0,\"bonds\":[]}\n").unwrap();
        let bonds = bonds.to_str().unwrap().to_string();
        let both = || {
            server::router_with_bonds(
                w.clone(),
                Some(ADMIN.into()),
                Some(STAMP.into()),
                None,
                Some(bonds.clone()),
            )
        };
        let gate = |l| server::gate_operator_calls(both(), l, &ADMIN_METHODS);
        let routers = vec![
            (both(), None, true),
            (gate(Listener::Public), Some(Listener::Public), true),
            (gate(Listener::Admin), Some(Listener::Admin), true),
            // no admin token at all, only the stamp token
            (
                server::router_with_tokens(w.clone(), None, Some(STAMP.into()), None),
                None,
                false,
            ),
            (
                server::gate_operator_calls(
                    server::router_with_tokens(w.clone(), None, Some(STAMP.into()), None),
                    Listener::Admin,
                    &ADMIN_METHODS,
                ),
                Some(Listener::Admin),
                false,
            ),
        ];
        let limiter = Arc::new(RateLimiter::new(1.0, 3).unwrap());
        let limited = server::router_with_tokens(
            w.clone(),
            Some(ADMIN.into()),
            Some(STAMP.into()),
            Some(limiter),
        );
        Fx {
            rt,
            routers,
            limited,
        }
    })
}

const BASES: [&str; 18] = [
    "/v0/info",
    "/v0/charters",
    "/v0/charters/abc",
    "/v0/proofs",
    "/v0/bonds",
    "/v0/spend",
    "/v0/status",
    "/v0/gossip",
    "/v0/sell_stamp",
    "/v0/settled",
    "/v0/freeze",
    "/v0/adopt",
    "/v0/heartbeat",
    "/v0/nonesuch",
    "/v0/handover_begin",
    "/v0/handover_page",
    "/v0/handover_commit",
    "/v0/snapshot_page",
];

const SUFFIXES: [&str; 6] = ["", "/", "%2f", "?x=1", "?m=%73", "/.."];

fn build_path(sel: u8, mask: u8, suffix: u8) -> String {
    let base = BASES[sel as usize % BASES.len()];
    let (head, tail) = base.split_at(4); // "/v0/"
    let mut out = String::from(head);
    for (i, c) in tail.chars().enumerate() {
        if i < 7 && mask & (1 << i) != 0 {
            out.push_str(&format!("%{:02x}", c as u32));
        } else {
            out.push(c);
        }
    }
    out.push_str(SUFFIXES[suffix as usize % SUFFIXES.len()]);
    out
}

fn auth_value(sel: u8) -> Option<&'static str> {
    [
        None,
        Some("Bearer adm"),
        Some("Bearer stp"),
        Some("Bearer adm2"),
        Some("bearer adm"),
        Some("adm"),
        Some("Bearer "),
    ][sel as usize % 7]
}

fn body_for(raw: &[u8]) -> Vec<u8> {
    // A leading 0x01 byte asks for a well-formed `sell_stamp` body, so the gate is also checked
    // on the path where the call goes through to the stamp key.
    match raw.split_first() {
        Some((1, rest)) => {
            let hex: String = rest.iter().take(8).map(|b| format!("{b:02x}")).collect();
            format!("{{\"blinded\":\"{hex}\"}}").into_bytes()
        }
        _ => raw.to_vec(),
    }
}

fuzz_target!(|data: &[u8]| {
    let fx = fx();
    let Some((&cfg, rest)) = data.split_first() else {
        return;
    };
    for msg in rest.split(|b| *b == 0xff).take(6) {
        if msg.len() < 4 {
            continue;
        }
        let (method_b, sel, mask, auth_b, body) = (
            msg[0] & 0x7f,
            msg[1] & 0x7f,
            msg[2] & 0x7f,
            msg[3] & 0x7f,
            &msg[4..],
        );
        if cfg!(feature = "skip_known_bugs")
            && sigil_witness_proofs::fuzzgen::hits_known_parser_panic(body)
        {
            continue;
        }
        let method = [
            Method::GET,
            Method::POST,
            Method::POST,
            Method::POST,
            Method::PUT,
            Method::HEAD,
        ][method_b as usize % 6]
            .clone();
        let uri = build_path(sel, mask, mask.rotate_left(3) ^ sel);
        let auth = auth_value(auth_b);
        let mut rb = Request::builder().method(method.clone()).uri(&uri);
        if let Some(a) = auth {
            rb = rb.header(header::AUTHORIZATION, HeaderValue::from_static(a));
        }
        let Ok(req) = rb.body(Body::from(body_for(body))) else {
            continue;
        };
        let path = req.uri().path().to_string();

        // The router with a rate limit only has to survive.
        if cfg & 0x80 != 0 {
            let _ = send(&fx.rt, &fx.limited, clone_req(&req, body));
            continue;
        }

        let (router, gate, has_admin) = &fx.routers[cfg as usize % fx.routers.len()];
        let (code, reply) = send(&fx.rt, router, req);
        assert!((100..600).contains(&code));

        let is_post = method == Method::POST;
        let named = path
            .strip_prefix("/v0/")
            .filter(|m| ADMIN_METHODS.contains(m));
        let operator = is_post && named.is_some();
        if is_post && path.contains('%') {
            assert_eq!(code, 404, "POST {uri} was not an unknown path");
        }
        if operator {
            let m = named.unwrap();
            let valid = auth == Some("Bearer adm") && *has_admin
                || auth == Some("Bearer stp") && SCOPED_METHODS.contains(&m);
            match gate {
                Some(Listener::Public) => {
                    assert_eq!(code, 403, "operator call {uri} on the public listener")
                }
                _ if !valid => assert_eq!(code, 403, "POST {uri} with {auth:?} was not refused"),
                _ => {}
            }
            if code == 200 {
                assert!(valid, "POST {uri} with {auth:?} answered 200");
            }
        } else if matches!(gate, Some(Listener::Admin))
            && !(method == Method::GET && path == "/v0/info")
        {
            assert_eq!(code, 404, "{method} {uri} served on the admin listener");
        }
        if code == 200 && method != Method::HEAD {
            let v = parse(&reply).expect("a 200 body is JSON");
            assert!(
                matches!(v, Json::Obj(_)) && v.get("ok").is_some(),
                "200 without ok: {}",
                String::from_utf8_lossy(&reply)
            );
        }
    }
});

fn clone_req(r: &Request<Body>, body: &[u8]) -> Request<Body> {
    let mut b = Request::builder()
        .method(r.method().clone())
        .uri(r.uri().clone());
    if let Some(a) = r.headers().get(header::AUTHORIZATION) {
        b = b.header(header::AUTHORIZATION, a.clone());
    }
    b.body(Body::from(body_for(body))).unwrap()
}

fn send(
    rt: &tokio::runtime::Runtime,
    router: &Router,
    req: Request<Body>,
) -> (u16, axum::body::Bytes) {
    let mut r = router.clone();
    rt.block_on(async {
        std::future::poll_fn(|cx| Service::<Request<Body>>::poll_ready(&mut r, cx))
            .await
            .unwrap();
        let resp = r.call(req).await.unwrap();
        let code = resp.status().as_u16();
        let bytes = to_bytes(resp.into_body(), 1 << 22).await.unwrap();
        (code, bytes)
    })
}
