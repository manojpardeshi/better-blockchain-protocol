//! Operator calls cannot be reached by spelling the path differently (docs/AI_THREAT_MODEL.md, TLS-1):
//! a percent-encoded method (`/v0/%73ettled`) used to be decoded for the handler after the listener
//! gate had read it raw, so the admin token (or the stamp token, for `sell_stamp`) opened an operator
//! call on the public listener even with an admin listener configured.

use std::sync::Arc;

use sigil_witness::crypto::KeyPair;
use sigil_witness::server::{self, Listener};
use sigil_witness::store::Store;
use sigil_witness::testkit::genesis;
use sigil_witness::witness::{system_clock, Witness};

async fn status(addr: std::net::SocketAddr, method: &str, path: &str, auth: &str) -> u16 {
    use tokio::io::{AsyncReadExt, AsyncWriteExt};
    let mut s = tokio::net::TcpStream::connect(addr).await.unwrap();
    let req = format!(
        "{method} {path} HTTP/1.1\r\nHost: t\r\nConnection: close\r\nContent-Type: application/json\r\nAuthorization: {auth}\r\nContent-Length: 2\r\n\r\n{{}}"
    );
    s.write_all(req.as_bytes()).await.unwrap();
    let mut out = Vec::new();
    s.read_to_end(&mut out).await.unwrap();
    String::from_utf8(out).unwrap()[9..12].parse().unwrap()
}

fn witness() -> Arc<Witness> {
    let keys: Vec<KeyPair> = (0..1)
        .map(|i| KeyPair::from_py_seed(format!("lp{i}").as_bytes()))
        .collect();
    let (cid, regj) = genesis("lp", &keys.iter().collect::<Vec<_>>());
    let reg = sigil_witness::charter::Registry::from_json(&regj).unwrap();
    Arc::new(
        Witness::open(
            KeyPair::from_py_seed(b"lp0"),
            reg,
            &cid,
            Store::memory(),
            Default::default(),
            system_clock(),
        )
        .unwrap(),
    )
}

async fn serve(app: axum::Router) -> std::net::SocketAddr {
    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    tokio::spawn(server::serve(listener, app, None, std::future::pending()));
    addr
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_percent_encoded_method_is_an_unknown_path_not_an_operator_call() {
    let w = witness();
    let public = server::gate_operator_calls(
        server::router_with_tokens(w.clone(), Some("adm".into()), Some("stp".into()), None),
        Listener::Public,
        &server::ADMIN_METHODS,
    );
    let admin = server::gate_operator_calls(
        server::router_with_tokens(w.clone(), Some("adm".into()), Some("stp".into()), None),
        Listener::Admin,
        &server::ADMIN_METHODS,
    );
    let (public, admin) = (serve(public).await, serve(admin).await);
    for m in ["settled", "freeze", "adopt", "sell_stamp"] {
        let enc: String = m.bytes().map(|b| format!("%{b:02x}")).collect();
        for path in [
            format!("/v0/{enc}"),
            format!("/v0/%{:02x}{}", m.as_bytes()[0], &m[1..]),
            format!("/v0/{}%2f", m),
        ] {
            for tok in ["Bearer adm", "Bearer stp"] {
                for addr in [public, admin] {
                    let c = status(addr, "POST", &path, tok).await;
                    assert!(c != 200, "{path} with {tok} answered {c}");
                }
            }
        }
    }
    // The plain spelling still works where it should: on the admin listener, with the right token.
    assert_eq!(
        status(admin, "POST", "/v0/settled", "Bearer adm").await,
        200
    );
    assert_eq!(
        status(public, "POST", "/v0/settled", "Bearer adm").await,
        403
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn an_encoded_method_is_refused_without_an_admin_listener_too() {
    let w = witness();
    let addr = serve(server::router_with_tokens(
        w,
        Some("adm".into()),
        None,
        None,
    ))
    .await;
    assert_eq!(status(addr, "POST", "/v0/settled", "Bearer adm").await, 200);
    assert_eq!(
        status(addr, "POST", "/v0/%73ettled", "Bearer adm").await,
        404
    );
}
