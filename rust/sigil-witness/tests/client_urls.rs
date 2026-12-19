//! What the standby prober does with hostile URLs and replies (the Rust counterpart of
//! `tests/redteam/test_transport_redteam.py`): it never follows a redirect, never reads a proxy from
//! the environment, and refuses every URL spelling on which parsers disagree about the host.

use std::io::{Read, Write};
use std::net::TcpListener;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use sigil_witness::client::post;
use sigil_witness::json::Json;
use sigil_witness::probe_url::validate_probe_url;

/// A listener answering every connection with `reply`, counting them.
fn listener(reply: String) -> (String, Arc<AtomicUsize>) {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", l.local_addr().unwrap());
    let count = Arc::new(AtomicUsize::new(0));
    let c = count.clone();
    std::thread::spawn(move || {
        for s in l.incoming() {
            let Ok(mut s) = s else { break };
            c.fetch_add(1, Ordering::SeqCst);
            let _ = s.set_read_timeout(Some(Duration::from_secs(1)));
            let mut buf = [0u8; 4096];
            let _ = s.read(&mut buf);
            let _ = s.write_all(reply.as_bytes());
        }
    });
    (url, count)
}

#[test]
fn a_redirect_is_not_followed_and_no_alt_svc_is_honoured() {
    let (evil, evil_count) =
        listener("HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n{\"ok\": 1}".into());
    for status in [301, 302, 303, 307, 308] {
        for location in [
            format!("{evil}/v0/heartbeat"),
            "file:///etc/passwd".to_string(),
            "//evil/".to_string(),
        ] {
            let reply = format!(
                "HTTP/1.1 {status} Found\r\nLocation: {location}\r\nAlt-Svc: h2=\"{}\"\r\nContent-Length: 0\r\n\r\n",
                evil.trim_start_matches("http://")
            );
            let (member, _) = listener(reply);
            let err = post(&member, "heartbeat", &Json::Null, Duration::from_secs(2)).unwrap_err();
            assert!(err.contains(&format!("HTTP {status}")), "{err}");
        }
    }
    assert_eq!(
        evil_count.load(Ordering::SeqCst),
        0,
        "a redirect target was contacted"
    );
}

#[test]
fn the_environments_proxies_are_not_used() {
    let (proxy, proxy_count) =
        listener("HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n{\"ok\": 1}".into());
    let (member, member_count) =
        listener("HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n".into());
    for key in [
        "HTTP_PROXY",
        "http_proxy",
        "HTTPS_PROXY",
        "https_proxy",
        "ALL_PROXY",
        "all_proxy",
    ] {
        // SAFETY: this test binary runs this test alone with respect to the environment.
        unsafe { std::env::set_var(key, &proxy) };
    }
    let out = post(&member, "heartbeat", &Json::Null, Duration::from_secs(2));
    assert!(out.is_err(), "{out:?}");
    assert_eq!(
        proxy_count.load(Ordering::SeqCst),
        0,
        "a request went to the environment's proxy"
    );
    assert_eq!(member_count.load(Ordering::SeqCst), 1);
}

#[test]
fn urls_on_which_parsers_disagree_are_refused_by_the_probe_validator() {
    for url in [
        "http://good.example@evil.example:80",
        "http://user:pw@127.0.0.1:80",
        "https://good.example:443@evil.example:443",
        "http://127.0.0.1:80\\@evil.example",
        "http://good.example\\.evil.example:80",
        "http://[fe80::1%25eth0]:80",
        "http://[fe80::1%eth0]:80",
        "http://127.0.0.1:0",
        "http://127.0.0.1:65536",
        "http://127.0.0.1:99999",
        "http://127.0.0.1:-1",
        "http://127.0.0.1:80abc",
        "http://127.0.0.1:",
        "http://127.0.0.1:80?x=@evil.example",
        "http://127.0.0.1:80#@evil.example",
        " http://127.0.0.1:80",
        "http://127.0.0.1:80 ",
        "http://127.0.0.1:80\n",
        "http://good.example\t.evil.example:80",
        "http://good.example\0.evil.example:80",
        "http://good.example\x7f:80",
        "http://good .example:80",
        "ftp://127.0.0.1:80",
        "file:///etc/passwd",
        "//127.0.0.1:80",
        "127.0.0.1:80",
        "http://",
        "https:///v0",
        "",
        "http://[::1:80",
        "http://::1:80",
        "http://127.0.0.1:80/../../x",
        "http://127.0.0.1:80/%2e%2e/",
        "https://b\u{fc}cher.example:80",
        "http://good.example..:80",
        "http://127.0.0.1.:80",
    ] {
        assert!(validate_probe_url(url).is_err(), "{url:?} was accepted");
    }
}
