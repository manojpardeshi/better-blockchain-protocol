//! Admission control for a witness on the open network (docs/WIRE.md "Admission control"),
//! the same rules and defaults as `sigil/ratelimit.py`.
//!
//! * A **token bucket per client** ([`RateLimiter`]): `rate` requests per second, bursts of up
//!   to `burst`. The client is its IPv4 address or its IPv6 /64 ([`client_key`]). A request over
//!   the limit is answered HTTP 429 `rejected` before the witness sees it, so a refusal can only
//!   cost liveness, never safety (declining to vote is abstention, SPEC §5).
//! * **Connection caps** ([`ConnectionLimiter`]): at most [`MAX_CONNECTIONS`] open connections in
//!   all and [`MAX_CLIENT_CONNECTIONS`] per client (with a rate limit), and a connection that
//!   waits on its client for [`IDLE_TIMEOUT`] is closed.
//!
//! A witness listening on loopback has no rate limit unless asked for one (`--rate-limit`);
//! `--rate-limit 0` turns it off anywhere. `tests/vectors.rs` replays the reference's verdicts.

use std::collections::{BTreeMap, HashMap};
use std::net::IpAddr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// Requests per second per client.
pub const DEFAULT_RATE: f64 = 20.0;
/// Tokens a client may save up.
pub const DEFAULT_BURST: u32 = 100;
/// Unstamped seal requests (SPEC §5.1 step 4b) per second per client at a stamped witness.
pub const STAMPLESS_CLIENT_RATE: f64 = 0.5;
pub const STAMPLESS_CLIENT_BURST: u32 = 8;
/// Buckets kept; the least recently seen is forgotten first.
pub const MAX_CLIENTS: usize = 65_536;
/// Open connections in all.
pub const MAX_CONNECTIONS: usize = 256;
/// Open connections per client (with a rate limit).
pub const MAX_CLIENT_CONNECTIONS: usize = 16;
/// How long a connection may wait for its client.
pub const IDLE_TIMEOUT: Duration = Duration::from_secs(30);

/// The client a request is counted against: an IPv4 address (also when IPv4-mapped) or an
/// IPv6 /64, written `"<network>/64"`.
pub fn client_key(ip: IpAddr) -> String {
    match ip {
        IpAddr::V4(v4) => v4.to_string(),
        IpAddr::V6(v6) => match v6.to_ipv4_mapped() {
            Some(v4) => v4.to_string(),
            None => format!(
                "{}/64",
                std::net::Ipv6Addr::from(u128::from(v6) >> 64 << 64)
            ),
        },
    }
}

/// [`client_key`] of a textual address; anything that is not an IP address is its own key.
pub fn client_key_str(host: &str) -> String {
    host.parse::<IpAddr>()
        .map(client_key)
        .unwrap_or_else(|_| host.to_string())
}

/// Does a listen address only accept connections from this machine?
pub fn is_loopback(host: &str) -> bool {
    host == "localhost" || host.parse::<IpAddr>().is_ok_and(|ip| ip.is_loopback())
}

/// Entries of `X-Forwarded-For` read; a longer chain is not trusted at all.
pub const MAX_FORWARDED: usize = 32;

/// An IP address from `text` (an IPv6 one may be bracketed); IPv4-mapped IPv6 becomes IPv4.
fn parse_ip(text: &str) -> Option<IpAddr> {
    let text = text.trim();
    let text = text
        .strip_prefix('[')
        .and_then(|t| t.strip_suffix(']'))
        .unwrap_or(text);
    let ip: IpAddr = text.parse().ok()?;
    Some(match ip {
        IpAddr::V6(v6) => v6.to_ipv4_mapped().map(IpAddr::V4).unwrap_or(ip),
        v4 => v4,
    })
}

/// Reverse proxies whose `X-Forwarded-For` the daemon believes (`--trusted-proxy CIDR`), exactly
/// `sigil.ratelimit.TrustedProxies`: the header is read only when the connection's peer is inside a
/// listed network, from the right, skipping trusted proxies; the first address outside them is the
/// client. An absent, over-long or unparseable header is not guessed at: the client is the proxy.
/// A network of every address (`/0`) is refused.
#[derive(Debug, Default, Clone)]
pub struct TrustedProxies {
    nets: Vec<(IpAddr, u8)>,
}

impl TrustedProxies {
    pub fn new<S: AsRef<str>>(cidrs: &[S]) -> Result<TrustedProxies, String> {
        let mut nets = vec![];
        for c in cidrs {
            let c = c.as_ref();
            let bad = |why: &str| format!("--trusted-proxy {c:?}: {why}");
            let (addr, len) = c
                .split_once('/')
                .ok_or_else(|| bad("expected an IP network such as 10.0.0.0/8"))?;
            let ip: IpAddr = addr.parse().map_err(|_| bad("not an IP address"))?;
            let max = if ip.is_ipv4() { 32 } else { 128 };
            let len: u8 = len
                .parse()
                .ok()
                .filter(|l| *l <= max)
                .ok_or_else(|| bad("bad prefix length"))?;
            if len == 0 {
                return Err(bad(
                    "a network of every address would let any client choose its identity",
                ));
            }
            if mask(ip, len) != ip {
                return Err(bad("host bits set"));
            }
            nets.push((ip, len));
        }
        Ok(TrustedProxies { nets })
    }

    pub fn is_empty(&self) -> bool {
        self.nets.is_empty()
    }

    fn trusted(&self, ip: IpAddr) -> bool {
        self.nets
            .iter()
            .any(|(net, len)| net.is_ipv4() == ip.is_ipv4() && mask(ip, *len) == *net)
    }

    /// Is `ip` (as the socket reports it, IPv4-mapped IPv6 counting as IPv4) a trusted proxy?
    pub fn is_proxy(&self, ip: IpAddr) -> bool {
        let ip = parse_ip(&ip.to_string()).unwrap_or(ip);
        self.trusted(ip)
    }

    /// The host a request from `peer` is counted against, given its `X-Forwarded-For` values.
    pub fn client(&self, peer: IpAddr, forwarded: &[&str]) -> IpAddr {
        let peer_ip = parse_ip(&peer.to_string()).unwrap_or(peer);
        if !self.trusted(peer_ip) {
            return peer;
        }
        let entries: Vec<&str> = forwarded.iter().flat_map(|v| v.split(',')).collect();
        if entries.is_empty() || entries.len() > MAX_FORWARDED {
            return peer;
        }
        for entry in entries.iter().rev() {
            let Some(hop) = parse_ip(entry) else {
                return peer;
            };
            if !self.trusted(hop) {
                return hop;
            }
        }
        peer
    }
}

fn mask(ip: IpAddr, len: u8) -> IpAddr {
    match ip {
        IpAddr::V4(v4) => {
            let m = if len == 0 {
                0
            } else {
                u32::MAX << (32 - len as u32)
            };
            IpAddr::V4((u32::from(v4) & m).into())
        }
        IpAddr::V6(v6) => {
            let m = if len == 0 {
                0
            } else {
                u128::MAX << (128 - len as u32)
            };
            IpAddr::V6((u128::from(v6) & m).into())
        }
    }
}

struct Bucket {
    tokens: f64,
    last: f64,
    seen: u64,
}

#[derive(Default)]
struct Buckets {
    by_key: HashMap<String, Bucket>,
    /// `seen` stamp -> key, oldest first (the reference's `OrderedDict` order).
    order: BTreeMap<u64, String>,
    tick: u64,
}

/// A token bucket per client key. Forgetting a bucket gives that client a full one, so evicting
/// the least recently seen when [`MAX_CLIENTS`] are tracked can only favour the evicted client.
pub struct RateLimiter {
    rate: f64,
    burst: f64,
    max_clients: usize,
    start: Instant,
    inner: Mutex<Buckets>,
    proxies: TrustedProxies,
}

impl RateLimiter {
    pub fn new(rate: f64, burst: u32) -> Result<RateLimiter, String> {
        RateLimiter::with_max_clients(rate, burst, MAX_CLIENTS)
    }

    pub fn with_max_clients(
        rate: f64,
        burst: u32,
        max_clients: usize,
    ) -> Result<RateLimiter, String> {
        if rate.is_nan() || rate <= 0.0 || burst < 1 {
            return Err("rate must be positive and burst at least 1".into());
        }
        Ok(RateLimiter {
            rate,
            burst: burst as f64,
            max_clients,
            start: Instant::now(),
            inner: Mutex::default(),
            proxies: TrustedProxies::default(),
        })
    }

    /// Believe `X-Forwarded-For` from these proxies when naming a request's client ([`RateLimiter::key_for`]).
    pub fn with_proxies(mut self, proxies: TrustedProxies) -> RateLimiter {
        self.proxies = proxies;
        self
    }

    /// The key a request from `peer` carrying these `X-Forwarded-For` values is counted against.
    pub fn key_for(&self, peer: IpAddr, forwarded: &[&str]) -> String {
        client_key(self.proxies.client(peer, forwarded))
    }

    /// Take one token for `key` now. Returns 0 if admitted, else the seconds to wait.
    pub fn admit(&self, key: &str) -> u64 {
        self.admit_at(key, self.start.elapsed().as_secs_f64())
    }

    /// [`RateLimiter::admit`] at clock reading `now` (seconds), as `RateLimiter.admit(key, now)`.
    pub fn admit_at(&self, key: &str, now: f64) -> u64 {
        self.take(key, now, 0)
    }

    /// Take one token for `key` now, only if that leaves at least `keep` of them (for callers
    /// that keep fewer), as `RateLimiter.admit(key, keep=keep)`.
    pub fn admit_keeping(&self, key: &str, keep: u32) -> u64 {
        self.take(key, self.start.elapsed().as_secs_f64(), keep)
    }

    fn take(&self, key: &str, now: f64, keep: u32) -> u64 {
        let need = 1.0 + f64::from(keep);
        let mut b = self.inner.lock().expect("rate limiter lock");
        b.tick += 1;
        let tick = b.tick;
        let (mut tokens, last) = match b.by_key.remove(key) {
            Some(old) => {
                b.order.remove(&old.seen);
                (old.tokens, old.last)
            }
            None => (self.burst, now),
        };
        tokens = self.burst.min(tokens + (now - last).max(0.0) * self.rate);
        let mut wait = 0;
        if tokens >= need {
            tokens -= 1.0;
        } else {
            wait = (((need - tokens) / self.rate).ceil() as u64).max(1);
        }
        b.by_key.insert(
            key.to_string(),
            Bucket {
                tokens,
                last: now,
                seen: tick,
            },
        );
        b.order.insert(tick, key.to_string());
        while b.by_key.len() > self.max_clients {
            let Some((_, oldest)) = b.order.pop_first() else {
                break;
            };
            b.by_key.remove(&oldest);
        }
        wait
    }

    /// Give back a token `admit` took for `key`, for a request that turned out not to count.
    pub fn refund(&self, key: &str) {
        let mut b = self.inner.lock().expect("rate limiter lock");
        let burst = self.burst;
        if let Some(bucket) = b.by_key.get_mut(key) {
            bucket.tokens = burst.min(bucket.tokens + 1.0);
        }
    }

    /// How many clients are tracked.
    pub fn len(&self) -> usize {
        self.inner.lock().expect("rate limiter lock").by_key.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Counts open connections, in all and per client. A connection whose reply is on its way out
/// ([`ConnectionGuard::answered`]) no longer counts against its client's cap, so that the client's
/// next call, on a new connection, is not refused while the old one closes; at most `per_client`
/// of those are set aside per client, and all of them count against the total until dropped.
pub struct ConnectionLimiter {
    total: usize,
    per_client: Option<usize>,
    open: Mutex<Counts>,
}

#[derive(Default)]
struct Counts {
    all: usize,
    open: HashMap<String, usize>,
    draining: HashMap<String, usize>,
}

fn drop_one(counts: &mut HashMap<String, usize>, key: &str) {
    if let Some(n) = counts.get_mut(key) {
        *n -= 1;
        if *n == 0 {
            counts.remove(key);
        }
    }
}

impl ConnectionLimiter {
    /// [`ConnectionLimiter::acquire`] for a connection from a trusted proxy: all its clients share
    /// its address, so the per-client cap is skipped (never the total).
    pub fn acquire_proxy(self: &Arc<Self>, key: &str) -> Option<ConnectionGuard> {
        let mut o = self.open.lock().expect("connection lock");
        if o.all >= self.total {
            return None;
        }
        o.all += 1;
        *o.open.entry(key.to_string()).or_insert(0) += 1;
        Some(ConnectionGuard {
            limiter: self.clone(),
            key: key.to_string(),
            answered: AtomicBool::new(false),
        })
    }
}

/// Holds one connection slot; the slot is released when it is dropped.
pub struct ConnectionGuard {
    limiter: Arc<ConnectionLimiter>,
    key: String,
    answered: AtomicBool,
}

impl ConnectionGuard {
    /// A reply is about to be written on this connection ([`ConnectionLimiter`]).
    pub fn answered(&self) {
        let mut o = self.limiter.open.lock().expect("connection lock");
        let aside = o.draining.get(&self.key).copied().unwrap_or(0);
        if self.answered.load(Ordering::Relaxed)
            || self.limiter.per_client.is_some_and(|p| aside >= p)
        {
            return;
        }
        self.answered.store(true, Ordering::Relaxed);
        o.draining.insert(self.key.clone(), aside + 1);
        drop_one(&mut o.open, &self.key);
    }
}

impl Drop for ConnectionGuard {
    fn drop(&mut self) {
        let mut o = self.limiter.open.lock().expect("connection lock");
        o.all -= 1;
        if self.answered.load(Ordering::Relaxed) {
            drop_one(&mut o.draining, &self.key);
        } else {
            drop_one(&mut o.open, &self.key);
        }
    }
}

impl ConnectionLimiter {
    pub fn new(total: usize, per_client: Option<usize>) -> Arc<ConnectionLimiter> {
        Arc::new(ConnectionLimiter {
            total,
            per_client,
            open: Mutex::default(),
        })
    }

    /// A slot for a connection from `key`, or `None` if a cap is reached.
    pub fn acquire(self: &Arc<Self>, key: &str) -> Option<ConnectionGuard> {
        let mut o = self.open.lock().expect("connection lock");
        let mine = o.open.get(key).copied().unwrap_or(0);
        if o.all >= self.total || self.per_client.is_some_and(|p| mine >= p) {
            return None;
        }
        o.all += 1;
        o.open.insert(key.to_string(), mine + 1);
        Some(ConnectionGuard {
            limiter: self.clone(),
            key: key.to_string(),
            answered: AtomicBool::new(false),
        })
    }

    /// Open connections now.
    pub fn open(&self) -> usize {
        self.open.lock().expect("connection lock").all
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bucket_refills_and_evicts_least_recent() {
        let r = RateLimiter::with_max_clients(2.0, 3, 2).unwrap();
        assert_eq!(
            [
                r.admit_at("a", 0.0),
                r.admit_at("a", 0.0),
                r.admit_at("a", 0.0)
            ],
            [0, 0, 0]
        );
        assert_eq!(r.admit_at("a", 0.0), 1);
        assert_eq!(r.admit_at("a", 0.5), 0); // one token back after 0.5 s at 2/s
        r.admit_at("b", 1.0);
        r.admit_at("c", 1.0); // evicts a (least recently seen)
        assert_eq!(r.len(), 2);
        assert_eq!(r.admit_at("a", 1.0), 0);
        assert!(RateLimiter::new(0.0, 1).is_err() && RateLimiter::new(1.0, 0).is_err());
    }

    #[test]
    fn an_answered_connection_leaves_its_clients_cap() {
        let c = ConnectionLimiter::new(5, Some(2));
        let old = [c.acquire("a").unwrap(), c.acquire("a").unwrap()];
        old.iter().for_each(ConnectionGuard::answered);
        old[0].answered(); // once only
        let new = [c.acquire("a").unwrap(), c.acquire("a").unwrap()];
        new[0].answered(); // no more than the cap set aside
        assert!(c.acquire("a").is_none());
        let _b = c.acquire("b").unwrap();
        assert!(c.acquire("c").is_none()); // the total still counts every one
        drop(old);
        assert_eq!(c.open(), 3);
        assert!(c.acquire("c").is_some());
    }

    #[test]
    fn keys_and_loopback() {
        assert_eq!(client_key_str("10.1.2.3"), "10.1.2.3");
        assert_eq!(client_key_str("::ffff:10.1.2.3"), "10.1.2.3");
        assert_eq!(client_key_str("2001:db8:1:2:3:4:5:6"), "2001:db8:1:2::/64");
        assert_eq!(client_key_str("example"), "example");
        assert!(
            is_loopback("127.0.0.1")
                && is_loopback("::1")
                && is_loopback("localhost")
                && is_loopback("127.9.9.9")
        );
        assert!(
            !is_loopback("0.0.0.0")
                && !is_loopback("::")
                && !is_loopback("10.0.0.1")
                && !is_loopback("host")
        );
    }

    #[test]
    fn trusted_proxies_name_the_client_from_the_right() {
        let p = TrustedProxies::new(&["10.0.0.0/8", "fd00::/8"]).unwrap();
        let ip = |s: &str| -> IpAddr { s.parse().unwrap() };
        // from an untrusted peer the header is ignored, however it is written
        assert_eq!(p.client(ip("203.0.113.9"), &["1.2.3.4"]), ip("203.0.113.9"));
        // from a trusted peer: the rightmost entry outside the trusted networks
        assert_eq!(
            p.client(ip("10.0.0.5"), &["198.51.100.7"]),
            ip("198.51.100.7")
        );
        assert_eq!(
            p.client(ip("10.0.0.5"), &["6.6.6.6, 198.51.100.7, 10.1.1.1"]),
            ip("198.51.100.7")
        );
        assert_eq!(
            p.client(ip("10.0.0.5"), &["6.6.6.6", "198.51.100.7"]),
            ip("198.51.100.7")
        );
        assert_eq!(
            p.client(ip("::ffff:10.0.0.5"), &["[2001:db8::1]"]),
            ip("2001:db8::1")
        );
        // absent, malformed, over-long or all-trusted: the proxy itself
        assert_eq!(p.client(ip("10.0.0.5"), &[]), ip("10.0.0.5"));
        assert_eq!(p.client(ip("10.0.0.5"), &["unknown"]), ip("10.0.0.5"));
        assert_eq!(
            p.client(ip("10.0.0.5"), &["1.2.3.4, garbage"]),
            ip("10.0.0.5")
        );
        assert_eq!(p.client(ip("10.0.0.5"), &["10.2.2.2"]), ip("10.0.0.5"));
        assert_eq!(
            p.client(ip("10.0.0.5"), &[&vec!["1.1.1.1"; 33].join(",")]),
            ip("10.0.0.5")
        );
        assert!(
            p.is_proxy(ip("10.9.9.9")) && p.is_proxy(ip("fd12::1")) && !p.is_proxy(ip("11.0.0.1"))
        );
        for bad in [
            "0.0.0.0/0",
            "::/0",
            "10.0.0.1/8",
            "10.0.0.0/33",
            "10.0.0.0",
            "nope/8",
            "10.0.0.0/x",
        ] {
            assert!(TrustedProxies::new(&[bad]).is_err(), "{bad}");
        }
    }

    #[test]
    fn connection_caps() {
        let c = ConnectionLimiter::new(3, Some(2));
        let a1 = c.acquire("a").unwrap();
        let _a2 = c.acquire("a").unwrap();
        assert!(c.acquire("a").is_none());
        let _b = c.acquire("b").unwrap();
        assert!(c.acquire("c").is_none());
        drop(a1);
        assert_eq!(c.open(), 2);
        assert!(c.acquire("a").is_some());
    }
}
