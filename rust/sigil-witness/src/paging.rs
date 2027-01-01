//! A hand-over cut into pages (docs/WIRE.md "Hand-over in pages"), as `sigil/paging.py`.
//!
//! ADOPT and STANDBY take a hand-over as a list of snapshots and begin by taking their union. A
//! paged hand-over is that union cut into pages in sorted sigil order. The adopter stages the
//! pages and commits them as one ADOPT (or STANDBY) of `snapshots = pages`, so it ends with
//! exactly what one request holding the same evidence would give it, or with nothing.
//!
//! Pages are bound to one hand-over: the adopter is told first which pages there are (their
//! digests and total size, for one constellation, version and charter), takes no page that is not
//! one of them, and commits only when it holds every one.

use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::crypto::{digest, digest_canonical};
use crate::json::{obj, parse_with_depth, Json, MAX_DEPTH};
use crate::witness::Error;

pub const FEATURE: &str = "paged-handover";
/// What a sender aims at per page; a member answers a larger snapshot in pages.
pub const PAGE_BYTES: usize = 8 << 20;
/// The largest page an adopter takes (canonical bytes), and its request body.
pub const MAX_PAGE_BYTES: usize = 32 << 20;
pub const MAX_PAGE_BODY: usize = MAX_PAGE_BYTES + (64 << 10);
/// All pages of one hand-over together.
pub const MAX_HANDOVER_BYTES: u64 = 1 << 30;
pub const MAX_PAGES: usize = 4096;
/// A staged hand-over (or a snapshot held for paging) unused this long is dropped.
pub const STAGE_IDLE: Duration = Duration::from_secs(600);
/// ... and any, [`STAGE_IDLE`] plus its size at this rate after it was begun.
pub const STAGE_RATE: u64 = 64 << 10;
pub const METHODS: [&str; 4] = [
    "handover_begin",
    "handover_page",
    "handover_commit",
    "snapshot_page",
];

/// The body limit of a paging call, or `None` for any other method.
pub fn body_limit(method: &str) -> Option<usize> {
    match method {
        "handover_begin" | "snapshot_page" => Some(1 << 20),
        "handover_page" => Some(MAX_PAGE_BODY),
        _ => None,
    }
}

fn rejected<T>(msg: &str) -> Result<T, Error> {
    Err(Error::Rejected(msg.to_string()))
}

fn bad<T>(msg: &str) -> Result<T, Error> {
    Err(Error::BadRequest(msg.to_string()))
}

fn field<'a>(body: &'a Json, k: &str) -> Result<&'a Json, Error> {
    body.get(k)
        .ok_or_else(|| Error::BadRequest(format!("'{k}'")))
}

/// A 64-character hex string.
fn hash(v: &Json) -> Option<&str> {
    v.as_str().filter(|_| crate::charter::is_hash(v))
}

/// The digest of a page's canonical bytes (`encoding.digest("handover-page", page)`).
pub fn page_digest(data: &[u8]) -> String {
    digest_canonical("handover-page", data)
}

/// The name of one hand-over: what it is for and every page of it.
pub fn handover_id(cid: &str, version: i128, charter: &str, pages: &[String], size: u64) -> String {
    digest(
        "handover",
        &obj([
            ("constellation", Json::str(cid)),
            ("version", Json::Int(version)),
            ("charter", Json::str(charter)),
            ("pages", Json::Arr(pages.iter().map(Json::str).collect())),
            ("bytes", Json::Int(i128::from(size))),
        ]),
    )
}

// ------------------------------------------------------------------------------ the union

/// Per sigil, the entries kept and their canonical encodings.
pub type Union = BTreeMap<String, (Vec<Json>, HashSet<Vec<u8>>)>;

fn keep(union: &mut (Vec<Json>, HashSet<Vec<u8>>), entries: impl Iterator<Item = Json>) {
    for e in entries {
        if e.as_obj().is_some() && union.1.insert(e.canonical()) {
            union.0.push(e);
        }
    }
}

/// What ADOPT and STANDBY take their evidence from.
#[derive(Clone, Copy)]
pub enum Source<'a> {
    /// The snapshots of one request.
    Snapshots(&'a [Json]),
    /// The staged pages of a paged hand-over, as canonical bytes, in order.
    Pages(&'a [Arc<Vec<u8>>]),
}

impl Source<'_> {
    /// The union of the snapshots (`paging.union_groups`), given to `f` in groups: every sigil is
    /// in exactly one, with each distinct object entry once in the order first seen. One group
    /// for the snapshots of a request; about one per page of pages, so that only a page at a time
    /// is held parsed. Malformed parts (a snapshot that is not an object, a log that is not a
    /// list, an entry that is not an object) are skipped.
    pub fn for_each_group(&self, mut f: impl FnMut(Union)) -> Result<(), Error> {
        let mut union = Union::new();
        match self {
            Source::Snapshots(snapshots) => {
                for snap in snapshots.iter() {
                    let Some(m) = snap.as_obj() else { continue };
                    for (sigil, log) in m {
                        if let Some(log) = log.as_arr() {
                            keep(union.entry(sigil.clone()).or_default(), log.iter().cloned());
                        }
                    }
                }
            }
            Source::Pages(pages) => {
                let mut top: Option<String> = None;
                for data in pages.iter() {
                    let page = parse_with_depth(data, MAX_DEPTH + 16)
                        .map_err(|e| Error::BadRequest(e.to_string()))?;
                    let Some(m) = page.as_obj() else {
                        return bad("page must be an object");
                    };
                    let mut low = None;
                    let mut high = None;
                    for (sigil, _) in m {
                        low.get_or_insert_with(|| sigil.clone());
                        high = Some(sigil.clone());
                    }
                    let (Some(low), Some(high)) = (low, high) else {
                        continue;
                    };
                    // A sigil may continue on the next page, never come back later.
                    if top.as_ref().is_some_and(|t| low < *t) {
                        return bad("pages out of sigil order");
                    }
                    top = Some(high.clone());
                    for (sigil, log) in m {
                        if let Some(log) = log.as_arr() {
                            keep(union.entry(sigil.clone()).or_default(), log.iter().cloned());
                        }
                    }
                    let rest = union.split_off(&high);
                    f(std::mem::replace(&mut union, rest));
                }
            }
        }
        f(union);
        Ok(())
    }
}

// ------------------------------------------------------------------------------ cutting

/// Pages of `(sigil, canonical entries)` pairs given in sorted sigil order, as `paging.cut`: the
/// canonical bytes of snapshot objects of about `target` bytes. A page is longer than `target`
/// only if one entry is.
pub fn cut(logs: &[(String, Vec<Vec<u8>>)], target: usize) -> Vec<Vec<u8>> {
    fn close(page: &mut Vec<(Vec<u8>, Vec<&[u8]>)>, out: &mut Vec<Vec<u8>>) {
        let mut data = vec![b'{'];
        for (i, (key, entries)) in page.drain(..).enumerate() {
            if i > 0 {
                data.push(b',');
            }
            data.extend_from_slice(&key);
            data.extend_from_slice(b":[");
            data.extend_from_slice(&entries.join(&b','));
            data.push(b']');
        }
        data.push(b'}');
        out.push(data);
    }
    let mut out = Vec::new();
    let mut page: Vec<(Vec<u8>, Vec<&[u8]>)> = Vec::new();
    let mut size = 2;
    for (sigil, entries) in logs {
        let key = Json::str(sigil).canonical();
        let first = entries.first().map_or(0, |e| e.len() + 1);
        if !page.is_empty() && size + key.len() + 4 + first > target {
            close(&mut page, &mut out);
            size = 2;
        }
        size += key.len() + 4;
        page.push((key.clone(), Vec::new()));
        for e in entries {
            if page.last().is_some_and(|p| !p.1.is_empty()) && size + e.len() + 1 > target {
                close(&mut page, &mut out);
                page.push((key.clone(), Vec::new()));
                size = 2 + key.len() + 4;
            }
            if let Some(p) = page.last_mut() {
                p.1.push(e);
            }
            size += e.len() + 1;
        }
    }
    if !page.is_empty() {
        close(&mut page, &mut out);
    }
    out
}

// ------------------------------------------------------------------------------ holding

/// When something held between requests is dropped.
#[derive(Debug, Clone, Copy)]
pub struct Lease {
    used: Instant,
    end: Instant,
    idle: Duration,
}

impl Lease {
    pub fn new(now: Instant, idle: Duration, size: u64) -> Lease {
        Lease {
            used: now,
            end: now + idle + Duration::from_secs_f64(size as f64 / STAGE_RATE as f64),
            idle,
        }
    }

    pub fn expired(&self, now: Instant) -> bool {
        now.saturating_duration_since(self.used) > self.idle || now > self.end
    }

    pub fn touch(&mut self, now: Instant) {
        self.used = now;
    }

    pub fn idle(&self) -> Duration {
        self.idle
    }
}

/// The FREEZE or SUCCEED snapshot a member holds for paging: given out only while its state is
/// what it was when the pages were cut.
pub struct Capture {
    pub name: String,
    pub rev: u64,
    pub pages: Vec<Vec<u8>>,
    pub lease: Lease,
}

/// The answer of FREEZE or SUCCEED for a snapshot given as `(sigil, canonical entries)` in sorted
/// order: `None` if it fits one page (the caller answers it whole), else the pages are cut, held
/// in `slot`, and `{capture, pages}` names them.
pub fn hold(
    slot: &mut Option<Capture>,
    charter: &str,
    rev: u64,
    logs: &[(String, Vec<Vec<u8>>)],
    target: usize,
    now: Instant,
) -> Option<(String, usize)> {
    let size: usize = logs
        .iter()
        .flat_map(|(_, log)| log.iter().map(|e| e.len() + 1))
        .sum();
    if size <= target {
        return None;
    }
    let pages = cut(logs, target.max(size / (MAX_PAGES / 2)));
    let name = digest(
        "capture",
        &Json::Arr(vec![
            Json::str(charter),
            Json::Int(i128::from(rev)),
            Json::Int(pages.len() as i128),
        ]),
    );
    let total: u64 = pages.iter().map(|p| p.len() as u64).sum();
    let n = pages.len();
    *slot = Some(Capture {
        name: name.clone(),
        rev,
        pages,
        lease: Lease::new(now, STAGE_IDLE, total),
    });
    Some((name, n))
}

/// `snapshot_page`: page `index` of the capture `capture`, if the state is still at `rev`.
pub fn snapshot_page(
    slot: &mut Option<Capture>,
    body: &Json,
    rev: u64,
    now: Instant,
) -> Result<Json, Error> {
    let name = field(body, "capture")?;
    let index = field(body, "index")?;
    // Something stored since would not show on a page.
    if slot
        .as_ref()
        .is_some_and(|c| c.rev != rev || c.lease.expired(now))
    {
        *slot = None;
    }
    let Some(held) = slot
        .as_mut()
        .filter(|c| name.as_str() == Some(c.name.as_str()))
    else {
        return rejected("that snapshot is not held any more: ask for it again");
    };
    held.lease.touch(now);
    let i = match index {
        Json::Int(i) if *i >= 0 && (*i as u128) < held.pages.len() as u128 => *i as usize,
        _ => return bad("index must be the number of a page of the snapshot"),
    };
    let page = parse_with_depth(&held.pages[i], MAX_DEPTH + 16)
        .map_err(|e| Error::BadRequest(e.to_string()))?;
    Ok(obj([
        ("capture", Json::str(&held.name)),
        ("index", Json::Int(i as i128)),
        ("page", page),
    ]))
}

struct Held {
    name: String,
    cid: String,
    version: i128,
    digests: Vec<String>,
    bytes: u64,
    pages: BTreeMap<usize, Arc<Vec<u8>>>,
    staged: u64,
    lease: Lease,
}

/// The adopter's side: the one hand-over being staged. Held in memory only, so a restart forgets
/// it and the sender starts again; nothing of it is a record until the commit.
pub struct Staging {
    idle: Duration,
    held: Option<Held>,
}

impl Default for Staging {
    fn default() -> Self {
        Staging::new(STAGE_IDLE)
    }
}

impl Staging {
    pub fn new(idle: Duration) -> Staging {
        Staging { idle, held: None }
    }

    /// Drop what is past its lease; true if nothing is held.
    pub fn sweep(&mut self, now: Instant) -> bool {
        if self.held.as_ref().is_some_and(|h| h.lease.expired(now)) {
            self.held = None;
        }
        self.held.is_none()
    }

    pub fn idle(&self) -> Duration {
        self.idle
    }

    pub fn clear(&mut self) {
        self.held = None;
    }

    /// `handover_begin`: open (or resume) the hand-over `body` describes; `(name, staged)`.
    pub fn begin(&mut self, body: &Json, now: Instant) -> Result<(String, Vec<Json>), Error> {
        let cid = field(body, "constellation")?;
        let version = field(body, "version")?;
        let charter = field(body, "charter")?;
        let pages = field(body, "pages")?;
        let size = field(body, "bytes")?;
        let (Some(cid), &Json::Int(version), Some(charter)) = (hash(cid), version, hash(charter))
        else {
            return bad("constellation, version or charter malformed");
        };
        let digests: Option<Vec<String>> = pages
            .as_arr()
            .filter(|a| (1..=MAX_PAGES).contains(&a.len()))
            .and_then(|a| a.iter().map(|p| hash(p).map(str::to_string)).collect());
        let Some(digests) = digests else {
            return bad(&format!("pages must be 1 to {MAX_PAGES} digests"));
        };
        let size = match size {
            Json::Int(n) if *n > 0 && *n <= i128::from(MAX_HANDOVER_BYTES) => *n as u64,
            _ => return bad("bytes must be a positive integer within the hand-over limit"),
        };
        let name = handover_id(cid, version, charter, &digests, size);
        self.sweep(now);
        match self.held.as_mut() {
            Some(h) if h.name == name => h.lease.touch(now),
            // One at a time: a new description replaces an abandoned one.
            _ => {
                self.held = Some(Held {
                    name: name.clone(),
                    cid: cid.to_string(),
                    version,
                    digests,
                    bytes: size,
                    pages: BTreeMap::new(),
                    staged: 0,
                    lease: Lease::new(now, self.idle, size),
                })
            }
        }
        let staged = self
            .held
            .iter()
            .flat_map(|h| h.pages.keys().map(|i| Json::Int(*i as i128)))
            .collect();
        Ok((name, staged))
    }

    fn held(&mut self, name: &Json, now: Instant) -> Result<&mut Held, Error> {
        self.sweep(now);
        match self
            .held
            .as_mut()
            .filter(|h| name.as_str() == Some(h.name.as_str()))
        {
            Some(h) => {
                h.lease.touch(now);
                Ok(h)
            }
            None => rejected("no such hand-over is staged: begin it again"),
        }
    }

    /// `handover_page`: stage one page of the hand-over.
    pub fn page(&mut self, body: &Json, now: Instant) -> Result<Json, Error> {
        let name = field(body, "handover")?;
        let index = field(body, "index")?;
        let page = field(body, "page")?;
        let held = self.held(name, now)?;
        let i = match index {
            Json::Int(i) if *i >= 0 && (*i as u128) < held.digests.len() as u128 => *i as usize,
            _ => return bad("index must be the number of a page of the hand-over"),
        };
        if page.as_obj().is_none() {
            return bad("page must be an object");
        }
        let data = page.canonical();
        if data.len() > MAX_PAGE_BYTES {
            return bad("page too large");
        }
        if page_digest(&data) != held.digests[i] {
            return rejected("not the page the hand-over names at this index");
        }
        if !held.pages.contains_key(&i) {
            if held.staged + data.len() as u64 > held.bytes {
                return rejected("the pages are larger than the hand-over says");
            }
            held.staged += data.len() as u64;
            held.pages.insert(i, Arc::new(data));
        }
        Ok(obj([("staged", Json::Int(held.pages.len() as i128))]))
    }

    /// The constellation, version and pages of the hand-over `name`, if every page is staged.
    #[allow(clippy::type_complexity)]
    pub fn complete(
        &mut self,
        name: &Json,
        now: Instant,
    ) -> Result<(String, i128, Vec<Arc<Vec<u8>>>), Error> {
        let held = self.held(name, now)?;
        let n = held.digests.len();
        if held.pages.len() != n {
            let got = held.pages.len();
            return rejected(&format!("hand-over incomplete: {got} of {n} pages staged"));
        }
        if held.staged != held.bytes {
            return rejected("the pages are not the size the hand-over says");
        }
        Ok((
            held.cid.clone(),
            held.version,
            held.pages.values().cloned().collect(),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_lease_ends_when_idle_or_past_its_deadline() {
        let t = Instant::now();
        let s = Duration::from_secs;
        let mut l = Lease::new(t, s(10), 10 * STAGE_RATE);
        assert!(!l.expired(t + s(10)));
        assert!(l.expired(t + s(11)));
        l.touch(t + s(10));
        assert!(!l.expired(t + s(20)));
        l.touch(t + s(20));
        assert!(l.expired(t + s(21))); // past idle + size/rate, however often it is used
    }
}
