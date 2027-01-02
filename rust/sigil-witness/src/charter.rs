//! Constellation charters and the registry of verified charter chains (SPEC §3.7).

use std::collections::HashMap;

use ed25519_dalek::VerifyingKey;

use crate::crypto::{decode_pk, digest, verify};
use crate::json::Json;

/// Members of one charter version (SPEC §3.7, `charter.MAX_WITNESSES`). Genesis charters need
/// no signatures and anyone may gossip one, so without this one 1 MiB message could register a
/// constellation of ~14,000 witnesses.
pub const MAX_WITNESSES: usize = 128;
/// `enc(charter)` of one version, its body and signatures (`charter.MAX_CHARTER_BYTES`).
pub const MAX_CHARTER_BYTES: usize = 64 << 10;

/// Byzantine witnesses tolerated by a constellation of size n.
pub fn faults(n: usize) -> usize {
    n.saturating_sub(1) / 3
}

/// Votes needed for a seal.
pub fn quorum(n: usize) -> usize {
    // At least one vote: an empty charter must never accept unsigned evidence (Python: q(0) = 1).
    (n - faults(n)).max(1)
}

pub fn charter_hash(body: &Json) -> String {
    digest("charter", body)
}

pub fn constellation_id(genesis_body: &Json) -> String {
    digest("constellation", genesis_body)
}

/// `charter._is_hash`: a 64-character lowercase hex string.
pub fn is_hash(v: &Json) -> bool {
    v.as_str().is_some_and(is_hash_str)
}

/// `encoding.is_hash`: a 32-byte value as 64 lowercase hex characters.
pub fn is_hash_str(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// `charter.valid_checkpoint_set` (SPEC §3.7, §5.7): a list of `[sigil, gen, tid]` (strings and a
/// non-negative integer), sorted by sigil, sigils distinct.
pub fn valid_checkpoint_set(v: &Json) -> bool {
    let Some(entries) = v.as_arr() else {
        return false;
    };
    let mut prev: Option<&str> = None;
    for e in entries {
        let Some([s, g, t]) = e
            .as_arr()
            .and_then(|a| <&[Json; 3]>::try_from(a.as_slice()).ok())
        else {
            return false;
        };
        let (Some(s), Some(g), Some(_)) = (s.as_str(), g.as_int(), t.as_str()) else {
            return false;
        };
        if g < 0 || prev.is_some_and(|p| p >= s) {
            return false;
        }
        prev = Some(s);
    }
    true
}

/// `H("checkpoint", S)`: what a charter body's `checkpoint` commits to.
pub fn checkpoint_hash(entries: &Json) -> String {
    digest("checkpoint", entries)
}

/// A charter's successor committee (SPEC §3.7, §5.5): the authority over the next version.
#[derive(Debug, Clone)]
pub struct Successor {
    /// The committee's keys as written (non-empty, distinct).
    pub committee: Vec<String>,
    /// The dead-man period in seconds (positive).
    pub dead_man: i128,
}

impl Successor {
    /// `charter.valid_successor`: exactly `{committee, dead_man}`, a list of 1..=`MAX_WITNESSES`
    /// distinct strings and a positive integer (booleans are not integers).
    pub fn parse(v: &Json) -> Result<Successor, String> {
        let bad = || "malformed successor clause".to_string();
        let m = v.as_obj().ok_or_else(bad)?;
        if m.len() != 2 {
            return Err(bad());
        }
        let c = m.get("committee").and_then(Json::as_arr).ok_or_else(bad)?;
        let dead_man = m
            .get("dead_man")
            .and_then(Json::as_int)
            .filter(|d| *d > 0)
            .ok_or_else(bad)?;
        let mut committee = Vec::with_capacity(c.len());
        for k in c {
            committee.push(k.as_str().ok_or_else(bad)?.to_string());
        }
        let mut unique: Vec<&str> = committee.iter().map(String::as_str).collect();
        unique.sort_unstable();
        unique.dedup();
        if committee.is_empty()
            || committee.len() > MAX_WITNESSES
            || unique.len() != committee.len()
        {
            return Err(bad());
        }
        Ok(Successor {
            committee,
            dead_man,
        })
    }

    pub fn is_member(&self, pk: &str) -> bool {
        self.committee.iter().any(|k| k == pk)
    }
}

/// One verified charter version.
#[derive(Debug, Clone)]
pub struct Charter {
    pub body: Json,
    pub version: i128,
    /// The witness list as written (its length sets the quorum, as in `proofs.py`).
    pub witnesses: Vec<String>,
    /// Decoded member keys (members whose key does not decode can never sign anything).
    pub keys: HashMap<String, VerifyingKey>,
    /// The successor committee, if the charter names one (SPEC §5.5).
    pub successor: Option<Successor>,
    /// `H("checkpoint", S)` of the version's checkpoint set, if it has one (SPEC §5.7).
    pub checkpoint: Option<String>,
    /// The charter declares that every member serves STATUS evidence (SPEC §3.7).
    pub evidence: bool,
}

impl Charter {
    fn from_body(body: &Json) -> Result<Charter, String> {
        let version = body
            .get("version")
            .and_then(Json::as_int)
            .ok_or("charter version must be an integer")?;
        let ws = body
            .get("witnesses")
            .and_then(Json::as_arr)
            .ok_or("charter witnesses must be a list")?;
        let mut witnesses = Vec::with_capacity(ws.len());
        for w in ws {
            witnesses.push(
                w.as_str()
                    .ok_or("witness keys must be strings")?
                    .to_string(),
            );
        }
        let mut unique: Vec<&str> = witnesses.iter().map(String::as_str).collect();
        unique.sort_unstable();
        unique.dedup();
        if witnesses.is_empty() || unique.len() != witnesses.len() {
            return Err("charter witnesses must be non-empty and unique".into());
        }
        if witnesses.len() > MAX_WITNESSES {
            return Err(format!("a charter names at most {MAX_WITNESSES} witnesses"));
        }
        let successor = match body.get("successor") {
            None => None,
            Some(s) => Some(Successor::parse(s)?),
        };
        let checkpoint = match body.get("checkpoint") {
            None => None,
            Some(c) if is_hash(c) => c.as_str().map(str::to_string),
            Some(_) => return Err("malformed checkpoint".into()),
        };
        let evidence = match body.get("evidence") {
            None => false,
            Some(Json::Bool(true)) => true,
            Some(_) => return Err("malformed evidence flag".into()),
        };
        let keys = witnesses
            .iter()
            .filter_map(|w| decode_pk(w).map(|k| (w.clone(), k)))
            .collect();
        Ok(Charter {
            body: body.clone(),
            version,
            witnesses,
            keys,
            successor,
            checkpoint,
            evidence,
        })
    }

    pub fn is_member(&self, pk: &str) -> bool {
        self.witnesses.iter().any(|w| w == pk)
    }

    /// Whose quorum must sign the next version: the successor committee if there is one,
    /// else the witnesses (SPEC §3.7).
    pub fn authority(&self) -> &[String] {
        match &self.successor {
            Some(s) => &s.committee,
            None => &self.witnesses,
        }
    }
}

/// `charter.verify_chain`: a list of `{"body", "sigs"}` charters, version 0 first.
pub fn verify_chain(cid: &str, chain: &[Json]) -> Result<Vec<Charter>, String> {
    let first = chain.first().ok_or("empty chain")?;
    if chain
        .iter()
        .any(|c| c.canonical().len() > MAX_CHARTER_BYTES)
    {
        return Err(format!("a charter is at most {MAX_CHARTER_BYTES} bytes"));
    }
    let fb = first.get("body").ok_or("charter without body")?;
    if fb.get("version").and_then(Json::as_int) != Some(0) {
        return Err("chain must start at version 0".into());
    }
    if !fb.get("prev").is_some_and(Json::is_null) || constellation_id(fb) != cid {
        return Err("genesis charter does not match the constellation id".into());
    }
    let mut out = vec![Charter::from_body(fb)?];
    for pair in chain.windows(2) {
        let pb = pair[0].get("body").ok_or("charter without body")?;
        let cb = pair[1].get("body").ok_or("charter without body")?;
        let pv = pb
            .get("version")
            .and_then(Json::as_int)
            .ok_or("bad version")?;
        if cb.get("version").and_then(Json::as_int) != Some(pv + 1) {
            return Err("charter versions must be consecutive".into());
        }
        if cb.get("prev").and_then(Json::as_str) != Some(charter_hash(pb).as_str()) {
            return Err("charter does not extend its predecessor".into());
        }
        let prev = out.last().expect("non-empty");
        // The previous version's authority: its committee if it names one (a rotation or a
        // succession of it alike), else its witnesses (SPEC §3.7, §5.5).
        let mut members: Vec<&str> = prev.authority().iter().map(String::as_str).collect();
        members.sort_unstable();
        members.dedup(); // Python: set(authority(pb))
        let sigs = pair[1]
            .get("sigs")
            .and_then(Json::as_obj)
            .ok_or("charter sigs must be an object")?;
        let signers = sigs
            .iter()
            .filter(|(pk, sig)| {
                members.binary_search(&pk.as_str()).is_ok()
                    && sig.as_str().is_some_and(|s| verify(pk, "charter", cb, s))
            })
            .count();
        if signers < quorum(members.len()) {
            return Err("charter lacks a quorum of its predecessor's signatures".into());
        }
        out.push(Charter::from_body(cb)?);
    }
    Ok(out)
}

/// The charters a participant knows about, verified on entry.
#[derive(Debug, Default, Clone)]
pub struct Registry {
    raw: HashMap<String, Vec<Json>>,
    chains: HashMap<String, Vec<Charter>>,
}

impl Registry {
    /// Load a charter registry file `{cid: [charter, …]}` (docs/WIRE.md); any invalid chain is fatal.
    pub fn from_json(v: &Json) -> Result<Registry, String> {
        let m = v.as_obj().ok_or("registry must be an object")?;
        let mut reg = Registry::default();
        for (cid, chain) in m {
            let chain = chain.as_arr().ok_or("a chain must be a list")?;
            reg.add_chain(cid, chain)
                .map_err(|e| format!("invalid charter chain for {}: {e}", short(cid)))?;
        }
        Ok(reg)
    }

    /// `Registry.add_chain`: ignores chains no longer than the known one, refuses forks.
    pub fn add_chain(&mut self, cid: &str, chain: &[Json]) -> Result<(), String> {
        let known = self.raw.get(cid).map(Vec::len).unwrap_or(0);
        if chain.len() <= known {
            return Ok(());
        }
        let verified = verify_chain(cid, chain)?;
        if let Some(k) = self.raw.get(cid) {
            if chain[..k.len()] != k[..] {
                return Err("charter fork".into());
            }
        }
        self.raw.insert(cid.to_string(), chain.to_vec());
        self.chains.insert(cid.to_string(), verified);
        Ok(())
    }

    /// Insert a chain [`verify_chain`] already accepted (`verified` is its result). Only for a
    /// chain that extends the known one, as `GossipStore::add_chain` builds it.
    pub(crate) fn insert_verified(&mut self, cid: &str, chain: Vec<Json>, verified: Vec<Charter>) {
        self.raw.insert(cid.to_string(), chain);
        self.chains.insert(cid.to_string(), verified);
    }

    /// The chain as received (`{body, sigs}` charters), empty if unknown.
    pub fn raw_chain(&self, cid: &str) -> &[Json] {
        self.raw.get(cid).map(Vec::as_slice).unwrap_or(&[])
    }

    /// The ids of the known constellations (in no particular order).
    pub fn ids(&self) -> impl Iterator<Item = &str> {
        self.raw.keys().map(String::as_str)
    }

    /// How many constellations are known.
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }

    pub fn charter(&self, cid: &str, version: i128) -> Option<&Charter> {
        let chain = self.chains.get(cid)?;
        usize::try_from(version).ok().and_then(|v| chain.get(v))
    }

    pub fn chain(&self, cid: &str) -> &[Charter] {
        self.chains.get(cid).map(Vec::as_slice).unwrap_or(&[])
    }

    pub fn contains(&self, cid: &str) -> bool {
        self.chains.contains_key(cid)
    }

    /// Every chain as served on `/v0/charters`.
    pub fn to_json(&self) -> Json {
        Json::Obj(
            self.raw
                .iter()
                .map(|(k, v)| (k.clone(), Json::Arr(v.clone())))
                .collect(),
        )
    }
}

pub fn short(s: &str) -> &str {
    s.char_indices().nth(12).map(|(i, _)| &s[..i]).unwrap_or(s)
}
