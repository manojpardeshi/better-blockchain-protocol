//! The witness (SPEC §5): SPEND, RELEASE, STATUS, FREEZE, ADOPT and HEARTBEAT, with durable
//! state.
//!
//! Mirrors `sigil/witness.py`. Per sigil an honest witness keeps a generation counter and at
//! most one binding per generation, and votes at most once per `(sigil, generation)`, also
//! across charter versions: FREEZE hands the witness's evidence (bindings, releases and its
//! own votes) to the next version, and ADOPT inherits a binding only when the evidence shows
//! no sibling at its generation (otherwise the record is CONTESTED until RELEASE proves every
//! candidate dead).
//!
//! Concurrency: signature checks run without any lock; every record update runs under one
//! state mutex and submits its write to the store before releasing it; the caller then waits
//! for the store to report that write (and every earlier one) durable before it answers. The
//! membership, the frozen flag and the records live under that same mutex, so a SPEND or
//! RELEASE that raced a FREEZE is refused unless it committed before the FREEZE took its
//! snapshot of the evidence.

use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{Arc, Mutex, RwLock};
use std::time::Instant;

use crate::charter::{
    charter_hash, checkpoint_hash, quorum, short, valid_checkpoint_set, Charter, Registry,
    MAX_CHARTER_BYTES,
};
use crate::crypto::{decode_hex, digest, hash_preimage, verify, KeyPair};
use crate::gossip::{check_message, CowRegistry, GossipStore};
use crate::json::{obj, Json};
use crate::locks::{evaluate, keys_in};
use crate::model::{
    heartbeat_payload, release_payload, sigil_of, transition_id, unlock_message, vote_payload,
    VOTE_FIELDS,
};
use crate::paging::{self, Source};
use crate::proofs::{
    acked_by, parse_settlement, proves_dead, quorum_signed, release_cert_key, unverifiable_death,
    verify_equivocation, verify_seal, verify_vote, RELEASE_WITNESS, STORED_WITNESS,
};
use crate::ratelimit::RateLimiter;
use crate::stamps::StampKey;
use crate::store::{charter_entries, charter_entry, restore_charters, Entry, Loaded, Store};
use crate::succession::well_formed_body;

pub const CONTESTED: &str = "!contested";

/// Does a UNHELD request ask a frozen or fenced member to sign all the same (SPEC §5.8)?
pub(crate) fn retired_ok(req: &Json) -> bool {
    matches!(req.get("retired_ok"), Some(Json::Bool(true)))
}

/// What a member announces in `/v0/info` (`witness.FEATURES`, WIRE.md "Features").
pub const FEATURES: [&str; 12] = [
    "checkpoint",
    "evidence",
    "release-certificates",
    "release-receipts",
    "committee-certificates",
    "mirror-expiry",
    "bounded-evidence",
    "canonical-forms",
    "certificate-history",
    "certificate-versions",
    "frozen-statements",
    "paged-handover",
];

/// [`FEATURES`] as `/v0/info` carries it.
pub(crate) fn features() -> Json {
    Json::Arr(FEATURES.iter().map(|f| Json::str(*f)).collect())
}

/// `enc({home, lock, salt, unlock, header})` of a SPEND (`witness.MAX_AUTH_BYTES`). Each of these
/// bounds what one request can make a witness store; a refusal is a clean rejection that changes
/// nothing (abstention), so they cannot affect safety.
pub const MAX_AUTH_BYTES: usize = 32 << 10;
/// `enc(proof)` of a RELEASE (`witness.MAX_PROOF_BYTES`).
pub const MAX_PROOF_BYTES: usize = 128 << 10;
/// `enc(req.seal)`, the evidence of a late bind (`witness.MAX_SEAL_BYTES`, SPEC §5.1 step 4a).
pub const MAX_SEAL_BYTES: usize = 64 << 10;
/// A sigil is newly bound only below this generation, so at most this many times
/// (`witness.MAX_GEN`).
pub const MAX_GEN: i128 = 16;
/// `enc(certificate)` of an EXPIRE (`witness.MAX_CERT_BYTES`).
pub const MAX_CERT_BYTES: usize = 64 << 10;
/// Release certificates one record takes through EXPIRE (`witness.MAX_RELEASE_CERTS`, SPEC §5.8).
pub const MAX_RELEASE_CERTS: usize = 64;
/// `enc(settlement)` of a SETTLE (`witness.MAX_SETTLE_BYTES`, SPEC §5.7).
pub const MAX_SETTLE_BYTES: usize = 512 << 10;
/// Authorisations one STATUS reply carries as evidence (`witness.MAX_STATUS_AUTHS`, SPEC §5.3).
pub const MAX_STATUS_AUTHS: usize = 4;
/// Distinct transitions of a record's log one STATUS reads to find them (`witness.MAX_STATUS_SCAN`).
pub const MAX_STATUS_SCAN: usize = 64;

/// `Record.settled` (SPEC §5, §5.7): a certificate showed the binding complete.
pub const SETTLED: i128 = 1;
/// `Record.settled`: the sigil is in our charter's checkpoint set (the record has no log).
pub const CHECKPOINTED: i128 = 2;
/// Per tid, releases a standby member keeps from a handover that it cannot verify
/// (`witness.MAX_UNVERIFIED_RELEASES`, SPEC §5.5).
pub const MAX_UNVERIFIED_RELEASES: usize = 4;

#[derive(Debug, Clone, PartialEq)]
pub enum Error {
    /// The witness declined (HTTP 403 `rejected`).
    Rejected(String),
    /// Already bound to a different transition at this generation (HTTP 409), with our vote.
    Conflict(Option<Json>),
    /// Malformed request (HTTP 400 `bad_request`).
    BadRequest(String),
}

fn rejected<T>(msg: &str) -> Result<T, Error> {
    Err(Error::Rejected(msg.to_string()))
}

/// The size of a hand-over, sigil by sigil (`witness.handover_size`): canonical encodings, the
/// checkpoint's sigils left out.
pub(crate) struct HandoverSize {
    skip: HashSet<String>,
    sigils: i128,
    bytes: i128,
    votes: i128,
    homes: std::collections::BTreeSet<String>,
}

/// Constellations HANDOVER_SIZE names (the charters release entries cite).
pub const MAX_CITED_HOMES: usize = 256;

/// The constellations whose charters a release entry's death proof cites (`witness.cited_homes`).
fn cited_homes(entry: &Json) -> Vec<&str> {
    if entry.get("kind").and_then(Json::as_str) != Some("release") {
        return Vec::new();
    }
    let Some(proof) = entry.get("proof").filter(|p| p.as_obj().is_some()) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for x in [proof.get("parcel"), proof.get("seal")]
        .into_iter()
        .flatten()
    {
        let c = x.get("home").or_else(|| x.get("constellation"));
        out.extend(c.and_then(Json::as_str));
    }
    if let Some(votes) = proof.get("votes").and_then(Json::as_arr) {
        out.extend(
            votes
                .iter()
                .filter_map(|v| v.get("constellation").and_then(Json::as_str)),
        );
    }
    out
}

impl HandoverSize {
    pub(crate) fn new(checkpoint: Option<&Json>) -> Result<Self, Error> {
        let entries: &[Json] = match checkpoint {
            None | Some(Json::Null) => &[],
            Some(c) => c
                .as_arr()
                .ok_or_else(|| Error::BadRequest("checkpoint must be a list".into()))?,
        };
        let skip = entries
            .iter()
            .filter_map(|e| Some(e.as_arr()?.first()?.as_str()?.to_string()))
            .collect();
        Ok(Self {
            skip,
            sigils: 0,
            bytes: 0,
            votes: 0,
            homes: Default::default(),
        })
    }

    pub(crate) fn add<'a>(&mut self, sigil: &str, log: impl Iterator<Item = &'a Json>) {
        if self.skip.contains(sigil) {
            return;
        }
        self.sigils += 1;
        self.bytes += Json::str(sigil).canonical().len() as i128 + 3;
        for e in log {
            for home in cited_homes(e) {
                if !self.homes.contains(home) {
                    self.homes.insert(home.to_string());
                }
            }
            let n = e.canonical().len() as i128 + 1;
            self.bytes += n;
            if e.get("kind").and_then(Json::as_str) == Some("vote") {
                self.votes += n;
            }
        }
    }

    pub(crate) fn reply(&self, retired: bool, own: &str) -> Json {
        let homes = self
            .homes
            .iter()
            .filter(|h| h.as_str() != own && crate::charter::is_hash(&Json::str(h.as_str())))
            .take(MAX_CITED_HOMES)
            .map(Json::str)
            .collect();
        obj([
            ("homes", Json::Arr(homes)),
            ("sigils", Json::Int(self.sigils)),
            ("bytes", Json::Int(self.bytes)),
            ("vote_bytes", Json::Int(self.votes)),
            ("retired", Json::Bool(retired)),
        ])
    }
}

/// A CONTESTED record's live candidate binding `(gen, tid, header)`, still to be proven dead.
pub type Candidate = (i128, String, Json);

/// Per-sigil state, persisted as the reference's `asdict(Record)`.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Record {
    pub gen: i128,
    pub tid: Option<String>,
    pub header: Option<Json>,
    pub vote: Option<Json>,
    pub log: Vec<Json>,
    pub votes: Vec<Json>,
    pub abstain: bool,
    pub candidates: Vec<Candidate>,
    /// 0, [`SETTLED`] or [`CHECKPOINTED`]: a settled record never votes or releases again.
    pub settled: i128,
}

impl Record {
    pub fn to_json(&self) -> Json {
        obj([
            ("gen", Json::Int(self.gen)),
            ("tid", self.tid.clone().into()),
            ("header", self.header.clone().unwrap_or(Json::Null)),
            ("vote", self.vote.clone().unwrap_or(Json::Null)),
            ("log", Json::Arr(self.log.clone())),
            ("votes", Json::Arr(self.votes.clone())),
            ("abstain", Json::Bool(self.abstain)),
            (
                "candidates",
                Json::Arr(
                    self.candidates
                        .iter()
                        .map(|(g, t, h)| Json::Arr(vec![Json::Int(*g), Json::str(t), h.clone()]))
                        .collect(),
                ),
            ),
            ("settled", Json::Int(self.settled)),
        ])
    }

    /// The inverse of [`Record::to_json`]. `candidates` may be missing (stores written before
    /// rotation was ported): it is then empty. `settled` may be missing (stores written before
    /// compaction): it is then 0.
    pub fn from_json(v: &Json) -> Option<Record> {
        let opt = |k: &str| v.get(k).filter(|x| !x.is_null()).cloned();
        let mut candidates = Vec::new();
        if let Some(cs) = v.get("candidates") {
            for c in cs.as_arr()? {
                let [g, t, h] = <&[Json; 3]>::try_from(c.as_arr()?.as_slice()).ok()?;
                candidates.push((g.as_int()?, t.as_str()?.to_string(), h.clone()));
            }
        }
        Some(Record {
            gen: v.get("gen")?.as_int()?,
            tid: match v.get("tid")? {
                Json::Null => None,
                Json::Str(s) => Some(s.clone()),
                _ => return None,
            },
            header: opt("header"),
            vote: opt("vote"),
            log: v.get("log")?.as_arr()?.clone(),
            votes: v.get("votes")?.as_arr()?.clone(),
            abstain: v.get("abstain")? == &Json::Bool(true),
            candidates,
            settled: match v.get("settled") {
                None => 0,
                Some(x) => x.as_int()?,
            },
        })
    }
}

/// A header input's generation: an integer in `[0, 2**62)`.
fn input_gen(g: &Json) -> Option<i128> {
    g.as_int().filter(|g| (0..(1i128 << 62)).contains(g))
}

/// `holder_signed`: `(gen, tid, expires)` of a release request (SPEC §5.8): shaped as an authorisation
/// of `sigil`, and signed by at least one key its lock names (or satisfying the lock).
fn holder_signed(sigil: &str, auth: &Json, batch: bool) -> Option<(i128, String, i128)> {
    let null = Json::Null;
    let get = |k: &str| auth.get(k).unwrap_or(&null);
    let header = get("header");
    let inputs = header.get("inputs")?.as_arr()?;
    if sigil_of(get("home"), get("lock"), get("salt")) != sigil {
        return None;
    }
    let mut sigils: Vec<&str> = Vec::with_capacity(inputs.len());
    let mut gens = Vec::new();
    for inp in inputs {
        let [s, g] = <&[Json; 2]>::try_from(inp.as_arr()?.as_slice()).ok()?;
        let s = s.as_str()?;
        input_gen(g)?; // every input, as `witness.header_inputs`
        if s == sigil {
            gens.push(g);
        }
        sigils.push(s);
    }
    let n = sigils.len();
    sigils.sort_unstable();
    sigils.dedup();
    if gens.len() != 1 || sigils.len() != n {
        return None;
    }
    let small = |j: &Json| match j {
        Json::Int(v) if (0..(1i128 << 62)).contains(v) => Some(*v),
        _ => None,
    };
    let unlock = get("unlock");
    let gen = small(gens[0])?;
    let expires = small(unlock.get("expires")?)?;
    let tid = transition_id(header);
    if !evaluate(get("lock"), unlock, sigil, &tid, None, batch) {
        let msg = unlock_message(sigil, &tid, Json::Int(expires));
        let keys = keys_in(get("lock"));
        let signed = unlock.get("sigs")?.as_obj()?.iter().any(|(pk, s)| {
            keys.contains(pk) && s.as_str().is_some_and(|s| verify(pk, "unlock", &msg, s))
        });
        if !signed {
            return None;
        }
    }
    Some((gen, tid, expires))
}

/// The checks a witness and a standby member make alike before they sign a release statement:
/// `(sigil, gen, tid, expires)`.
pub(crate) fn release_request(
    req: &Json,
    cid: &str,
    version: i128,
    clock: &Clock,
    batch: bool,
) -> Result<(String, i128, String, i128), Error> {
    if req.as_obj().is_none() {
        return rejected("malformed request");
    }
    if req.get("home").and_then(Json::as_str) != Some(cid)
        || !matches!(req.get("version"), Some(Json::Int(v)) if *v == version)
    {
        return rejected("not serving this constellation version");
    }
    let auth = obj(["home", "lock", "salt", "unlock", "header"]
        .map(|k| (k, req.get(k).cloned().unwrap_or(Json::Null))));
    if auth.canonical().len() > MAX_AUTH_BYTES {
        return rejected("authorisation too large");
    }
    let got = req
        .get("sigil")
        .and_then(Json::as_str)
        .and_then(|s| holder_signed(s, &auth, batch).map(|k| (s.to_string(), k)));
    let Some((sigil, (gen, tid, expires))) = got else {
        return rejected("malformed request or not signed by a holder");
    };
    if (clock)() <= expires {
        return rejected("the authorisation has not expired");
    }
    Ok((sigil, gen, tid, expires))
}

/// How many release certificates `log` holds.
pub(crate) fn certs_of(log: &[Json]) -> usize {
    log.iter()
        .filter(|e| e.get("kind").and_then(Json::as_str) == Some("expired"))
        .count()
}

fn cert_of(e: &Json, gen: i128, tid: &str) -> bool {
    e.get("kind").and_then(Json::as_str) == Some("expired")
        && e.get("gen").and_then(Json::as_int) == Some(gen)
        && e.get("tid").and_then(Json::as_str) == Some(tid)
}

/// Is this certificate entry a final one (`"stored": true`)?
fn is_final(e: &Json) -> bool {
    matches!(e.get("stored"), Some(Json::Bool(true)))
}

/// What a storage receipt signs: the release payload of a certificate EXPIRE has just verified.
pub(crate) fn stored_payload(cid: &str, sigil: &Json, cert: &Json) -> Json {
    let int = |k: &str| cert.get(k).and_then(Json::as_int).expect("verified");
    release_payload(
        cid,
        int("version"),
        sigil.as_str().expect("verified"),
        int("gen"),
        cert.get("tid").and_then(Json::as_str).expect("verified"),
        int("expires"),
    )
}

/// Does `log` already hold a release certificate of `(gen, tid)` reaching `expires`? A final one is only
/// covered by a final one, and none by one of a version later than `version` (the new certificate's):
/// that one drops at fewer adopters.
pub(crate) fn covered(
    log: &[Json],
    gen: i128,
    tid: &str,
    expires: i128,
    final_: bool,
    version: i128,
) -> bool {
    log.iter().any(|e| {
        cert_of(e, gen, tid)
            && e.get("expires")
                .and_then(Json::as_int)
                .is_some_and(|x| x >= expires)
            && e.get("version")
                .and_then(Json::as_int)
                .is_some_and(|v| v <= version)
            && (!final_ || is_final(e))
    })
}

/// Add `cert` to `log` (`witness.with_certificate`); a final certificate replaces the bare ones it covers.
pub(crate) fn with_certificate(
    log: &mut Vec<Json>,
    cert: &Json,
    gen: i128,
    tid: &str,
    expires: i128,
) -> Result<(), Error> {
    if is_final(cert) {
        log.retain(|e| {
            !(cert_of(e, gen, tid)
                && !is_final(e)
                && e.get("expires")
                    .and_then(Json::as_int)
                    .is_none_or(|x| x <= expires))
        });
    }
    if certs_of(log) >= MAX_RELEASE_CERTS {
        return rejected("too many release certificates for this sigil");
    }
    log.push(cert.clone());
    Ok(())
}

/// `witness.ever_bound`: has `log` ever held a binding of `(gen, tid)`, held still or since released by a
/// death proof? A member signs no release statement for one (SPEC §5.8): a certificate of a sealed, dead
/// transition would let a member that cannot verify the death proof drop the sealed binding.
pub(crate) fn ever_bound(sigil: &str, log: &[Json], gen: i128, tid: &str) -> bool {
    log.iter()
        .any(|e| bind_key(sigil, e).is_some_and(|(g, t)| g == gen && t == tid))
}

/// The veto of release certificates (`witness.vetoed`, SPEC §5.8), for a new vote (or mirror ack) on an
/// authorisation of `(gen, tid)` expiring `expires`, by a key whose log is `log`: `(refuse, record)`.
/// `refuse`: a certificate we hold covers that authorisation and every one of this transition in our log.
/// `record`: it covers those in our log but not this later one, which must be in the log before the vote
/// leaves, or a later handover could drop the binding we voted.
pub(crate) fn vetoed(
    sigil: &str,
    log: &[Json],
    gen: i128,
    tid: &str,
    expires: i128,
) -> (bool, bool) {
    let Some(held) = log
        .iter()
        .filter(|e| cert_of(e, gen, tid))
        .filter_map(|e| e.get("expires").and_then(Json::as_int))
        .max()
    else {
        return (false, false);
    };
    let key = Some((gen, tid.to_string()));
    let bound = log
        .iter()
        .filter(|e| bind_key(sigil, e) == key)
        .filter_map(|e| {
            e.get("auth")?
                .get("unlock")?
                .get("expires")
                .and_then(Json::as_int)
        })
        .max()
        .unwrap_or(-1);
    (expires.max(bound) <= held, bound <= held && held < expires)
}

/// `authorises`: validate an owner authorisation, returning the `(gen, tid)` it binds.
/// `now` is the clock for time locks (`None`: time conditions hold, as for a holder or ADOPT).
/// A non-object unlock is malformed, so it binds nothing (`Ok(None)`), as in the reference.
pub fn authorises(
    sigil: &Json,
    auth: &Json,
    now: Option<i128>,
    batch: bool,
) -> Result<Option<(i128, String)>, Error> {
    let null = Json::Null;
    let get = |k: &str| auth.get(k).unwrap_or(&null);
    let Some(sigil) = sigil.as_str() else {
        return Ok(None);
    };
    let header = get("header");
    let Some(inputs) = header.get("inputs").and_then(Json::as_arr) else {
        return Ok(None);
    };
    if sigil_of(get("home"), get("lock"), get("salt")) != sigil {
        return Ok(None);
    }
    let mut sigils: Vec<&str> = Vec::with_capacity(inputs.len());
    let mut gens = Vec::new();
    for inp in inputs {
        let Some([s, g]) = inp
            .as_arr()
            .map(Vec::as_slice)
            .and_then(|a| <&[Json; 2]>::try_from(a).ok())
        else {
            return Ok(None);
        };
        let Some(s) = s.as_str() else { return Ok(None) };
        if input_gen(g).is_none() {
            return Ok(None); // every input, as `witness.header_inputs`
        }
        if s == sigil {
            gens.push(g);
        }
        sigils.push(s);
    }
    let n = sigils.len();
    sigils.sort_unstable();
    sigils.dedup();
    if gens.len() != 1 || sigils.len() != n {
        return Ok(None);
    }
    let Some(gen) = input_gen(gens[0]) else {
        return Ok(None);
    };
    let unlock = get("unlock");
    if unlock.as_obj().is_none() {
        return Ok(None);
    }
    if !matches!(unlock.get("expires"), Some(Json::Int(_))) {
        return Ok(None);
    }
    let tid = transition_id(header);
    if !evaluate(get("lock"), unlock, sigil, &tid, now, batch) {
        return Ok(None);
    }
    Ok(Some((gen, tid)))
}

/// The `(gen, tid)` a `bind` log entry binds, read from its own authorisation (never from the
/// entry's `gen` key, which an earlier build's ADOPT kept as received), or `None` (`witness._bind_key`).
/// Entries in a log were verified when they were kept: this derives, it checks no signature.
pub(crate) fn bind_key(sigil: &str, entry: &Json) -> Option<(i128, String)> {
    if entry.get("kind").and_then(Json::as_str) != Some("bind") {
        return None;
    }
    let header = entry.get("auth")?.get("header")?;
    let mut gens = Vec::new();
    for inp in header.get("inputs")?.as_arr()? {
        let [s, g] = <&[Json; 2]>::try_from(inp.as_arr()?.as_slice()).ok()?;
        if s.as_str() == Some(sigil) {
            gens.push(g.as_int()?);
        }
    }
    match gens.as_slice() {
        [g] => Some((*g, transition_id(header))),
        _ => None,
    }
}

/// The preimage hashes and the accused witnesses a (well-formed) lock names.
fn lock_atoms<'a>(lock: &'a Json, hashes: &mut Vec<&'a str>, witnesses: &mut Vec<&'a str>) {
    match lock.get("op").and_then(Json::as_str) {
        Some("hash") => hashes.extend(lock.get("h").and_then(Json::as_str)),
        Some("equivocation") => witnesses.extend(lock.get("witness").and_then(Json::as_str)),
        Some("all" | "any") => {
            for x in lock.get("of").and_then(Json::as_arr).into_iter().flatten() {
                lock_atoms(x, hashes, witnesses);
            }
        }
        _ => {}
    }
}

/// `v` with only the keys a vote has (SPEC §3.3); the rest is unsigned and anyone's to add.
pub(crate) fn minimal_vote(v: &Json) -> Json {
    let wanted = |k: &str| k == "sig" || VOTE_FIELDS.contains(&k);
    match v.as_obj() {
        Some(m) if !m.iter().all(|(k, _)| wanted(k)) => Json::Obj(
            m.iter()
                .filter(|(k, _)| wanted(k))
                .map(|(k, x)| (k.clone(), x.clone()))
                .collect(),
        ),
        _ => v.clone(),
    }
}

/// A verified owner authorisation, as it is stored and returned (`witness.bounded_auth`): itself
/// if a SPEND would take it (at most [`MAX_AUTH_BYTES`] encoded, so byte for byte what was
/// submitted), else its minimal form (SPEC §5.3): `{home, lock, salt, header, unlock}` with, in
/// `unlock`, only the signatures, preimages and equivocation proofs the lock names and that
/// verify. Everything dropped is unsigned, so whoever hands an authorisation over can add any
/// amount of it; what is left satisfies the lock exactly as before.
pub(crate) fn bounded_auth(sigil: &str, auth: &Json, batch: bool) -> Json {
    if auth.canonical().len() <= MAX_AUTH_BYTES {
        return auth.clone();
    }
    minimal_auth(sigil, auth, batch).unwrap_or_else(|| auth.clone())
}

/// `auth` as a STATUS reply may carry it: its bounded form if that is at most [`MAX_AUTH_BYTES`],
/// which is all a SPEND or MIRROR takes, so a reply of [`MAX_STATUS_AUTHS`] of them stays under
/// what a client reads (`witness.reply_auths`, SPEC §5.3 "Reply size"). `None` for a larger one:
/// its signed parts are too large (a handover, which has no size limit, or an earlier build's
/// store), and the binding is then reported as one without evidence.
pub(crate) fn reply_auth(sigil: &str, auth: &Json) -> Option<Json> {
    let bounded = bounded_auth(sigil, auth, false);
    (bounded.canonical().len() <= MAX_AUTH_BYTES).then_some(bounded)
}

fn minimal_auth(sigil: &str, auth: &Json, batch: bool) -> Option<Json> {
    let (lock, unlock, header) = (auth.get("lock")?, auth.get("unlock")?, auth.get("header")?);
    unlock.as_obj()?;
    let expires = unlock.get("expires").cloned().unwrap_or(Json::Null);
    let msg = unlock_message(sigil, &transition_id(header), expires.clone());
    let (mut hashes, mut accused) = (Vec::new(), Vec::new());
    lock_atoms(lock, &mut hashes, &mut accused);
    hashes.sort_unstable();
    hashes.dedup();
    accused.sort_unstable();
    accused.dedup();
    let mut keys: Vec<String> = keys_in(lock).into_iter().collect();
    keys.sort();
    let sigs: crate::json::Map = keys
        .iter()
        .filter_map(|pk| {
            let s = unlock.get("sigs")?.get(pk)?.as_str()?;
            verify(pk, "unlock", &msg, s).then(|| (pk.clone(), Json::str(s)))
        })
        .collect();
    let preimages: crate::json::Map = hashes
        .iter()
        .filter_map(|h| {
            let pre = unlock.get("preimages")?.get(h)?.as_str()?;
            (hash_preimage(pre).as_deref() == Some(*h))
                .then(|| decode_hex(pre).map(|b| (h.to_string(), Json::str(hex::encode(b)))))
                .flatten()
        })
        .collect();
    let proofs: Vec<Json> = accused
        .iter()
        .filter_map(|w| {
            let p = unlock
                .get("equivocations")
                .and_then(Json::as_arr)?
                .iter()
                .find(|p| {
                    p.get("a")
                        .and_then(|a| a.get("witness"))
                        .and_then(Json::as_str)
                        == Some(w)
                        && verify_equivocation(p, batch)
                })?;
            let vote = |x: &str| {
                let v = p.get(x)?;
                let mut out = vote_payload(v)?;
                if let Json::Obj(m) = &mut out {
                    m.insert("sig".to_string(), v.get("sig")?.clone());
                }
                Some(out)
            };
            Some(obj([("a", vote("a")?), ("b", vote("b")?)]))
        })
        .collect();
    Some(obj([
        ("home", auth.get("home")?.clone()),
        ("lock", lock.clone()),
        ("salt", auth.get("salt")?.clone()),
        ("header", header.clone()),
        (
            "unlock",
            obj([
                ("sigs", Json::Obj(sigs)),
                ("preimages", Json::Obj(preimages)),
                ("equivocations", Json::Arr(proofs)),
                ("expires", expires),
            ]),
        ),
    ]))
}

/// The keys of `e` named in `keys`, those it has.
fn only(e: &Json, keys: &[&'static str]) -> Json {
    Json::Obj(
        keys.iter()
            .filter_map(|k| e.get(k).map(|v| (k.to_string(), v.clone())))
            .collect(),
    )
}

/// Which charter versions a death proof rests on: a later adopter may know one and not another.
fn citation(proof: &Json) -> Json {
    let mut cited: Vec<(&str, i128)> = match proof.get("kind").and_then(Json::as_str) {
        Some("seal") => proof.get("seal").into_iter().collect::<Vec<_>>(),
        _ => proof
            .get("votes")
            .and_then(Json::as_arr)
            .into_iter()
            .flatten()
            .collect(),
    }
    .into_iter()
    .filter_map(|v| {
        Some((
            v.get("constellation")?.as_str()?,
            v.get("version")?.as_int()?,
        ))
    })
    .collect();
    cited.sort_unstable();
    cited.dedup();
    Json::Arr(vec![
        proof.get("kind").cloned().unwrap_or(Json::Null),
        Json::Arr(
            cited
                .into_iter()
                .map(|(c, v)| Json::Arr(vec![Json::str(c), Json::Int(v)]))
                .collect(),
        ),
    ])
}

/// Verified handover entries, each meaning once and in bounded form (`witness.compact_evidence`,
/// SPEC §5.4): one `bind` per `(gen, tid)`, the one expiring last (§5.8), then the shortest, as
/// [`bounded_auth`]; one verified `release` per tid and cited charter versions, one `seal` per
/// `(gen, tid, version)`, each the shortest, and one `vote` per `(witness, gen, tid)`, the latest version's.
/// Each keeps only the keys of its kind, and the place of the first of its meaning. Release
/// certificates and releases nobody here can verify (`dead` has no such tid) are left as they are.
pub(crate) fn compact_evidence(
    sigil: &str,
    entries: Vec<Json>,
    dead: &HashSet<String>,
    batch: bool,
) -> Vec<Json> {
    let mut at: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut out: Vec<((i128, usize), Json)> = Vec::new();
    for e in entries {
        let null = Json::Null;
        let part = |v: &Json, k: &str| v.get(k).cloned().unwrap_or(Json::Null);
        let mut first = 0; // ranks before the length: a bind expiring later stands for the others
        let (meaning, new) = match e.get("kind").and_then(Json::as_str) {
            Some("bind") => {
                let auth = bounded_auth(sigil, e.get("auth").unwrap_or(&null), batch);
                first = -auth
                    .get("unlock")
                    .and_then(|u| u.get("expires"))
                    .and_then(Json::as_int)
                    .unwrap_or(0);
                let new = obj([("kind", "bind".into()), ("auth", auth)]);
                let (gen, tid) = bind_key(sigil, &new).expect("a verified bind");
                let mut new = new;
                if let Json::Obj(m) = &mut new {
                    m.insert("gen".to_string(), Json::Int(gen));
                }
                let meaning = vec!["bind".into(), Json::Int(gen), Json::str(tid)];
                (Some(meaning), new)
            }
            Some("release")
                if e.get("tid")
                    .and_then(Json::as_str)
                    .is_some_and(|t| dead.contains(t)) =>
            {
                let proof = e.get("proof").unwrap_or(&null);
                let meaning = vec!["release".into(), part(&e, "tid"), citation(proof)];
                (
                    Some(meaning),
                    only(&e, &["kind", "gen", "tid", "header", "proof"]),
                )
            }
            Some("seal") => {
                let sl = e.get("seal").unwrap_or(&null);
                let meaning = vec![
                    "seal".into(),
                    part(sl, "gen"),
                    part(sl, "tid"),
                    part(sl, "version"),
                ];
                (Some(meaning), only(&e, &["kind", "gen", "tid", "seal"]))
            }
            Some("vote") => {
                let v = minimal_vote(e.get("vote").unwrap_or(&null));
                // Not the version (`witness.compact_evidence`): the latest version's vote of one
                // key for one transition stands for the earlier ones.
                first = -v.get("version").and_then(Json::as_int).unwrap_or(0);
                let meaning = vec![
                    "vote".into(),
                    part(&v, "witness"),
                    part(&v, "gen"),
                    part(&v, "tid"),
                ];
                (Some(meaning), obj([("kind", "vote".into()), ("vote", v)]))
            }
            _ => (None, e.clone()),
        };
        // An entry of no such kind stands for itself (an object never encodes like an array).
        let len = new.canonical().len();
        let key = meaning.map_or_else(|| new.canonical(), |m| Json::Arr(m).canonical());
        let rank = (first, len);
        match at.get(&key) {
            Some(&i) if rank < out[i].0 => out[i] = (rank, new),
            Some(_) => {}
            None => {
                at.insert(key, out.len());
                out.push((rank, new));
            }
        }
    }
    out.into_iter().map(|(_, e)| e).collect()
}

/// The evidence a STATUS for generation `gen` returns (`witness.status_auths`, SPEC §5.3): for
/// the transitions the record reports at `gen` (its binding if it is at `gen`, every candidate if
/// it is contested, and every vote it cast at `gen`, in that order, each once) the entry
/// `{gen, tid, auth}` with the owner authorisation from its own log. A transition whose
/// authorisation is not there (a checkpointed record) has no entry.
///
/// A holder reads a missing entry as "this member has no evidence" (SPEC §4 rule 3b), so neither
/// cap may be spent on what it did not ask for. The scan counts distinct transitions that consume
/// `sigil` at one of the reported generations, at most [`MAX_STATUS_SCAN`]: a handover log may
/// repeat one old authorisation any number of times in a record an earlier build adopted.
/// And when more than [`MAX_STATUS_AUTHS`] transitions have evidence, those this witness voted
/// for at `gen` are kept first.
pub fn status_auths(sigil: &str, rec: &Record, gen: i128) -> Vec<Json> {
    let contested = rec.tid.as_deref() == Some(CONTESTED);
    let reported = status_reported(
        gen,
        rec.candidates
            .iter()
            .filter(|_| contested)
            .map(|(g, t, _)| (*g, t.as_str())),
        rec.tid
            .as_deref()
            .filter(|_| !contested)
            .map(|t| (rec.gen, t)),
        rec.votes.iter().map(|v| {
            (
                v.get("gen").and_then(Json::as_int),
                v.get("tid").and_then(Json::as_str),
            )
        }),
    );
    // The cap below takes from the front: what we voted for at `gen` goes first (a stable sort).
    let mut wanted = reported.clone();
    wanted.sort_by_key(|(g, t)| {
        !rec.votes.iter().any(|v| {
            *g == gen
                && v.get("gen").and_then(Json::as_int) == Some(gen)
                && v.get("tid").and_then(Json::as_str) == Some(*t)
        })
    });
    // Each transition once, and only at a reported generation: the rest costs no place in the scan.
    let mut seen: Vec<&Json> = Vec::new();
    let binds = rec
        .log
        .iter()
        .filter(|e| e.get("kind").and_then(Json::as_str) == Some("bind"))
        .filter_map(|e| {
            let auth = e.get("auth")?;
            let header = auth.get("header")?;
            if !consumes_at(header, sigil, &wanted) || seen.contains(&header) {
                return None;
            }
            seen.push(header);
            Some(bind_key(sigil, e).zip(Some(auth)))
        });
    // Every entry found, then the cap: one too large to send takes no place under it.
    let mut found = match_evidence(&wanted, binds, MAX_STATUS_SCAN, wanted.len());
    found.retain(|(_, a)| reply_auth(sigil, a).is_some());
    found.truncate(MAX_STATUS_AUTHS);
    found.sort_by_key(|(i, _)| reported.iter().position(|k| *k == wanted[*i]));
    found
        .into_iter()
        .filter_map(|(i, a)| {
            let (g, t) = wanted[i];
            Some(obj([
                ("gen", Json::Int(g)),
                ("tid", Json::str(t)),
                ("auth", reply_auth(sigil, a)?),
            ]))
        })
        .collect()
}

/// Does `header` consume `sigil` at the generation of one of the `wanted` transitions?
fn consumes_at(header: &Json, sigil: &str, wanted: &[(i128, &str)]) -> bool {
    header
        .get("inputs")
        .and_then(Json::as_arr)
        .is_some_and(|inputs| {
            inputs.iter().any(|inp| {
                matches!(inp.as_arr().map(Vec::as_slice), Some([s, g])
                    if s.as_str() == Some(sigil)
                        && g.as_int().is_some_and(|g| wanted.iter().any(|(wg, _)| *wg == g)))
            })
        })
}

/// The transitions a STATUS for generation `gen` owes evidence for, in order, each once: every
/// candidate of a contested record (`candidates`, whatever its generation), or the binding
/// `(its generation, tid)` of another record if it is at `gen`, then every vote cast at `gen`.
/// Nothing else (SPEC §5.3).
pub fn status_reported<T: Copy + PartialEq>(
    gen: i128,
    candidates: impl IntoIterator<Item = (i128, T)>,
    binding: Option<(i128, T)>,
    votes: impl IntoIterator<Item = (Option<i128>, Option<T>)>,
) -> Vec<(i128, T)> {
    let mut wanted: Vec<(i128, T)> = Vec::new();
    let mut want = |g: i128, t: T| {
        if !wanted.contains(&(g, t)) {
            wanted.push((g, t));
        }
    };
    for (g, t) in candidates {
        want(g, t);
    }
    if let Some((g, t)) = binding {
        if g == gen {
            want(gen, t);
        }
    }
    for (vg, vt) in votes {
        if vg == Some(gen) {
            if let Some(t) = vt {
                want(gen, t);
            }
        }
    }
    wanted
}

/// The evidence for `wanted` found in a record's `bind` entries (`None`: one that binds nothing
/// readable): for each wanted transition the first entry of exactly it among the first
/// `max_scan`, at most `max` of them, as `(index in wanted, evidence)` in `wanted`'s order.
pub fn match_evidence<T: PartialEq + ?Sized, K: std::borrow::Borrow<T>, A: Clone>(
    wanted: &[(i128, &T)],
    binds: impl IntoIterator<Item = Option<((i128, K), A)>>,
    max_scan: usize,
    max: usize,
) -> Vec<(usize, A)> {
    let mut found: Vec<Option<A>> = vec![None; wanted.len()];
    let mut binds = binds.into_iter();
    let mut scanned = 0;
    while scanned < max_scan && !found.iter().all(Option::is_some) {
        let Some(bind) = binds.next() else { break };
        scanned += 1;
        if let Some(((g, t), a)) = bind {
            let t: &T = t.borrow();
            if let Some(i) = wanted.iter().position(|(wg, wt)| *wg == g && *wt == t) {
                if found[i].is_none() {
                    found[i] = Some(a);
                }
            }
        }
    }
    found
        .into_iter()
        .enumerate()
        .filter_map(|(i, a)| a.map(|a| (i, a)))
        .take(max)
        .collect()
}

/// Requests without a stamp (SPEC §5.1 step 4b), all clients together, in two budgets. First every
/// candidate's seal and authorisation are checked: a forged seal costs one or a few signature
/// verifications there (`witness.STAMPLESS_CHECK_RATE`, `STAMPLESS_CHECK_BURST`).
pub const STAMPLESS_CHECK_RATE: f64 = 32.0;
pub const STAMPLESS_CHECK_BURST: u32 = 256;
/// Only a request that passes (a quorum really signed, and the owner authorised) draws on the second,
/// for binding it (`witness.STAMPLESS_RATE`, `STAMPLESS_BURST`).
pub const STAMPLESS_RATE: f64 = 4.0;
pub const STAMPLESS_BURST: u32 = 32;
/// What one client may have refused after the witness did the work (the daemon names the
/// client): a few at once, then one a minute (`witness.STAMPLESS_FAIL_RATE`, `STAMPLESS_FAIL_BURST`).
pub const STAMPLESS_FAIL_RATE: f64 = 1.0 / 60.0;
pub const STAMPLESS_FAIL_BURST: u32 = 4;
/// A client that has had a request refused after the witness did the work (within an hour: one
/// token, refilled slowly) takes from the budget for checks only while more than the reserve is
/// in it (`witness.STAMPLESS_STANDING_RATE`, `witness.STAMPLESS_CHECK_RESERVE`, PAID_STAMPS 17).
pub const STAMPLESS_STANDING_RATE: f64 = 1.0 / 3600.0;
pub const STAMPLESS_STANDING_BURST: u32 = 1;
pub const STAMPLESS_CHECK_RESERVE: u32 = 64;

/// An unstamped request that passed [`Witness::stampless_candidate`].
struct Unstamped {
    /// The digest of its evidence.
    evidence: String,
    /// Did it take its client's good standing, to be given back if it is bound?
    stood: bool,
}
/// Seals (with their authorisation) that failed verification, remembered and not verified again.
pub const STAMPLESS_REFUSED_KEPT: usize = 4096;

/// The evidence that failed verification, oldest first.
#[derive(Default)]
struct RefusedEvidence {
    keys: HashSet<String>,
    order: VecDeque<String>,
}

impl RefusedEvidence {
    fn insert(&mut self, key: String) {
        if self.keys.insert(key.clone()) {
            self.order.push_back(key);
        }
        while self.order.len() > STAMPLESS_REFUSED_KEPT {
            if let Some(old) = self.order.pop_front() {
                self.keys.remove(&old);
            }
        }
    }
}

/// Domain of the witness's signature on its stamp-desk advertisement (`sigil/advert.py`).
pub const DESK_ADVERT_TAG: &str = "desk-advert";
/// Domain of the signature over the advertisement and a buyer's nonce.
pub const DESK_FRESH_TAG: &str = "desk-advert-fresh";
/// Validity of the advertisement, seconds. 299 (not the 300 of older witnesses) is the signed mark
/// "I answer nonces" (`sigil/advert.py`, `FRESH_ADVERT_TTL`): a buyer then insists on `desk_fresh`.
pub const DESK_ADVERT_TTL: i64 = 299;

/// What the witness signs for its advertisement: `{witness, constellation, version, stamps, desk,
/// issued, expires}` (the twin of `sigil.advert.advert_payload`).
pub fn desk_advert_payload(
    witness: &str,
    constellation: &Json,
    version: &Json,
    stamps: &Json,
    desk: &Json,
    issued: i64,
    expires: i64,
) -> Json {
    obj([
        ("witness", Json::str(witness)),
        ("constellation", constellation.clone()),
        ("version", version.clone()),
        ("stamps", stamps.clone()),
        ("desk", desk.clone()),
        ("issued", Json::Int(issued as i128)),
        ("expires", Json::Int(expires as i128)),
    ])
}

pub type Clock = Box<dyn Fn() -> i128 + Send + Sync>;

pub fn system_clock() -> Clock {
    Box::new(|| {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs() as i128)
            .unwrap_or(0)
    })
}

struct State {
    records: HashMap<String, Record>,
    /// `(cid, version)` once joined (genesis) or adopted; `None` while awaiting ADOPT.
    member: Option<(String, i128)>,
    frozen: bool,
    /// The successor charter hash we froze for (`None` with `frozen` from an older store).
    frozen_for: Option<String>,
}

impl State {
    fn active(&self) -> Option<(String, i128)> {
        if self.frozen {
            None
        } else {
            self.member.clone()
        }
    }
}

pub struct Witness {
    kp: KeyPair,
    pub pk: String,
    /// The charter registry; gossip replaces it with a longer one (copy on write).
    registry: RwLock<Arc<Registry>>,
    gossip: Mutex<GossipStore>,
    state: Mutex<State>,
    /// The FREEZE snapshot being fetched in pages (taken under `state`'s lock, never before it).
    paged: Mutex<Option<paging::Capture>>,
    stamps: Option<StampKey>,
    /// The budget for checking requests without a stamp (SPEC §5.1 step 4b), all clients together
    /// ([`STAMPLESS_CHECK_RATE`], [`STAMPLESS_CHECK_BURST`]).
    stampless_checks: RateLimiter,
    /// The budget for binding those that passed ([`STAMPLESS_RATE`], [`STAMPLESS_BURST`]).
    stampless: RateLimiter,
    /// Each client's budget for such requests that end refused after the work was done.
    stampless_failures: RateLimiter,
    /// One token per client without a refusal ([`STAMPLESS_STANDING_RATE`]).
    stampless_standing: RateLimiter,
    stampless_refused: Mutex<RefusedEvidence>,
    /// The stamp desk `/v0/info` advertises (`witnessd run --desk-config`).
    desk: Option<Json>,
    redeemed: Mutex<HashSet<String>>,
    store_format: i128,
    pub store: Arc<Store>,
    clock: Clock,
    /// Use Ed25519 batch verification for seals, death proofs and equivocation proofs.
    pub batch_verify: bool,
    /// The constellations the registry file names: only their chains are persisted.
    keep: HashSet<String>,
}

/// What a call returns, plus the store sequence its reply depends on.
pub type Outcome = (Result<Json, Error>, u64);

/// Insertion-ordered map with the reference's `dict` semantics (a later insert of a known key
/// replaces the value in place).
struct OrderedMap<K, V> {
    keys: HashMap<K, usize>,
    items: Vec<(K, V)>,
}

impl<K: std::hash::Hash + Eq + Clone, V> OrderedMap<K, V> {
    fn new() -> Self {
        OrderedMap {
            keys: HashMap::new(),
            items: Vec::new(),
        }
    }

    fn insert(&mut self, k: K, v: V) {
        match self.keys.get(&k) {
            Some(&i) => self.items[i].1 = v,
            None => {
                self.keys.insert(k.clone(), self.items.len());
                self.items.push((k, v));
            }
        }
    }
}

impl Witness {
    /// Restore a witness from its store, or join `cid` on first start, exactly like
    /// `sigil.witnessd.build_witness`: a fresh store joins version 0, and refuses to start if
    /// the constellation has rotated past it (a later version is entered only by ADOPT).
    pub fn open(
        kp: KeyPair,
        registry: Registry,
        cid: &str,
        store: Arc<Store>,
        loaded: Loaded,
        clock: Clock,
    ) -> Result<Witness, String> {
        Witness::open_with(kp, registry, cid, store, loaded, clock, false)
    }

    /// [`Witness::open`]; with `adopt`, a fresh store does not join anything and waits for
    /// ADOPT (`witnessd init-store --adopt`). A store that already joined is restored either way.
    pub fn open_with(
        kp: KeyPair,
        mut registry: Registry,
        cid: &str,
        store: Arc<Store>,
        loaded: Loaded,
        clock: Clock,
        adopt: bool,
    ) -> Result<Witness, String> {
        // Charter chains learned before the restart: the registry file may predate them.
        let keep: HashSet<String> = registry.ids().map(str::to_string).collect();
        restore_charters(&mut registry, &loaded.charters);
        if !registry.contains(cid) {
            return Err(format!("constellation {cid} is not in the registry"));
        }
        let mut setup: Vec<Entry> = Vec::new();
        let store_format = loaded
            .format
            .max(if loaded.stamp_key.is_some() { 3 } else { 0 });
        if loaded.stamp_key.is_some() && loaded.format < 3 {
            setup.push(("format".into(), String::new(), Json::Int(3)));
        }
        match &loaded.pk {
            None => setup.push(("pk".into(), String::new(), Json::str(&kp.pk))),
            Some(pk) if *pk != kp.pk => {
                return Err("store belongs to a different witness key".into())
            }
            _ => {}
        }
        let member = match loaded.member {
            Some((c, v)) if c == cid => Some((c, v)),
            Some((c, _)) => return Err(format!("store belongs to constellation {c}, not {cid}")),
            None if adopt => None,
            None => {
                let chain = registry.chain(cid);
                if !chain.iter().any(|c| c.is_member(&kp.pk)) {
                    return Err(format!(
                        "{} is not a member of {}",
                        short(&kp.pk),
                        short(cid)
                    ));
                }
                if chain.len() > 1 {
                    return Err(format!(
                        "{} has rotated past version 0: a fresh store joins a later version only by ADOPT (initialise it with init-store --adopt)",
                        short(cid)
                    ));
                }
                setup.push((
                    "member".into(),
                    String::new(),
                    Json::Arr(vec![Json::str(cid), Json::Int(0)]),
                ));
                Some((cid.to_string(), 0))
            }
        };
        if !setup.is_empty() {
            let seq = store.submit(setup);
            store.wait(seq);
        }
        let mut records = HashMap::with_capacity(loaded.records.len());
        for (s, r) in &loaded.records {
            let mut rec = Record::from_json(r).ok_or_else(|| format!("corrupt record for {s}"))?;
            // A witness from before RELEASE bound a lone candidate left it contested, having
            // used the only proof that names it. Nothing is written: the stored record gives
            // the same answer on every load, and the next change of the record stores it.
            if rec.tid.as_deref() == Some(CONTESTED) {
                bind_lone(&mut rec);
            }
            records.insert(s.clone(), rec);
        }
        Ok(Witness {
            pk: kp.pk.clone(),
            kp,
            registry: RwLock::new(Arc::new(registry)),
            gossip: Mutex::new(GossipStore::default()),
            paged: Mutex::new(None),
            state: Mutex::new(State {
                records,
                member,
                frozen: loaded.frozen,
                frozen_for: loaded.frozen_for,
            }),
            stamps: None,
            stampless_checks: RateLimiter::new(STAMPLESS_CHECK_RATE, STAMPLESS_CHECK_BURST)
                .expect("valid limit"),
            stampless: RateLimiter::new(STAMPLESS_RATE, STAMPLESS_BURST).expect("valid limit"),
            stampless_failures: RateLimiter::new(STAMPLESS_FAIL_RATE, STAMPLESS_FAIL_BURST)
                .expect("valid limit"),
            stampless_standing: RateLimiter::new(STAMPLESS_STANDING_RATE, STAMPLESS_STANDING_BURST)
                .expect("valid limit"),
            stampless_refused: Mutex::default(),
            desk: None,
            redeemed: Mutex::new(loaded.stamps),
            store_format,
            store,
            clock,
            batch_verify: false,
            keep,
        })
    }

    /// Require a stamp with every SPEND, sold by this key (`witnessd run --stamps`).
    pub fn with_stamps(mut self, key: StampKey) -> Witness {
        self.stamps = Some(key);
        self.store_format = 3;
        self
    }

    /// Replace the budget for checking unstamped seal requests (tests).
    pub fn with_stampless_check_limit(mut self, limit: RateLimiter) -> Witness {
        self.stampless_checks = limit;
        self
    }

    /// Replace the budget for binding unstamped seal requests (tests).
    pub fn with_stampless_limit(mut self, limit: RateLimiter) -> Witness {
        self.stampless = limit;
        self
    }

    /// Replace the budget of one client's refused unstamped requests (tests).
    pub fn with_stampless_failure_limit(mut self, limit: RateLimiter) -> Witness {
        self.stampless_failures = limit;
        self
    }

    /// Replace the record of which clients have had a request refused (tests).
    pub fn with_stampless_standing_limit(mut self, standing: RateLimiter) -> Witness {
        self.stampless_standing = standing;
        self
    }

    /// Advertise a stamp desk in `/v0/info` (`witnessd run --desk-config`).
    pub fn with_desk(mut self, desk: Json) -> Witness {
        self.desk = Some(desk);
        self
    }

    pub fn now(&self) -> i128 {
        (self.clock)()
    }

    pub fn frozen(&self) -> bool {
        self.state.lock().expect("state lock").frozen
    }

    /// The constellation joined or adopted (`None` while awaiting ADOPT).
    pub fn cid(&self) -> Option<String> {
        self.state
            .lock()
            .expect("state lock")
            .member
            .as_ref()
            .map(|m| m.0.clone())
    }

    pub fn version(&self) -> Option<i128> {
        self.state
            .lock()
            .expect("state lock")
            .member
            .as_ref()
            .map(|m| m.1)
    }

    /// The current charter registry (a snapshot: gossip may replace it later).
    pub fn registry(&self) -> Arc<Registry> {
        self.registry.read().expect("registry lock").clone()
    }

    pub fn stamp_key(&self) -> Option<&StampKey> {
        self.stamps.as_ref()
    }

    fn vote(&self, cid: &str, version: i128, sigil: &str, gen: i128, tid: &str, now: i128) -> Json {
        let mut v = obj([
            ("constellation", Json::str(cid)),
            ("version", Json::Int(version)),
            ("witness", Json::str(&self.pk)),
            ("sigil", Json::str(sigil)),
            ("gen", Json::Int(gen)),
            ("tid", Json::str(tid)),
            ("time", Json::Int(now)),
        ]);
        let sig = self
            .kp
            .sign("vote", &vote_payload(&v).expect("complete vote"));
        if let Json::Obj(m) = &mut v {
            m.insert("sig".into(), Json::Str(sig));
        }
        v
    }

    /// Queue `rec` as the sigil's record; a `stamp` redeemed by the request that made it goes in
    /// the *same* batch, so a crash leaves both durable or neither (a stamp is never burned
    /// without the vote it paid for, docs/WIRE.md "Stamps").
    fn persist(&self, sigil: &str, rec: &Record, stamp: Option<String>) -> u64 {
        let mut entries: Vec<Entry> = vec![("record".into(), sigil.to_string(), rec.to_json())];
        #[cfg(feature = "failpoints")]
        if crate::failpoint::mutant("nopersist_records") {
            entries.clear(); // votes and bindings live in memory only
        }
        entries.extend(stamp.filter(|_| keep_stamp_burns()).map(stamp_entry));
        self.store.submit(entries)
    }

    /// `StampMint.redeem` (the caller persists the serial).
    fn redeem(&self, key: &StampKey, stamp: Option<&Json>) -> Option<String> {
        let stamp = stamp.filter(|s| s.as_obj().is_some())?;
        let serial = stamp.get("serial")?.as_str()?;
        if self.redeemed.lock().expect("stamp lock").contains(serial) || !key.verify(stamp) {
            return None;
        }
        // Verified outside the lock: of two concurrent redemptions only one inserts.
        self.redeemed
            .lock()
            .expect("stamp lock")
            .insert(serial.to_string())
            .then(|| serial.to_string())
    }

    /// SPEND (SPEC §5.1). `req` carries sigil, header, home, lock, salt, unlock, [stamp],
    /// [mirror]: in a version with a successor committee, a vote is created only with mirror
    /// acks from a quorum of the committee (SPEC §5.5).
    pub fn spend(&self, req: &Json) -> Outcome {
        self.spend_for(req, None)
    }

    /// [`Witness::spend`] for a request from `client` (a rate-limiting daemon's key for it), which
    /// is charged for unstamped seal requests that cost work and end refused (SPEC §5.1 step 4b).
    pub fn spend_for(&self, req: &Json, client: Option<&str>) -> Outcome {
        let r = self.spend_inner(req, client);
        (r, self.store.last_submitted())
    }

    fn spend_inner(&self, req: &Json, client: Option<&str>) -> Result<Json, Error> {
        let Some((cid, version)) = self.state.lock().expect("state lock").active() else {
            return rejected("witness not active");
        };
        if req.as_obj().is_none() {
            return rejected("malformed request");
        }
        // A stamp is redeemed (in memory, once) before anything else is checked: a refused request
        // still burns it. Its burn is made durable together with the vote it paid for when there
        // is one (`persist`), and alone otherwise, below. Either way before any reply leaves.
        let mut stamp: Option<String> = None;
        // The one request taken without a stamp (SPEC §5.1 step 4b): it carries none and would
        // newly bind on the evidence of a full-quorum seal, which `spend_body` then verifies.
        let mut stampless: Option<Unstamped> = None;
        if let Some(key) = &self.stamps {
            match self.redeem(key, req.get("stamp")) {
                Some(serial) => {
                    crate::failpoint!("witness:stamp_redeemed");
                    #[cfg(feature = "failpoints")]
                    if crate::failpoint::mutant("stamp_split") {
                        // The old order: the burn in a batch of its own, before the vote's.
                        self.store.submit(vec![stamp_entry(serial)]);
                    } else {
                        stamp = Some(serial);
                    }
                    #[cfg(not(feature = "failpoints"))]
                    {
                        stamp = Some(serial);
                    }
                }
                None if matches!(req.get("stamp"), None | Some(Json::Null)) => {
                    stampless = self.stampless_candidate(req, &cid, version, client)?;
                    if stampless.is_none() {
                        return rejected("missing or spent stamp");
                    }
                }
                None => return rejected("missing or spent stamp"),
            }
        }
        let evidence = stampless.as_ref().map(|s| s.evidence.as_str());
        let out = self.spend_body(req, &cid, version, &mut stamp, evidence);
        if let (Some(s), Ok(_), Some(c)) = (&stampless, &out, client) {
            self.stampless_failures.refund(c); // success costs the client nothing
            if s.stood {
                self.stampless_standing.refund(c);
            }
        }
        if let Some(serial) = stamp.filter(|_| keep_stamp_burns()) {
            self.store.submit(vec![stamp_entry(serial)]); // no new vote: the burn stands alone
        }
        out
    }

    fn spend_body(
        &self,
        req: &Json,
        cid: &str,
        version: i128,
        stamp: &mut Option<String>,
        evidence: Option<&str>,
    ) -> Result<Json, Error> {
        let stampless = evidence.is_some();
        let refuse_evidence = || {
            // It failed a check that depends on the request and our version's charter alone.
            if let Some(key) = evidence {
                let mut refused = self.stampless_refused.lock().expect("evidence lock");
                refused.insert(key.to_string());
            }
        };
        let (cid, version) = (cid.to_string(), version);
        let null = Json::Null;
        let sigil_v = req.get("sigil").unwrap_or(&null);
        if req.get("home").and_then(Json::as_str) != Some(cid.as_str()) {
            return rejected("sigil does not live here");
        }
        let auth = obj(["home", "lock", "salt", "unlock", "header"]
            .map(|k| (k, req.get(k).cloned().unwrap_or(Json::Null))));
        if auth.canonical().len() > MAX_AUTH_BYTES {
            return rejected("authorisation too large");
        }
        let now = self.now();
        // One evaluation against our clock suffices: the lock language is monotone, so a lock
        // satisfied at `now` is satisfied with time conditions ignored (the reference checks both).
        let (gen, tid) = match authorises(sigil_v, &auth, Some(now), self.batch_verify)? {
            Some(b) => b,
            None => {
                return match authorises(sigil_v, &auth, None, self.batch_verify)? {
                    Some(_) => rejected("lock not satisfied now"),
                    None => {
                        refuse_evidence();
                        rejected("malformed request or lock not satisfied")
                    }
                };
            }
        };
        let sigil = sigil_v.as_str().expect("authorised sigil is a string");
        let expires = auth
            .get("unlock")
            .and_then(|u| u.get("expires"))
            .and_then(Json::as_int)
            .expect("checked");
        // Mirror before vote (SPEC §5.5): with a successor committee, a vote is only created with
        // acks from a quorum of it, so any succession inherits the binding. The acks are checked
        // here, outside the lock (at most one signature per member); the verdict is used below
        // only if a vote must be created. Our version's charter never changes, so neither does
        // its committee. Without our own charter (a registry older than our store) we cannot
        // tell whether acks are needed: `None`, and no vote is created at all.
        let gate: Option<Option<bool>> = self.registry().charter(&cid, version).map(|c| {
            c.successor.as_ref().map(|k| {
                acked_by(
                    req.get("mirror"),
                    &k.committee,
                    &cid,
                    version,
                    sigil,
                    gen,
                    &tid,
                )
                .len()
                    >= quorum(k.committee.len())
            })
        });

        // SPEC §5.1 step 4a: a valid seal of this very transition lets an unbound member bind on an
        // expired authorisation. Checked here, outside the lock, and only when it could matter.
        // Without a stamp (step 4b) the seal is required whether or not the authorisation expired.
        let needs_seal = now > expires || stampless;
        // A seal also outranks the veto of a certificate we hold (SPEC §5.8).
        let holds_cert = self
            .state
            .lock()
            .expect("state lock")
            .records
            .get(sigil)
            .is_some_and(|r| certs_of(&r.log) > 0);
        let late_ok =
            (needs_seal || holds_cert) && self.sealed_for(req, &cid, version, sigil, gen, &tid);
        if stampless && !late_ok {
            refuse_evidence();
        }

        // The vote is fully determined by (membership, sigil, gen, tid, now), so sign it before
        // taking the lock; it is only used (and only ever leaves) if the record logic says so.
        let fresh = self.vote(&cid, version, sigil, gen, &tid, now);

        let mut st = self.state.lock().expect("state lock");
        if st.active().as_ref() != Some(&(cid.clone(), version)) {
            return rejected("witness not active"); // frozen (or re-membered) since we looked
        }
        // Fast path: already bound here at this generation (a repeated request, or a conflict).
        if let Some(r) = st.records.get(sigil) {
            if gen == r.gen {
                match (&r.tid, &r.vote) {
                    (Some(t), _) if *t != tid => return Err(Error::Conflict(r.vote.clone())),
                    (Some(_), Some(v)) => return Ok(v.clone()),
                    _ => {}
                }
            }
        }
        if let Some(r) = st.records.get(sigil).filter(|r| r.settled != 0) {
            // Its transition is complete (SPEC §5.7): never a new vote, only the one we hold.
            if r.gen == gen && r.tid.as_deref() == Some(tid.as_str()) {
                if let Some(v) = &r.vote {
                    return Ok(v.clone());
                }
            }
            if r.tid.as_deref() != Some(tid.as_str()) {
                return Err(Error::Conflict(r.vote.clone()));
            }
            return rejected("sigil consumed: its transition is complete");
        }
        let mut rec = st.records.get(sigil).cloned().unwrap_or_default();
        if gen < rec.gen {
            return rejected("stale generation");
        }
        if gen > rec.gen {
            if rec.tid.is_some() {
                return rejected("bound at an earlier generation; release it first");
            }
            rec.gen = gen; // we never voted at the skipped generations: abstaining is safe
        }
        if rec.tid.is_none() {
            // Never *newly* bind on an expired authorisation (unless a seal of this very
            // transition shows it complete, SPEC §5.1 step 4a).
            if needs_seal && !late_ok {
                return rejected(if stampless {
                    "missing or spent stamp"
                } else {
                    "authorisation expired"
                });
            }
            // Each new binding is at a higher generation than the last, so this bounds the
            // bindings one sigil can collect. It reads our own counter, not the log: ADOPT
            // evidence can hold junk entries, but cannot raise a generation without the
            // owner's signature or a valid death proof.
            if gen >= MAX_GEN {
                return rejected("generation limit reached for this sigil");
            }
            rec.tid = Some(tid.clone());
            rec.header = auth.get("header").cloned();
            rec.log.push(obj([
                ("kind", "bind".into()),
                ("gen", Json::Int(gen)),
                ("auth", auth.clone()),
            ]));
        }
        if rec.tid.as_deref() != Some(tid.as_str()) {
            return Err(Error::Conflict(rec.vote.clone()));
        }
        if rec.vote.is_none() && rec.abstain {
            return rejected("this key already voted for another transition at this generation");
        }
        if rec.vote.is_none() {
            // The veto (SPEC §5.8): never a new vote for what a certificate we carry released.
            let (refuse, record) = vetoed(sigil, &rec.log, gen, &tid, expires);
            if refuse && !late_ok {
                return rejected("released by a certificate we hold");
            }
            if record {
                rec.log.push(obj([
                    ("kind", "bind".into()),
                    ("gen", Json::Int(gen)),
                    ("auth", auth),
                ]));
            }
            // Nothing is persisted on refusal.
            match gate {
                None => return rejected("own charter version unknown"),
                Some(Some(false)) => {
                    return rejected("needs mirror acks from a quorum of the successor committee")
                }
                _ => {}
            }
            rec.vote = Some(fresh.clone());
            rec.votes.push(fresh);
        }
        // Past the fast path the record always changed (new binding, new generation or new vote).
        let vote = rec.vote.clone().expect("vote set");
        self.persist(sigil, &rec, stamp.take()); // durable before the vote leaves (the caller waits)
        st.records.insert(sigil.to_string(), rec);
        Ok(vote)
    }

    /// May this unstamped request be bound (`Witness._stampless_candidate`)? Cheapest checks first.
    /// Without any signature: the seal is shaped like a quorum of distinct members of our version
    /// sealing exactly the request's transition, the sigil is unbound here, and the same evidence has
    /// not failed before. Then, against the client's budget for failures and the budget for checks: a
    /// quorum of the seal's signatures, then the owner's authorisation (a client with a refusal in
    /// the last hour only while more than the reserve is in the budget for checks). Only a request that passes both
    /// takes a token from the budget for binding.
    fn stampless_candidate(
        &self,
        req: &Json,
        cid: &str,
        version: i128,
        client: Option<&str>,
    ) -> Result<Option<Unstamped>, Error> {
        let Some(seal) = req.get("seal").filter(|s| matches!(s, Json::Obj(_))) else {
            return Ok(None);
        };
        let Some(sigil_v) = req.get("sigil") else {
            return Ok(None);
        };
        let Some(sigil) = sigil_v.as_str() else {
            return Ok(None);
        };
        if req.get("home").and_then(Json::as_str) != Some(cid) {
            return Ok(None);
        }
        let registry = self.registry();
        let (Some(charter), Some(votes), Some(gen)) = (
            registry.charter(cid, version),
            seal.get("votes").and_then(Json::as_arr),
            seal.get("gen").and_then(Json::as_int),
        ) else {
            return Ok(None);
        };
        let n = charter.witnesses.len();
        if votes.len() < quorum(n) || votes.len() > n {
            return Ok(None);
        }
        let mut names = HashSet::new();
        for v in votes {
            match v.get("witness").and_then(Json::as_str) {
                Some(pk) if charter.is_member(pk) && names.insert(pk) => {}
                _ => return Ok(None),
            }
        }
        if seal.get("constellation").and_then(Json::as_str) != Some(cid)
            || seal.get("version").and_then(Json::as_int) != Some(version)
            || seal.get("sigil").and_then(Json::as_str) != Some(sigil)
        {
            return Ok(None);
        }
        let unbound = self
            .state
            .lock()
            .expect("state lock")
            .records
            .get(sigil)
            .is_none_or(|r| r.settled == 0 && r.tid.is_none() && gen >= r.gen);
        if !unbound {
            return Ok(None); // no new binding to make: what we hold is free to read (STATUS)
        }
        let auth = obj(["home", "lock", "salt", "unlock", "header"]
            .map(|k| (k, req.get(k).cloned().unwrap_or(Json::Null))));
        if auth.canonical().len() > MAX_AUTH_BYTES {
            return Ok(None);
        }
        let tid = auth.get("header").map(transition_id);
        if tid.as_deref() != seal.get("tid").and_then(Json::as_str)
            || seal.canonical().len() > MAX_SEAL_BYTES
        {
            return Ok(None);
        }
        let key = digest(
            "stampless-evidence",
            &Json::Arr(vec![auth.clone(), seal.clone()]),
        );
        let refused = self.stampless_refused.lock().expect("evidence lock");
        if refused.keys.contains(&key) {
            return Ok(None); // it failed before and always will: a hash, not a verification
        }
        drop(refused);
        if client.is_some_and(|c| self.stampless_failures.admit(c) != 0) {
            return Ok(None);
        }
        // Good standing is taken now and given back with the failure token: unless this request
        // is refused.
        let stood = client.is_some_and(|c| self.stampless_standing.admit(c) == 0);
        let keep = if client.is_some() && !stood {
            STAMPLESS_CHECK_RESERVE
        } else {
            0
        };
        let no_work = || {
            if let Some(c) = client {
                self.stampless_failures.refund(c); // no work is done for this client
                if stood {
                    self.stampless_standing.refund(c);
                }
            }
        };
        if self.stampless_checks.admit_keeping("", keep) != 0 {
            no_work();
            return Ok(None);
        }
        let refuse = || {
            let mut refused = self.stampless_refused.lock().expect("evidence lock");
            refused.insert(key.clone()); // the client stays charged
        };
        // The seal before the authorisation: forging one costs nothing, and the first bad signatures
        // end it, while an authorisation can name many keys of the sender's own.
        if !quorum_signed(seal, quorum(n)) {
            refuse();
            return Ok(None);
        }
        if authorises(sigil_v, &auth, None, self.batch_verify)?.is_none() {
            refuse();
            return rejected("malformed request or lock not satisfied");
        }
        if self.stampless.admit("") != 0 {
            no_work();
            return Ok(None);
        }
        Ok(Some(Unstamped {
            evidence: key,
            stood,
        }))
    }

    /// Does `req.seal` show `(sigil, gen, tid)` sealed by a quorum of our own charter version
    /// (`Witness._sealed_for`)? A plain valid seal (no vote is discounted), of this
    /// constellation and version, for exactly this transition; anything else is no evidence.
    fn sealed_for(
        &self,
        req: &Json,
        cid: &str,
        version: i128,
        sigil: &str,
        gen: i128,
        tid: &str,
    ) -> bool {
        let Some(seal) = req.get("seal").filter(|s| matches!(s, Json::Obj(_))) else {
            return false;
        };
        if seal.canonical().len() > MAX_SEAL_BYTES {
            return false;
        }
        seal_names(seal, cid, version, sigil, gen, tid)
            && verify_seal(seal, &self.registry(), &HashSet::new(), self.batch_verify)
    }

    /// RELEASE (SPEC §5.2): abandon the binding if `proof` shows it can never be sealed. A
    /// CONTESTED record drops each candidate that `proof` kills, and is released once none is
    /// left.
    /// EXPIRE, first half (`witness.unheld`, SPEC §5.8): our statement for a release certificate. The
    /// request's authorisation has expired by our clock and we hold no binding, candidate or vote of its
    /// transition. A frozen witness signs it only for a request that says `retired_ok` (it never votes in
    /// this version again); it stores no certificate, since its snapshot may already be handed over.
    pub fn unheld(&self, req: &Json) -> Outcome {
        let r = self.unheld_inner(req);
        (r, self.store.last_submitted())
    }

    fn unheld_inner(&self, req: &Json) -> Result<Json, Error> {
        // A request that says `retired_ok` is answered frozen or not.
        let ok = retired_ok(req);
        let serving = |st: &State| if ok { st.member.clone() } else { st.active() };
        let Some((cid, version)) = serving(&self.state.lock().expect("state lock")) else {
            return rejected("witness not active");
        };
        // Verified outside the lock (owner signatures).
        let (sigil, gen, tid, expires) =
            release_request(req, &cid, version, &self.clock, self.batch_verify)?;
        let st = self.state.lock().expect("state lock");
        if serving(&st) != Some((cid.clone(), version)) {
            return rejected("witness not active");
        }
        if let Some(rec) = st.records.get(&sigil) {
            let key = Some((gen, tid.clone()));
            if (rec.gen == gen && rec.tid.as_deref() == Some(tid.as_str()))
                || rec.candidates.iter().any(|c| c.0 == gen && c.1 == tid)
                || rec.votes.iter().any(|v| vote_key(v) == key)
                || ever_bound(&sigil, &rec.log, gen, &tid)
            {
                return rejected("this witness holds the binding");
            }
        }
        let body = release_payload(&cid, version, &sigil, gen, &tid, expires);
        Ok(obj([
            ("witness", Json::str(&self.pk)),
            ("sig", Json::str(self.kp.sign(RELEASE_WITNESS, &body))),
        ]))
    }

    /// EXPIRE, second half (`witness.expire`): keep a release certificate of our version in `sigil`'s
    /// log, so every handover carries it.
    pub fn expire(&self, sigil: &Json, cert: &Json) -> Outcome {
        let r = self.expire_inner(sigil, cert);
        (r, self.store.last_submitted())
    }

    fn expire_inner(&self, sigil: &Json, cert: &Json) -> Result<Json, Error> {
        let Some((cid, version)) = self.state.lock().expect("state lock").active() else {
            return rejected("witness not active");
        };
        if cert.canonical().len() > MAX_CERT_BYTES {
            return rejected("release certificate too large");
        }
        let registry = self.registry();
        let key = sigil
            .as_str()
            .and_then(|s| release_cert_key(s, cert, &cid, &registry).map(|k| (s, k)));
        let Some((sigil, (gen, tid, expires))) = key else {
            return rejected("invalid release certificate");
        };
        if cert.get("version").and_then(Json::as_int) != Some(version) {
            return rejected("invalid release certificate");
        }
        let mut st = self.state.lock().expect("state lock");
        if st.active() != Some((cid, version)) {
            return rejected("witness not active");
        }
        let mut rec = st.records.get(sigil).cloned().unwrap_or_default();
        if covered(&rec.log, gen, &tid, expires, is_final(cert), version) {
            return Ok(Json::Bool(true));
        }
        with_certificate(&mut rec.log, cert, gen, &tid, expires)?;
        self.persist(sigil, &rec, None); // durable before the holder forgets its pledge
        st.records.insert(sigil.to_string(), rec);
        Ok(Json::Bool(true))
    }

    /// `witness.receipt` (SPEC §5.8): store a bare release certificate and sign that we did, one signature
    /// of a final one.
    pub fn receipt(&self, sigil: &Json, cert: &Json) -> Outcome {
        let r = self.receipt_inner(sigil, cert);
        (r, self.store.last_submitted())
    }

    fn receipt_inner(&self, sigil: &Json, cert: &Json) -> Result<Json, Error> {
        if cert.as_obj().is_none_or(|m| m.contains_key("stored")) {
            return rejected("invalid release certificate");
        }
        self.expire_inner(sigil, cert)?;
        // As `witness.receipt`: no receipt for a binding our log ever held.
        {
            let st = self.state.lock().expect("state lock");
            let held = sigil.as_str().and_then(|s| Some((s, st.records.get(s)?)));
            let named = cert
                .get("gen")
                .and_then(Json::as_int)
                .zip(cert.get("tid").and_then(Json::as_str));
            if let (Some((s, rec)), Some((gen, tid))) = (held, named) {
                if ever_bound(s, &rec.log, gen, tid) {
                    return rejected("this witness holds the binding");
                }
            }
        }
        let Some((cid, _)) = self.state.lock().expect("state lock").active() else {
            return rejected("witness not active");
        };
        let body = stored_payload(&cid, sigil, cert);
        Ok(obj([
            ("witness", Json::str(&self.pk)),
            ("sig", Json::str(self.kp.sign(STORED_WITNESS, &body))),
        ]))
    }

    pub fn release(&self, sigil: &Json, proof: &Json) -> Outcome {
        let r = self.release_inner(sigil, proof);
        (r, self.store.last_submitted())
    }

    fn release_inner(&self, sigil: &Json, proof: &Json) -> Result<Json, Error> {
        let snapshot = {
            let st = self.state.lock().expect("state lock");
            if st.active().is_none() {
                return rejected("witness not active");
            }
            if matches!(sigil, Json::Arr(_) | Json::Obj(_)) {
                return Err(Error::BadRequest("unhashable sigil".into()));
            }
            let Some(s) = sigil.as_str() else {
                return rejected("nothing to release");
            };
            match st.records.get(s) {
                Some(r) if r.tid.is_some() && r.settled != 0 => {
                    return rejected("sigil consumed: its transition is complete")
                }
                Some(r) if r.tid.is_some() => r.clone(),
                _ => return rejected("nothing to release"),
            }
        };
        if proof.canonical().len() > MAX_PROOF_BYTES {
            return rejected("death proof too large");
        }
        let sigil = sigil.as_str().expect("checked");
        let registry = self.registry();
        let member = self.state.lock().expect("state lock").active();
        let version = member.as_ref().map_or(0, |(_, v)| *v); // 0: no certificate drops
        let home = member.map(|(c, _)| c);
        // Verify against the snapshot, outside the lock, then re-check the record is unchanged.
        let contested = snapshot.tid.as_deref() == Some(CONTESTED);
        let killed: Vec<Candidate> = if contested {
            snapshot
                .candidates
                .iter()
                .filter(|(_, t, h)| proves_dead(h, t, proof, &registry, self.batch_verify))
                .cloned()
                .collect()
        } else {
            let header = snapshot.header.clone().unwrap_or(Json::Null);
            let tid = snapshot.tid.clone().expect("bound");
            if proves_dead(&header, &tid, proof, &registry, self.batch_verify) {
                vec![(snapshot.gen, tid, header)]
            } else {
                vec![]
            }
        };
        let sealed = if contested {
            sealed_candidate(
                &snapshot,
                &killed,
                proof,
                sigil,
                home.as_deref(),
                &registry,
                self.batch_verify,
            )
        } else {
            None
        };
        if killed.is_empty() && sealed.is_none() {
            return rejected("invalid death proof");
        }
        let mut st = self.state.lock().expect("state lock");
        if st.active().is_none() {
            return rejected("witness not active");
        }
        let mut rec = match st.records.get(sigil) {
            Some(r)
                if r.gen == snapshot.gen
                    && r.tid == snapshot.tid
                    && r.candidates == snapshot.candidates
                    && r.settled == 0 =>
            {
                r.clone()
            }
            _ => return rejected("record changed; retry"),
        };
        if contested {
            for (g, t, h) in &killed {
                rec.log.push(release_entry(*g, t, h.clone(), proof));
            }
            rec.candidates.retain(|c| !killed.contains(c));
            // We never vote while contested, so the generation can rise as each candidate
            // dies; once none is left we sit past all of them, unbound.
            let outcome = release_outcome(
                rec.gen,
                killed.iter().map(|(g, _, _)| *g),
                sealed,
                // The proofs left one live binding, the top of the evidence: what ADOPT would
                // have made of the same evidence together with these releases (SPEC §5.4), so
                // bind to it. Otherwise a record contested by a release that was never mirrored
                // could never be voted on again, though nothing is left to contest.
                // The record alone shows it (``lone_candidate``), or its log does (``lone_survivor``:
                // a verified seal settles a dead sibling at the candidate's generation).
                || {
                    let gen = after_kills(rec.gen, killed.iter().map(|(g, _, _)| *g));
                    lone_candidate(&rec, gen).or_else(|| {
                        lone_survivor(
                            &rec,
                            home.as_deref(),
                            &registry,
                            self.batch_verify,
                            &self.pk,
                            sigil,
                            version,
                        )
                    })
                },
                rec.candidates.is_empty(),
                rec.votes
                    .iter()
                    .filter_map(|v| v.get("gen").and_then(Json::as_int)),
            );
            let bind = match outcome {
                Release::Sealed((g, t, h)) => {
                    // The one candidate left is sealed at its generation (by any version of our
                    // home), so no other tid can ever be sealed there (SPEC §8 Lemma 1): bind
                    // to it. Voting it again creates no second seal.
                    rec.log.push(obj([
                        ("kind", "seal".into()),
                        ("gen", Json::Int(g)),
                        ("tid", Json::str(&t)),
                        ("seal", proof.get("seal").cloned().unwrap_or(Json::Null)),
                    ]));
                    Some((g, t, h))
                }
                Release::Lone(c) => Some(c),
                Release::Unbound(g) => {
                    rec.tid = None;
                    rec.gen = g;
                    None
                }
                Release::Contested(g) => {
                    rec.gen = g;
                    None
                }
            };
            if let Some((g, t, h)) = bind {
                rec.abstain = voted_other(&rec, g, &t);
                rec.gen = g;
                rec.tid = Some(t);
                rec.header = Some(h);
                rec.candidates.clear();
            }
        } else {
            let (g, t, h) = killed.into_iter().next().expect("one");
            rec.log.push(release_entry(g, &t, h, proof));
            rec.gen += 1;
            rec.tid = None;
            rec.header = None;
            rec.vote = None;
            rec.abstain = false;
        }
        let gen = rec.gen;
        self.persist(sigil, &rec, None);
        st.records.insert(sigil.to_string(), rec);
        Ok(Json::Int(gen))
    }

    /// SETTLE (SPEC §5.7): `cert` shows a transition complete; settle every input that lives
    /// here. From then on we never vote on those sigils again (except to hand back a vote we
    /// already hold for exactly that binding) and never release them: abstention, safe whatever
    /// the certificate says. It is checked so that we never settle a sigil whose transition could
    /// still die. Logs are kept for the next handover until a checkpoint covers the sigil.
    pub fn settle(&self, cert: &Json) -> Outcome {
        let r = self.settle_inner(cert);
        (r, self.store.last_submitted())
    }

    fn settle_inner(&self, cert: &Json) -> Result<Json, Error> {
        let Some((cid, _)) = self.state.lock().expect("state lock").active() else {
            return rejected("witness not active");
        };
        if cert.canonical().len() > MAX_SETTLE_BYTES {
            return rejected("settlement too large");
        }
        let Some((tid, inputs)) = parse_settlement(cert) else {
            return rejected("invalid settlement certificate");
        };
        let mine: Vec<(String, i128)> = inputs
            .iter()
            .filter(|i| i.2 == cid)
            .map(|i| (i.0.clone(), i.1))
            .collect();
        if mine.is_empty() {
            return rejected("no input of this transition lives here");
        }
        // SETTLE never changes a binding: only a record we hold bound to exactly (g, tid).
        let held: Vec<(String, i128)> = {
            let st = self.state.lock().expect("state lock");
            mine.iter()
                .filter(|(s, g)| {
                    st.records
                        .get(s)
                        .is_some_and(|r| r.gen == *g && r.tid.as_deref() == Some(tid.as_str()))
                })
                .cloned()
                .collect()
        };
        if held.is_empty() {
            return rejected("this witness holds no binding of this transition");
        }
        let registry = self.registry();
        // Every seal from its home's current version: retired keys cannot complete a transition.
        let current = |home: &str, seal: &Json| {
            let latest = registry.chain(home).last().map(|c| c.version);
            latest.is_some() && seal.get("version").and_then(Json::as_int) == latest
        };
        if !inputs.iter().all(|(_, _, home, seal)| current(home, seal)) {
            return rejected("a seal is not from its home's current charter version");
        }
        if !inputs
            .iter()
            .all(|(_, _, _, seal)| verify_seal(seal, &registry, &HashSet::new(), self.batch_verify))
        {
            return rejected("invalid settlement certificate");
        }
        let mut st = self.state.lock().expect("state lock");
        if st.active().map(|(c, _)| c).as_deref() != Some(cid.as_str()) {
            return rejected("witness not active");
        }
        let mut changed: Vec<(String, Record)> = Vec::new();
        for (s, g) in &held {
            let Some(r) = st.records.get(s) else { continue };
            if r.settled != 0
                || r.gen != *g
                || r.tid.as_deref() != Some(tid.as_str())
                || changed.iter().any(|(c, _)| c == s)
            {
                continue;
            }
            let mut rec = r.clone();
            rec.settled = SETTLED;
            changed.push((s.clone(), rec));
        }
        if !changed.is_empty() {
            let mut entries: Vec<Entry> = vec![format_entry(self.store_format)];
            entries.extend(
                changed
                    .iter()
                    .map(|(s, r)| ("record".to_string(), s.clone(), r.to_json())),
            );
            self.store.submit(entries);
            for (s, r) in changed {
                st.records.insert(s, r);
            }
        }
        let mut out: Vec<String> = held.into_iter().map(|(s, _)| s).collect();
        out.sort();
        Ok(obj([(
            "settled",
            Json::Arr(out.into_iter().map(Json::Str).collect()),
        )]))
    }

    /// SETTLED (SPEC §5.7, an operator call): `{settled, checkpointed}`, our settled and
    /// checkpointed records as `[sigil, gen, tid]`, sorted.
    pub fn settled_records(&self) -> Json {
        let st = self.state.lock().expect("state lock");
        let mut keys: Vec<&String> = st
            .records
            .iter()
            .filter(|(_, r)| r.settled != 0)
            .map(|(s, _)| s)
            .collect();
        keys.sort();
        let (mut settled, mut checkpointed) = (Vec::new(), Vec::new());
        for s in keys {
            let r = &st.records[s];
            let e = Json::Arr(vec![Json::str(s), Json::Int(r.gen), r.tid.clone().into()]);
            if r.settled == SETTLED {
                settled.push(e);
            } else {
                checkpointed.push(e);
            }
        }
        obj([
            ("settled", Json::Arr(settled)),
            ("checkpointed", Json::Arr(checkpointed)),
        ])
    }

    /// HANDOVER_SIZE (`witness.handover_size`, an operator call): what FREEZE would hand over, leaving
    /// out `checkpoint`'s sigils, without freezing: `{sigils, bytes, vote_bytes, retired}`.
    pub fn handover_size(&self, checkpoint: Option<&Json>) -> Outcome {
        let st = self.state.lock().expect("state lock");
        let Some((own, _)) = st.member.as_ref() else {
            return (rejected("witness not active"), 0);
        };
        let mut size = HandoverSize::new(checkpoint);
        let size = match size.as_mut() {
            Ok(s) => s,
            Err(e) => return (Err(e.clone()), 0),
        };
        for (sigil, r) in st.records.iter() {
            let votes: Vec<Json> = r
                .votes
                .iter()
                .map(|v| obj([("kind", "vote".into()), ("vote", v.clone())]))
                .collect();
            size.add(sigil, r.log.iter().chain(votes.iter()));
        }
        (Ok(size.reply(st.frozen, own)), self.store.last_submitted())
    }

    /// STATUS without evidence: `{gen, tid, votes, version, frozen}` (a request with no `gen`).
    pub fn status(&self, sigil: &Json) -> Outcome {
        self.status_at(sigil, None)
    }

    /// STATUS (SPEC §5.3): `{gen, tid, votes, version, frozen}`; with `gen` also `auths`, the
    /// owner authorisations behind what is reported at that generation ([`status_auths`]). A `gen`
    /// that is null counts as absent; any other value that is not an integer in `[0, 2**62)` is a bad request.
    pub fn status_at(&self, sigil: &Json, gen: Option<&Json>) -> Outcome {
        if matches!(sigil, Json::Arr(_) | Json::Obj(_)) {
            return (Err(Error::BadRequest("unhashable sigil".into())), 0);
        }
        let gen = match gen {
            None | Some(Json::Null) => None,
            Some(Json::Int(g)) if (0..(1i128 << 62)).contains(g) => Some(*g),
            Some(_) => {
                return (
                    Err(Error::BadRequest(
                        "gen must be an integer below 2**62".into(),
                    )),
                    0,
                )
            }
        };
        let st = self.state.lock().expect("state lock");
        // A witness that has not joined (awaiting ADOPT) answers nothing (witness.py status).
        if st.member.is_none() {
            return (Err(Error::Rejected("witness not active".into())), 0);
        }
        // Our version and frozen flag travel with every answer, so a wallet whose view of the
        // home is behind never reads "unbound" from a version that handed over (SPEC §4 rule 3).
        let rec = sigil.as_str().and_then(|s| st.records.get(s));
        let mut out = match rec {
            None => obj([
                ("gen", Json::Int(0)),
                ("tid", Json::Null),
                ("votes", Json::Arr(vec![])),
            ]),
            Some(r) => obj([
                ("gen", Json::Int(r.gen)),
                ("tid", r.tid.clone().into()),
                ("votes", Json::Arr(r.votes.clone())),
            ]),
        };
        let version = st.member.as_ref().map_or(0, |m| m.1);
        if let Json::Obj(m) = &mut out {
            m.insert("version".to_string(), Json::Int(version));
            m.insert("frozen".to_string(), Json::Bool(st.frozen));
        }
        // A record stored by an earlier build may hold a vote with extra keys.
        if let Json::Obj(m) = &mut out {
            if let Some(Json::Arr(votes)) = m.get_mut("votes") {
                for v in votes {
                    *v = minimal_vote(v);
                }
            }
        }
        if let (Some(g), Json::Obj(m)) = (gen, &mut out) {
            let auths = match (rec, sigil.as_str()) {
                (Some(r), Some(s)) => status_auths(s, r, g),
                _ => vec![],
            };
            m.insert("auths".to_string(), Json::Arr(auths));
        }
        let seq = self.store.last_submitted();
        drop(st);
        (Ok(out), seq)
    }

    /// HEARTBEAT (SPEC §5.5): show a standby member that this witness is alive and voting.
    /// Only an active, unfrozen witness answers (a frozen one will never vote again). The
    /// challenge is the standby member's own fresh string, so an answer cannot be replayed later
    /// to fake liveness.
    pub fn heartbeat(&self, challenge: &Json) -> Outcome {
        let Some((cid, version)) = self.state.lock().expect("state lock").active() else {
            return (rejected("witness not active"), 0);
        };
        let Some(challenge) = challenge
            .as_str()
            .filter(|c| (1..=128).contains(&c.chars().count()))
        else {
            return (
                rejected("challenge must be a string of 1 to 128 characters"),
                0,
            );
        };
        let mut h = obj([
            ("constellation", Json::str(&cid)),
            ("version", Json::Int(version)),
            ("witness", Json::str(&self.pk)),
            ("challenge", Json::str(challenge)),
        ]);
        let sig = self.kp.sign(
            "heartbeat",
            &heartbeat_payload(&h).expect("complete heartbeat"),
        );
        if let Json::Obj(m) = &mut h {
            m.insert("sig".into(), Json::Str(sig));
        }
        (Ok(h), 0)
    }

    /// The full record of a sigil, for tests and tools (`None` if the witness has none).
    pub fn record(&self, sigil: &str) -> Option<Record> {
        self.state
            .lock()
            .expect("state lock")
            .records
            .get(sigil)
            .cloned()
    }

    /// `sell_stamp`: blind-sign `blinded` (hex), returning the blind signature (hex).
    pub fn sell_stamp(&self, blinded: &Json) -> Outcome {
        let r = match blinded.as_str().and_then(crate::stamps::parse_hex) {
            None => Err(Error::BadRequest("blinded must be a hex string".into())),
            Some(b) => match &self.stamps {
                None => rejected("this witness does not sell stamps"),
                Some(key) => key
                    .sign_blinded(&b)
                    .map(|s| Json::str(crate::stamps::to_hex(&s)))
                    .map_err(Error::BadRequest),
            },
        };
        (r, 0)
    }

    // ------------------------------------------------------------------ rotation (§5.4)

    /// [`Witness::freeze_with`] for a charter without a checkpoint.
    pub fn freeze(&self, next_charter: &Json) -> Outcome {
        self.freeze_with(next_charter, None)
    }

    /// [`Witness::adopt_with`] for a charter without a checkpoint.
    pub fn adopt(&self, cid: &Json, version: &Json, snapshots: &[Json]) -> Outcome {
        self.adopt_with(cid, version, snapshots, None)
    }

    /// [`Witness::adopt_once_with`] for a charter without a checkpoint.
    pub fn adopt_once(&self, cid: &Json, version: &Json, snapshots: &[Json]) -> Outcome {
        self.adopt_once_with(cid, version, snapshots, None)
    }

    /// FREEZE: stop voting forever and hand over evidence for `next_charter`, the body of the
    /// next charter version. Returns `{sig, snapshot}`: our signature on it and our evidence
    /// `{sigil: log ‖ [{kind: "vote", vote} for every vote we cast on sigil]}`. We freeze for
    /// exactly one successor: the same one is signed again, any other is refused.
    /// With a checkpoint in `next_charter`, `checkpoint` is its set: we freeze only if every
    /// entry matches a record we hold settled and every record we hold checkpointed is in it
    /// (SPEC §5.7), and the snapshot omits those sigils.
    pub fn freeze_with(&self, next_charter: &Json, checkpoint: Option<&Json>) -> Outcome {
        self.freeze_paged(next_charter, checkpoint, None)
    }

    /// FREEZE for a caller that takes a snapshot larger than `page` bytes in pages: then the
    /// answer is `{sig, capture, pages}` and `snapshot_page` gives them.
    pub fn freeze_paged(
        &self,
        next_charter: &Json,
        checkpoint: Option<&Json>,
        page: Option<usize>,
    ) -> Outcome {
        let r = self.freeze_inner(next_charter, checkpoint, page);
        (r, self.store.last_submitted())
    }

    /// `snapshot_page` of the snapshot the last paged FREEZE holds.
    pub fn snapshot_page(&self, body: &Json) -> Outcome {
        // Under the state lock, so that no change lands between the check and the answer.
        let _st = self.state.lock().expect("state lock");
        let mut slot = self.paged.lock().expect("paging lock");
        let r = paging::snapshot_page(&mut slot, body, self.store.rev(), Instant::now());
        (r, self.store.last_submitted())
    }

    fn freeze_inner(
        &self,
        next_charter: &Json,
        checkpoint: Option<&Json>,
        page: Option<usize>,
    ) -> Result<Json, Error> {
        let mut st = self.state.lock().expect("state lock");
        let Some((cid, version)) = st.member.clone() else {
            return rejected("witness not active");
        };
        let Some(prev) = next_charter.as_obj().and_then(|m| m.get("prev")) else {
            return Err(Error::BadRequest("'prev'".into()));
        };
        let registry = self.registry();
        let ours = registry
            .charter(&cid, version)
            .map(|c| c.body.clone())
            .unwrap_or(Json::Null);
        if prev.as_str() != Some(charter_hash(&ours).as_str()) {
            return rejected("charter does not extend ours");
        }
        // Freezing is irreversible, so only for a body that can become a valid version v+1: the
        // same name, the next version, a well-formed witness list and successor clause, within
        // the charter size cap.
        let well_formed = well_formed_body(next_charter)
            && next_charter.get("name") == ours.get("name")
            && matches!(next_charter.get("version"), Some(Json::Int(v)) if *v == version + 1)
            && obj([
                ("body", next_charter.clone()),
                ("sigs", Json::Obj(Default::default())),
            ])
            .canonical()
            .len()
                <= MAX_CHARTER_BYTES;
        if !well_formed {
            return rejected("not a valid next version of our charter");
        }
        let ck = checkpoint_for(next_charter.get("checkpoint"), checkpoint)?;
        for (s, (g, t)) in &ck {
            match st.records.get(s) {
                Some(r)
                    if r.settled != 0 && r.gen == *g && r.tid.as_deref() == Some(t.as_str()) => {}
                _ => {
                    return rejected(
                        "checkpoint names a binding this witness does not hold settled",
                    )
                }
            }
        }
        if st
            .records
            .iter()
            .any(|(s, r)| r.settled == CHECKPOINTED && !ck.contains_key(s))
        {
            // The extension rule: a checkpointed record has no log to hand over.
            return rejected("checkpoint drops a sigil of our own checkpoint");
        }
        // Signing two successors lets a quorum of honest witnesses certify two conflicting
        // version v+1 charters (a fork).
        let h = charter_hash(next_charter);
        if st.frozen && st.frozen_for.as_deref() != Some(h.as_str()) {
            return rejected("already frozen for a different successor charter");
        }
        if !st.frozen {
            #[cfg(feature = "failpoints")]
            let write = !crate::failpoint::mutant("skip_freeze_write"); // a freeze that is never written
            #[cfg(not(feature = "failpoints"))]
            let write = true;
            if write {
                self.store
                    .submit(vec![("frozen".into(), String::new(), Json::str(&h))]);
            }
            st.frozen = true;
            st.frozen_for = Some(h);
        }
        // Our signed votes travel with the evidence, so that a re-used key never votes another
        // transition at a (sigil, generation) where it already voted.
        // A re-used key keeps its own vote for a checkpointed binding (STATUS still shows it).
        let reused = next_charter
            .get("witnesses")
            .and_then(Json::as_arr)
            .is_some_and(|ws| ws.iter().any(|w| w.as_str() == Some(self.pk.as_str())));
        // What a sigil hands over: `None` for a checkpointed one this key has no vote for.
        let handed = |s: &String, r: &Record| -> Option<Vec<Json>> {
            let vote = |v: &Json| obj([("kind", "vote".into()), ("vote", v.clone())]);
            if !ck.contains_key(s) {
                let mut log = r.log.clone();
                log.extend(r.votes.iter().map(vote));
                return Some(log);
            }
            let want = r.tid.clone().map(|t| (r.gen, t));
            let mine: Vec<Json> = r
                .votes
                .iter()
                .filter(|v| reused && vote_key(v) == want)
                .map(vote)
                .collect();
            (!mine.is_empty()).then_some(mine)
        };
        let sig = self.kp.sign("charter", next_charter);
        if let Some(target) = page {
            // Canonical bytes straight away, a sigil at a time: no second copy of the records.
            let mut logs: Vec<(String, Vec<Vec<u8>>)> = st
                .records
                .iter()
                .filter_map(|(s, r)| {
                    let log = handed(s, r)?;
                    Some((s.clone(), log.iter().map(Json::canonical).collect()))
                })
                .collect();
            logs.sort_by(|a, b| a.0.cmp(&b.0));
            let mut slot = self.paged.lock().expect("paging lock");
            if let Some((name, pages)) = paging::hold(
                &mut slot,
                &charter_hash(next_charter),
                self.store.rev(),
                &logs,
                target,
                Instant::now(),
            ) {
                return Ok(obj([
                    ("sig", Json::str(sig)),
                    ("capture", Json::str(name)),
                    ("pages", Json::Int(pages as i128)),
                ]));
            }
        }
        let snapshot = Json::Obj(
            st.records
                .iter()
                .filter_map(|(s, r)| handed(s, r).map(|log| (s.clone(), Json::Arr(log))))
                .collect(),
        );
        drop(st);
        Ok(obj([("sig", Json::str(sig)), ("snapshot", snapshot)]))
    }

    /// ADOPT: join charter `version` of `cid`, inheriting the predecessors' bindings from
    /// `snapshots` (the FREEZE evidence of the members that signed it), exactly as the
    /// reference's `Witness.adopt`. Only verifiable evidence counts: a binding needs a valid
    /// owner authorisation and a release a valid death proof, so a lying predecessor can omit
    /// evidence (covered by the union) but never invent it. Malformed parts (a snapshot that is
    /// not an object, a log that is not a list, an entry that is not an object) are skipped.
    /// With a checkpoint in the new charter, `checkpoint` must be its set (SPEC §5.7): each entry
    /// becomes a checkpointed record, with no log, whatever the snapshots say about it.
    pub fn adopt_with(
        &self,
        cid: &Json,
        version: &Json,
        snapshots: &[Json],
        checkpoint: Option<&Json>,
    ) -> Outcome {
        let mut st = self.state.lock().expect("state lock");
        let from = Source::Snapshots(snapshots);
        let r = self.adopt_locked(&mut st, cid, version, from, checkpoint);
        drop(st);
        (r, self.store.last_submitted())
    }

    /// `/v0/adopt`: ADOPT once, on a witness that has not joined any charter version. A retry
    /// for the version already adopted answers the same; anything else is refused.
    pub fn adopt_once_with(
        &self,
        cid: &Json,
        version: &Json,
        snapshots: &[Json],
        checkpoint: Option<&Json>,
    ) -> Outcome {
        self.adopt_from(cid, version, Source::Snapshots(snapshots), checkpoint)
    }

    /// [`Witness::adopt_once_with`] from the snapshots of a request or the pages of a paged one.
    pub fn adopt_from(
        &self,
        cid: &Json,
        version: &Json,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Outcome {
        let mut st = self.state.lock().expect("state lock");
        let r = match &st.member {
            Some((c, v)) => {
                if cid.as_str() == Some(c.as_str()) && version.as_int() == Some(*v) {
                    Ok(obj([
                        ("constellation", Json::str(c)),
                        ("version", Json::Int(*v)),
                    ]))
                } else {
                    rejected("already a member of a charter version: ADOPT runs once, on a fresh witness")
                }
            }
            None => self.adopt_locked(&mut st, cid, version, from, checkpoint),
        };
        drop(st);
        (r, self.store.last_submitted())
    }

    /// The record ADOPT makes of the (deduplicated) evidence `log` of `sigil`, if any; `seen`
    /// holds the encodings of `log`.
    #[allow(clippy::too_many_arguments)]
    fn inherit(
        &self,
        st: &State,
        registry: &Registry,
        cid: &str,
        sigil: String,
        mut log: Vec<Json>,
        seen: &HashSet<Vec<u8>>,
        version: i128,
    ) -> Option<(String, Record)> {
        let batch = self.batch_verify;
        // A re-used key keeps the release certificates it stored itself.
        if let Some(prior) = st.records.get(&sigil) {
            log.extend(
                prior
                    .log
                    .iter()
                    .filter(|e| {
                        e.get("kind").and_then(Json::as_str) == Some("expired")
                            && !seen.contains(&e.canonical())
                    })
                    .cloned(),
            );
        }
        let ev = classify_evidence(
            &sigil,
            log,
            cid,
            registry,
            batch,
            Some(&self.pk),
            &HashSet::new(),
            version,
        );
        let prior = st.records.get(&sigil);
        let mut own: OrderedMap<(i128, String), Json> = OrderedMap::new(); // votes our key cast
        if let Some(prior) = prior {
            for v in &prior.votes {
                if let Some(k) = vote_key(v) {
                    own.insert(k, v.clone());
                }
            }
        }
        for v in &ev.votes {
            if let Some(k) = vote_key(v) {
                own.insert(k, v.clone());
            }
        }
        if ev.log.is_empty() && own.items.is_empty() && prior.is_none() {
            return None; // nothing verifiable bears on this sigil: no record (no padding carried)
        }
        let Evidence {
            binds,
            dead,
            sealed,
            log,
            ..
        } = ev;
        let floor = binds
            .items
            .iter()
            .map(|((g, t), _)| if dead.contains(t) { g + 1 } else { *g })
            .fold(0, i128::max);
        // A death proof is a timeless fact about a transition, so it retires that binding
        // wherever it was reported.
        let alive: Vec<&((i128, String), Json)> = binds
            .items
            .iter()
            .filter(|((_, t), _)| !dead.contains(t))
            .collect();
        let mut rec = Record {
            gen: floor,
            log: compact_evidence(&sigil, log, &dead, batch),
            votes: own.items.iter().map(|(_, v)| minimal_vote(v)).collect(),
            ..Default::default()
        };
        // Two tids bound at one generation mean the owner equivocated there, and the log
        // cannot show which one (if either) a quorum sealed. So a lone live binding is
        // inherited only if it had no sibling at its generation, dead or alive.
        // A lone live binding (g, t) is inherited only if it is the top of the evidence:
        // every other binding, dead or alive, is at a LOWER generation, and our own key
        // never voted above g. Otherwise a later release would re-open generations already
        // used (a second seal there, or our key voting twice), so the record is contested.
        // A verified seal for (g, t) settles g itself (SPEC §8 Lemma 1): siblings AT g are
        // then allowed (W9).
        let lone =
            alive.len() == 1 && {
                let (g, t) = &alive[0].0;
                let sealed_here = sealed.contains(&alive[0].0);
                binds.items.iter().all(|((g2, t2), _)| {
                    (g2 == g && t2 == t) || *g2 < *g || (sealed_here && *g2 <= *g)
                }) && own.items.iter().all(|((og, _), _)| *og <= *g)
            };
        if lone {
            let ((g, t), h) = alive[0];
            rec.gen = *g;
            rec.tid = Some(t.clone());
            rec.header = Some(h.clone());
            // Inheriting a binding never makes our key sign a second tid at g.
            rec.abstain = own.items.iter().any(|((og, ot), _)| og == g && ot != t);
        } else if alive.is_empty() && !own.items.is_empty() {
            let top = own
                .items
                .iter()
                .map(|((og, _), _)| *og)
                .max()
                .expect("non-empty");
            rec.gen = floor.max(top + 1); // skipping our own generations is abstention
        } else if !alive.is_empty() {
            // Contested: never vote; released once every candidate is proven dead.
            rec.tid = Some(CONTESTED.to_string());
            let mut c: Vec<Candidate> = alive
                .iter()
                .map(|((g, t), h)| (*g, t.clone(), h.clone()))
                .collect();
            c.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
            rec.candidates = c;
        }
        Some((sigil, rec))
    }

    fn adopt_locked(
        &self,
        st: &mut State,
        cid: &Json,
        version: &Json,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Result<Json, Error> {
        let registry = self.registry();
        let not_member = || Error::BadRequest("not a member of this charter".into());
        let (Some(cid), Some(version)) = (cid.as_str(), version.as_int()) else {
            return Err(not_member());
        };
        let charter: &Charter = match registry.charter(cid, version) {
            Some(c) if c.is_member(&self.pk) => c,
            _ => return Err(not_member()),
        };
        let ck = checkpoint_for(charter.body.get("checkpoint"), checkpoint)?;
        // The evidence is a set: honest predecessors hand over the same entries, and without
        // dropping repeats each rotation would multiply a sigil's log by the number of signers.
        // A paged hand-over comes a page at a time; every sigil is whole in one group.
        let mut records: Vec<(String, Record)> = Vec::new();
        let mut checkpointed: HashMap<String, Vec<Json>> = HashMap::new();
        from.for_each_group(|evidence| {
            for (sigil, (log, seen)) in evidence {
                if ck.contains_key(&sigil) {
                    checkpointed.insert(sigil, log);
                } else {
                    records.extend(self.inherit(st, &registry, cid, sigil, log, &seen, version));
                }
            }
        })?;
        let mut ck_sorted: Vec<(&String, &(i128, String))> = ck.iter().collect();
        ck_sorted.sort();
        for (sigil, (g, t)) in ck_sorted {
            // Our own vote for exactly this binding, if our key cast one (a re-used key).
            let want = Some((*g, t.clone()));
            let mut mine: Option<Json> = st
                .records
                .get(sigil)
                .and_then(|p| p.votes.iter().find(|v| vote_key(v) == want).cloned());
            if mine.is_none() {
                if let Some(log) = checkpointed.get(sigil) {
                    mine = log.iter().find_map(|e| {
                        let v = e
                            .get("vote")
                            .filter(|_| e.get("kind").and_then(Json::as_str) == Some("vote"))?;
                        let is = |k: &str, w: &str| v.get(k).and_then(Json::as_str) == Some(w);
                        (is("witness", &self.pk)
                            && is("sigil", sigil)
                            && is("constellation", cid)
                            && vote_key(v) == want
                            && verify_vote(v))
                        .then(|| v.clone())
                    });
                }
            }
            let mine = mine.map(|v| minimal_vote(&v));
            let rec = Record {
                gen: *g,
                tid: Some(t.clone()),
                vote: mine.clone(),
                votes: mine.into_iter().collect(),
                settled: CHECKPOINTED,
                ..Default::default()
            };
            records.push((sigil.clone(), rec));
        }
        // Membership and inherited records land in one atomic batch: a crash must never leave
        // us active but missing a binding. Our version's charter chain lands with it: a restart
        // from an older registry file must still know the version we are a member of.
        let mut batch_entries: Vec<Entry> = Vec::with_capacity(records.len() + 2);
        if self.keep.contains(cid) {
            batch_entries.push(charter_entry(&registry, cid));
        }
        batch_entries.push((
            "member".into(),
            String::new(),
            Json::Arr(vec![Json::str(cid), Json::Int(version)]),
        ));
        if !ck.is_empty() {
            batch_entries.push(format_entry(self.store_format));
        }
        batch_entries.extend(
            records
                .iter()
                .map(|(s, r)| ("record".to_string(), s.clone(), r.to_json())),
        );
        self.store.submit(batch_entries);
        st.member = Some((cid.to_string(), version));
        for (s, r) in records {
            st.records.insert(s, r);
        }
        Ok(obj([
            ("constellation", Json::str(cid)),
            ("version", Json::Int(version)),
        ]))
    }

    // -------------------------------------------------------------------------- gossip

    /// `/v0/gossip`: admit what verifies; the registry learns new charter versions.
    pub fn gossip(&self, msg: &Json) -> Outcome {
        if let Err(e) = check_message(msg) {
            return (Err(Error::BadRequest(e)), 0);
        }
        let mut g = self.gossip.lock().expect("gossip lock");
        let base = self.registry();
        let mut reg = CowRegistry::new(&base);
        let out = g
            .merge(&mut reg, msg, self.batch_verify)
            .map_err(Error::BadRequest);
        let mut seq = 0;
        if let Some(changed) = reg.into_changed() {
            // A restart must not forget a version learned here (durable before the answer).
            let entries = charter_entries(&base, &changed, &self.keep);
            if !entries.is_empty() {
                seq = self.store.submit(entries);
            }
            *self.registry.write().expect("registry lock") = Arc::new(changed);
        }
        (out, seq)
    }

    /// `/v0/proofs`: `{proofs, forks}`.
    pub fn proofs(&self) -> Json {
        self.gossip.lock().expect("gossip lock").snapshot_json()
    }

    /// `/v0/info`.
    pub fn info(&self) -> Json {
        self.info_for(None)
    }

    /// [`Witness::info`], answering a buyer's `nonce` (64 lowercase hex characters) with
    /// `desk_fresh`: the advertisement's payload and the nonce, signed (`sigil/advert.py`).
    pub fn info_for(&self, nonce: Option<&str>) -> Json {
        let nonce = nonce
            .filter(|n| n.len() == 64 && n.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        let st = self.state.lock().expect("state lock");
        let (cid, version) = match &st.member {
            Some((c, v)) => (Json::str(c), Json::Int(*v)),
            None => (Json::Null, Json::Null),
        };
        let stamps = self
            .stamps
            .as_ref()
            .map(StampKey::public_json)
            .unwrap_or(Json::Null);
        // The advertisement is signed afresh on every call (docs/WIRE.md "Stamp desk"; the Python
        // `sigil/advert.py` signs the same bytes, pinned by `tests/vectors.json`).
        let mut desk_fresh = None;
        let desk_auth = match &self.desk {
            Some(desk) => {
                let issued = self.now() as i64;
                let expires = issued + DESK_ADVERT_TTL;
                let payload =
                    desk_advert_payload(&self.pk, &cid, &version, &stamps, desk, issued, expires);
                desk_fresh = nonce.map(|n| {
                    let mut fresh = payload.clone();
                    if let Json::Obj(m) = &mut fresh {
                        m.insert("nonce".into(), Json::str(n));
                    }
                    obj([
                        ("nonce", Json::str(n)),
                        ("sig", Json::str(self.kp.sign(DESK_FRESH_TAG, &fresh))),
                    ])
                });
                obj([
                    ("issued", Json::Int(issued as i128)),
                    ("expires", Json::Int(expires as i128)),
                    ("sig", Json::str(self.kp.sign(DESK_ADVERT_TAG, &payload))),
                ])
            }
            None => Json::Null,
        };
        let mut out = obj([
            ("pk", Json::str(&self.pk)),
            ("constellation", cid),
            ("version", version),
            ("frozen", Json::Bool(st.frozen)),
            ("stamps", stamps),
            ("features", features()),
            ("desk", self.desk.clone().unwrap_or(Json::Null)),
            ("desk_auth", desk_auth),
        ]);
        if let (Json::Obj(m), Some(fresh)) = (&mut out, desk_fresh) {
            m.insert("desk_fresh".into(), fresh);
        }
        out
    }

    pub fn record_count(&self) -> usize {
        self.state.lock().expect("state lock").records.len()
    }
}

/// Did our key vote another transition than `t` at `g`? (`abstains_at` over `rec.votes`.)
fn voted_other(rec: &Record, g: i128, t: &str) -> bool {
    abstains_at(
        g,
        t,
        rec.votes.iter().map(|v| {
            (
                v.get("gen").and_then(Json::as_int),
                v.get("tid").and_then(Json::as_str),
            )
        }),
    )
}

/// Bind contested `rec` to its lone candidate, if it has one (SPEC §5.2; witness.py
/// `_bind_lone`): exactly the record ADOPT makes when the evidence already holds the releases
/// (SPEC §5.4), so a release that missed the handover leaves nothing stuck.
fn bind_lone(rec: &mut Record) -> bool {
    let Some((g, t, h)) = lone_candidate(rec, rec.gen) else {
        return false;
    };
    rec.abstain = voted_other(rec, g, &t);
    rec.gen = g;
    rec.tid = Some(t);
    rec.header = Some(h);
    rec.candidates.clear();
    true
}

/// The one candidate left of a contested record at generation `gen`, if it is the top of the
/// evidence (SPEC §5.4; witness.py `_lone_candidate`). `gen` is at least every kept binding's
/// generation, and one past every dead one's, so `gen <= g` says that every other binding was
/// below `g`. A dead sibling at `g` or above leaves the record contested: it may have been
/// sealed there. ADOPT leaves one candidate contested only for such a binding or for an own vote
/// above `g`, and stores both, so no record it left contested on purpose passes here.
fn lone_candidate(rec: &Record, gen: i128) -> Option<Candidate> {
    let [c] = rec.candidates.as_slice() else {
        return None;
    };
    let ok = gen <= c.0
        && votes_not_above(
            c.0,
            rec.votes
                .iter()
                .map(|v| v.get("gen").and_then(Json::as_int)),
        );
    ok.then(|| c.clone())
}

/// The candidate `proof` shows sealed, if it would be the only one left (witness.py
/// `_sealed_candidate`). Only when nothing at a higher generation has been passed over
/// (`gen <= g + 1` once the killed candidates are counted): binding back to `g` must not
/// re-open a generation another candidate held.
fn sealed_candidate(
    rec: &Record,
    killed: &[Candidate],
    proof: &Json,
    sigil: &str,
    home: Option<&str>,
    registry: &Registry,
    batch: bool,
) -> Option<Candidate> {
    if proof.get("kind").and_then(Json::as_str) != Some("seal") {
        return None;
    }
    let seal = proof.get("seal")?;
    let left: Vec<&Candidate> = rec
        .candidates
        .iter()
        .filter(|c| !killed.contains(c))
        .collect();
    if left.len() != 1 {
        return None;
    }
    let (g, t, _) = left[0];
    let top = after_kills(rec.gen, killed.iter().map(|(kg, _, _)| *kg));
    let ok = home.is_some()
        && seal.get("sigil").and_then(Json::as_str) == Some(sigil)
        && seal.get("gen").and_then(Json::as_int) == Some(*g)
        && seal.get("tid").and_then(Json::as_str) == Some(t.as_str())
        && seal.get("constellation").and_then(Json::as_str) == home
        && top <= g + 1
        // Never step back below our own votes.
        && votes_not_above(
            *g,
            rec.votes.iter().map(|v| v.get("gen").and_then(Json::as_int)),
        )
        && verify_seal(seal, registry, &HashSet::new(), batch);
    ok.then(|| left[0].clone())
}

// The pure rules of the contested RELEASE and the lone-survivor binding, extracted from
// `release_inner`, `sealed_candidate`, `lone_candidate` and `lone_survivor` so that the Kani harnesses in
// `proofs/src/kani_proofs.rs` check the shipped code itself (behaviour-preserving extraction).

/// The generation of a contested record after the candidates at `killed` generations died: each
/// death lifts it past that candidate's generation (SPEC §5.2; TLA+ `ReleaseCand`'s
/// `ng >= gen /\ ng > c[1]`, composed over the kills). Also `top` of `sealed_candidate`.
pub fn after_kills(gen: i128, killed: impl IntoIterator<Item = i128>) -> i128 {
    killed.into_iter().map(|g| g + 1).fold(gen, i128::max)
}

/// The generation of a contested record with no candidate left, no seal and no lone survivor:
/// `after_kills`' result lifted past every generation the key itself voted at (a re-used key
/// abstains there).
pub fn skip_own_votes(gen: i128, own_vote_gens: impl IntoIterator<Item = i128>) -> i128 {
    match own_vote_gens.into_iter().max() {
        Some(top) => gen.max(top + 1),
        None => gen,
    }
}

/// `abstain` of a record bound to `(g, t)`: the key voted another tid at `g`. A vote with no
/// readable generation or tid never matches `g`, and a missing tid counts as another tid.
pub fn abstains_at<'a, T: PartialEq + ?Sized + 'a>(
    g: i128,
    t: &T,
    votes: impl IntoIterator<Item = (Option<i128>, Option<&'a T>)>,
) -> bool {
    votes
        .into_iter()
        .any(|(vg, vt)| vg == Some(g) && vt != Some(t))
}

/// Every vote of the key is at generation `<= g` (an unreadable one fails the check).
pub fn votes_not_above(g: i128, vote_gens: impl IntoIterator<Item = Option<i128>>) -> bool {
    vote_gens.into_iter().all(|vg| vg.is_some_and(|vg| vg <= g))
}

/// `lone_survivor`'s "top of the evidence": every logged bind other than `(g, t)` is at a lower
/// generation, or at `g` when a verified seal settles that generation (TLA+ `LoneLocal`).
pub fn lone_top<'a, T: PartialEq + ?Sized + 'a>(
    g: i128,
    t: &T,
    sealed_here: bool,
    binds: impl IntoIterator<Item = (i128, &'a T)>,
) -> bool {
    binds
        .into_iter()
        .all(|(g2, t2)| (g2 == g && t2 == t) || g2 < g || (sealed_here && g2 <= g))
}

/// Does `seal` claim exactly `(cid, version, sigil, gen, tid)`? The field comparison of
/// [`Witness::sealed_for`] (late bind, SPEC §5.1 step 4a); the signatures are `verify_seal`'s.
pub fn seal_names(
    seal: &Json,
    cid: &str,
    version: i128,
    sigil: &str,
    gen: i128,
    tid: &str,
) -> bool {
    seal.get("constellation").and_then(Json::as_str) == Some(cid)
        && seal.get("version").and_then(Json::as_int) == Some(version)
        && seal.get("sigil").and_then(Json::as_str) == Some(sigil)
        && seal.get("gen").and_then(Json::as_int) == Some(gen)
        && seal.get("tid").and_then(Json::as_str) == Some(tid)
}

/// What a RELEASE that killed candidates of a CONTESTED record does with it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Release<C> {
    /// Bind to the candidate the proof's seal shows sealed (TLA+ `ResolveContested`).
    Sealed(C),
    /// Bind to the lone candidate left at the top of the evidence (TLA+ `LoneSurvivor`, and
    /// `ResolveContested` through `ResolveLone`).
    Lone(C),
    /// No candidate is left: unbound at this generation (TLA+ the last `ReleaseCand`).
    Unbound(i128),
    /// Still contested, at this generation.
    Contested(i128),
}

/// The choice among the outcomes of a contested RELEASE, extracted from `release_inner`: the
/// seal wins, then the lone survivor (only looked for without a seal), then "nothing left".
/// `gen` is the record's generation before the kills, `killed` the generations of the candidates
/// the proof killed, `none_left` whether no candidate remains, `own_vote_gens` the generations
/// the key voted at.
pub fn release_outcome<C>(
    gen: i128,
    killed: impl IntoIterator<Item = i128>,
    sealed: Option<C>,
    lone: impl FnOnce() -> Option<C>,
    none_left: bool,
    own_vote_gens: impl IntoIterator<Item = i128>,
) -> Release<C> {
    let gen = after_kills(gen, killed);
    if let Some(c) = sealed {
        Release::Sealed(c)
    } else if let Some(c) = lone() {
        Release::Lone(c)
    } else if none_left {
        // A re-used key skips every generation it voted at (abstention).
        Release::Unbound(skip_own_votes(gen, own_vote_gens))
    } else {
        Release::Contested(gen)
    }
}

/// The decision of `lone_survivor` on classified evidence (TLA+ `LoneLocal`): the index in
/// `binds` of the binding to take, if exactly one logged binding is alive (its tid not `dead`),
/// it is the record's candidate, every other one is below it ([`lone_top`]) and the key's own
/// votes are not above it ([`votes_not_above`]). `binds` holds each `(gen, tid)` once.
pub fn lone_choice<'a, T: PartialEq + ?Sized + 'a>(
    binds: impl Iterator<Item = (i128, &'a T)> + Clone,
    dead: impl Fn(&T) -> bool,
    sealed: impl Fn(i128, &T) -> bool,
    candidate: (i128, &T),
    own_vote_gens: impl IntoIterator<Item = Option<i128>>,
) -> Option<usize> {
    let mut alive = binds.clone().enumerate().filter(|(_, (_, t))| !dead(t));
    let (i, (g, t)) = alive.next()?;
    if alive.next().is_some() || g != candidate.0 || t != candidate.1 {
        return None;
    }
    (lone_top(g, t, sealed(g, t), binds) && votes_not_above(g, own_vote_gens)).then_some(i)
}

/// The one live binding of a contested record, if ADOPT would have inherited it (witness.py
/// `_lone_survivor`): exactly one binding of the record's own evidence is alive, every other one
/// (dead or alive) is at a lower generation (at most as high if a verified seal settles its
/// generation), and our own votes are not above it.
fn lone_survivor(
    rec: &Record,
    home: Option<&str>,
    registry: &Registry,
    batch: bool,
    pk: &str,
    sigil: &str,
    version: i128,
) -> Option<Candidate> {
    let home = home?;
    if rec.candidates.len() != 1 {
        return None;
    }
    let ev = classify_evidence(
        sigil,
        rec.log.clone(),
        home,
        registry,
        batch,
        Some(pk),
        &HashSet::new(),
        version,
    );
    let i = lone_choice(
        ev.binds.items.iter().map(|((g, t), _)| (*g, t.as_str())),
        |t| ev.dead.contains(t),
        |g, t| ev.sealed.contains(&(g, t.to_string())),
        (rec.candidates[0].0, rec.candidates[0].1.as_str()),
        rec.votes
            .iter()
            .map(|v| v.get("gen").and_then(Json::as_int)),
    )?;
    let ((g, t), h) = &ev.binds.items[i];
    Some((*g, t.clone(), h.clone()))
}

fn release_entry(gen: i128, tid: &str, header: Json, proof: &Json) -> Json {
    obj([
        ("kind", "release".into()),
        ("gen", Json::Int(gen)),
        ("tid", Json::str(tid)),
        ("header", header),
        ("proof", proof.clone()),
    ])
}

/// What a handover log of one sigil proves (SPEC §5.4), as ADOPT and STANDBY read it
/// (`witness.py` `Evidence`).
pub(crate) struct Evidence {
    /// `(gen, tid) -> header` of the verified bind entries, in log order.
    binds: OrderedMap<(i128, String), Json>,
    /// Tids whose death proof verified.
    pub(crate) dead: HashSet<String>,
    /// `(gen, tid)` with a verified seal.
    sealed: HashSet<(i128, String)>,
    /// Verified votes of this constellation on the sigil, in log order.
    votes: Vec<Json>,
    /// Verified evidence bearing on a binding, in log order.
    log: Vec<Json>,
    /// `log` plus the verified vote entries, in log order.
    pub(crate) kept: Vec<Json>,
}

/// `classify_evidence`: verify each entry of a (deduplicated) handover log of `sigil` for
/// constellation `cid`. Bind entries count if their authorisation passes §5.1 step 3 with no
/// clock, releases if their death proof verifies against their header, seals if the seal
/// verifies for this sigil and constellation, votes if valid votes of this constellation on this
/// sigil. Releases and seals are kept only for a transaction bound in this evidence (an honest
/// witness logs one only for a transaction it bound); everything else is junk.
/// With `voter`, only that key's votes are checked and kept (ADOPT needs only its own).
/// Without `voter` (STANDBY), `kept` also holds, for a kept binding with no verified release, up
/// to `MAX_UNVERIFIED_RELEASES` releases whose death proof passes every charter-free check but
/// names a charter version this member does not know ([`unverifiable_death`]), within
/// `MAX_PROOF_BYTES`; and a vote only if its sigil has a kept binding or
/// its signer is in `members` (the version handed over: a re-used key's own votes travel).
/// `below` is the charter version the log is read for (ADOPT, STANDBY, a contested record): a
/// final release certificate drops bindings only there if its own version is lower (SPEC §5.8).
/// One of that version or a later one is still carried, and its holders veto.
#[allow(clippy::too_many_arguments)]
pub(crate) fn classify_evidence(
    sigil: &str,
    log: Vec<Json>,
    cid: &str,
    registry: &Registry,
    batch: bool,
    voter: Option<&str>,
    members: &HashSet<String>,
    below: i128,
) -> Evidence {
    let sigil_j = Json::str(sigil);
    let mut index = Index::default();
    let mut votes = Vec::new();
    let mut findings: Vec<Finding<String>> = Vec::with_capacity(log.len());
    for e in log.iter() {
        let entry = CheckedEntry {
            e,
            sigil,
            sigil_j: &sigil_j,
            cid,
            registry,
            batch,
            voter,
            members,
        };
        let found = classify_entry(&entry, voter.is_none());
        if let Finding::Vote { .. } = found {
            votes.push(e.get("vote").expect("a vote").clone());
        }
        findings.push(found);
    }
    // A FINAL release certificate voids every authorisation of its transition up to its expiry, however it
    // got into this evidence (SPEC §5.8): unless a seal shows the transition was bound by a quorum after
    // all, or a death proof already settles it. A bare certificate drops nothing here: it is carried, and
    // its holders veto. Of several of one form for one transition the one reaching furthest is kept (the
    // first of equals).
    let mut released: HashMap<(i128, String), (i128, usize)> = HashMap::new();
    let mut bare: HashMap<(i128, String), (i128, usize)> = HashMap::new();
    // Final ones too new to drop here, one per certificate version: one of them must not stand for another
    // that a later reader applies first.
    let mut later: HashMap<(i128, String, i128), (i128, usize)> = HashMap::new();
    for (i, e) in log.iter().enumerate() {
        if e.get("kind").and_then(Json::as_str) != Some("expired")
            || e.canonical().len() > MAX_CERT_BYTES
        {
            continue;
        }
        if let Some((g, t, x)) = release_cert_key(sigil, e, cid, registry) {
            let of = e.get("version").and_then(Json::as_int).expect("verified");
            let best = if !is_final(e) {
                bare.entry((g, t)).or_insert((x, i))
            } else if of < below {
                released.entry((g, t)).or_insert((x, i))
            } else {
                later.entry((g, t, of)).or_insert((x, i))
            };
            if x > best.0 {
                *best = (x, i);
            }
        }
    }
    let dead_tids: HashSet<String> = findings
        .iter()
        .filter_map(|f| match f {
            Finding::Release(t) => Some(t.clone()),
            _ => None,
        })
        .collect();
    let sealed_binds: HashSet<(i128, String)> = findings
        .iter()
        .filter_map(|f| match f {
            Finding::Seal(g, t) => Some((*g, t.clone())),
            _ => None,
        })
        .collect();
    let mut headers: Vec<Json> = Vec::new(); // of the verified binds that stand, in order
    for (f, e) in findings.iter_mut().zip(log.iter()) {
        let Finding::Bind(g, t) = f else { continue };
        let auth = e.get("auth");
        let expires = auth
            .and_then(|a| a.get("unlock"))
            .and_then(|u| u.get("expires"))
            .and_then(Json::as_int);
        let key = (*g, t.clone());
        let void = !sealed_binds.contains(&key)
            && !dead_tids.contains(&key.1)
            && released
                .get(&key)
                .is_some_and(|(x, _)| expires.is_some_and(|exp| exp <= *x));
        if void {
            *f = Finding::Junk;
        } else {
            headers.push(
                auth.and_then(|a| a.get("header"))
                    .cloned()
                    .unwrap_or(Json::Null),
            );
        }
    }
    let mut selected = select_evidence(
        &findings,
        voter.is_some(),
        MAX_UNVERIFIED_RELEASES,
        &mut index,
    );
    let further = bare
        .iter()
        .filter(|(key, (x, _))| released.get(*key).is_none_or(|(y, _)| x > y));
    let newer = later
        .iter()
        .filter(|((g, t, _), (x, _))| released.get(&(*g, t.clone())).is_none_or(|(y, _)| x > y));
    for (_, i) in released
        .values()
        .chain(further.map(|(_, v)| v))
        .chain(newer.map(|(_, v)| v))
    {
        selected[*i] = Selected {
            log: true,
            kept: true,
        };
    }
    let mut binds: OrderedMap<(i128, String), Json> = OrderedMap::new();
    let mut headers = headers.into_iter();
    for f in &findings {
        if let Finding::Bind(g, t) = f {
            binds.insert((*g, t.clone()), headers.next().expect("one per bind"));
        }
    }
    let mut out_log = Vec::new();
    let mut kept = Vec::new();
    for (e, s) in log.into_iter().zip(selected) {
        if s.log {
            out_log.push(e.clone());
        }
        if s.kept {
            kept.push(e);
        }
    }
    Evidence {
        binds,
        dead: index.dead,
        sealed: index.sealed,
        votes,
        log: out_log,
        kept,
    }
}

/// The kind a log entry says it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryKind {
    Vote,
    Bind,
    Seal,
    Release,
    Other,
}

/// The checks [`classify_entry`] can ask of one log entry. Each is run only when asked, so a
/// signature is verified only for an entry that needs it. [`CheckedEntry`] is the shipped one; the
/// Kani harness answers with free booleans.
pub trait EntryChecks<T> {
    fn kind(&self) -> EntryKind;
    /// Vote: the signer is the `voter`, or a member of the version the vote names.
    fn signer_accepted(&self) -> bool;
    /// Vote or seal: it is for this sigil and constellation.
    fn names_this_sigil_here(&self) -> bool;
    /// Vote: it has a generation and tid, and its signature is valid.
    fn vote_verifies(&self) -> bool;
    /// Vote: the signer is in the version handed over.
    fn signer_is_member(&self) -> bool;
    /// Bind: what its authorisation binds, if it passes §5.1 step 3 with no clock.
    fn authorised_bind(&self) -> Option<(i128, T)>;
    /// Seal: a quorum signed it.
    fn seal_verifies(&self) -> bool;
    /// Seal: its `(gen, tid)`, if readable.
    fn seal_transition(&self) -> Option<(i128, T)>;
    /// Release: the tid it names.
    fn release_tid(&self) -> Option<T>;
    /// Release: its header is that transaction.
    fn header_is_release_tid(&self) -> bool;
    /// Release: its death proof verifies.
    fn death_proven(&self) -> bool;
    /// Release: its death proof passes every charter-free check but names an unknown charter
    /// version, and is within `MAX_PROOF_BYTES`.
    fn death_unverifiable(&self) -> bool;
}

/// The first pass of [`classify_evidence`] on one entry: what its checks establish. `standby`
/// (no `voter`) also records a release this member cannot check.
pub fn classify_entry<T>(e: &impl EntryChecks<T>, standby: bool) -> Finding<T> {
    let found = match e.kind() {
        EntryKind::Vote => (e.signer_accepted() && e.names_this_sigil_here() && e.vote_verifies())
            .then(|| Finding::Vote {
                member: e.signer_is_member(),
            }),
        EntryKind::Bind => e.authorised_bind().map(|(g, t)| Finding::Bind(g, t)),
        EntryKind::Seal if e.names_this_sigil_here() && e.seal_verifies() => {
            e.seal_transition().map(|(g, t)| Finding::Seal(g, t))
        }
        EntryKind::Release => e.release_tid().and_then(|t| {
            if e.header_is_release_tid() && e.death_proven() {
                Some(Finding::Release(t))
            } else if standby && e.header_is_release_tid() && e.death_unverifiable() {
                Some(Finding::Unverifiable(t))
            } else {
                None
            }
        }),
        _ => None,
    };
    found.unwrap_or(Finding::Junk)
}

/// One entry of a handover log and what [`classify_evidence`] checks it against.
struct CheckedEntry<'a> {
    e: &'a Json,
    sigil: &'a str,
    sigil_j: &'a Json,
    cid: &'a str,
    registry: &'a Registry,
    batch: bool,
    voter: Option<&'a str>,
    members: &'a HashSet<String>,
}

impl CheckedEntry<'_> {
    /// The vote or seal the entry carries.
    fn body(&self) -> Option<&Json> {
        match self.kind() {
            EntryKind::Vote => self.e.get("vote"),
            EntryKind::Seal => self.e.get("seal"),
            _ => None,
        }
    }

    fn header(&self) -> &Json {
        self.e.get("header").unwrap_or(&Json::Null)
    }

    fn proof(&self) -> &Json {
        self.e.get("proof").unwrap_or(&Json::Null)
    }
}

impl EntryChecks<String> for CheckedEntry<'_> {
    fn kind(&self) -> EntryKind {
        match self.e.get("kind").and_then(Json::as_str) {
            Some("vote") => EntryKind::Vote,
            Some("bind") => EntryKind::Bind,
            Some("seal") => EntryKind::Seal,
            Some("release") => EntryKind::Release,
            _ => EntryKind::Other,
        }
    }

    // A vote counts only if signed by a member of the version it names (or, for ADOPT, by our
    // own key): anyone can mint keys and sign votes with them.
    fn signer_accepted(&self) -> bool {
        let Some(v) = self.body() else { return false };
        match self.voter {
            Some(pk) => v.get("witness").and_then(Json::as_str) == Some(pk),
            None => match (
                v.get("version").and_then(Json::as_int),
                v.get("witness").and_then(Json::as_str),
            ) {
                (Some(ver), Some(w)) => self
                    .registry
                    .charter(self.cid, ver)
                    .is_some_and(|c| c.is_member(w)),
                _ => false,
            },
        }
    }

    fn names_this_sigil_here(&self) -> bool {
        self.body().is_some_and(|v| {
            v.get("sigil").and_then(Json::as_str) == Some(self.sigil)
                && v.get("constellation").and_then(Json::as_str) == Some(self.cid)
        })
    }

    fn vote_verifies(&self) -> bool {
        self.body()
            .is_some_and(|v| vote_key(v).is_some() && verify_vote(v))
    }

    fn signer_is_member(&self) -> bool {
        let signer = self.body().and_then(|v| v.get("witness"));
        self.members
            .contains(signer.and_then(Json::as_str).unwrap_or(""))
    }

    fn authorised_bind(&self) -> Option<(i128, String)> {
        let auth = self
            .e
            .get("auth")
            .cloned()
            .unwrap_or(Json::Obj(Default::default()));
        // A non-object unlock (`Err`) is never bound by an honest witness.
        match authorises(self.sigil_j, &auth, None, self.batch) {
            Ok(Some(b)) => Some((b.0, b.1)),
            _ => None,
        }
    }

    fn seal_verifies(&self) -> bool {
        self.body()
            .is_some_and(|sl| verify_seal(sl, self.registry, &HashSet::new(), self.batch))
    }

    fn seal_transition(&self) -> Option<(i128, String)> {
        let sl = self.body()?;
        Some((
            sl.get("gen")?.as_int()?,
            sl.get("tid")?.as_str()?.to_string(),
        ))
    }

    fn release_tid(&self) -> Option<String> {
        self.e.get("tid").and_then(Json::as_str).map(str::to_string)
    }

    fn header_is_release_tid(&self) -> bool {
        self.e.get("tid").and_then(Json::as_str) == Some(transition_id(self.header()).as_str())
    }

    fn death_proven(&self) -> bool {
        self.release_tid().is_some_and(|t| {
            proves_dead(self.header(), &t, self.proof(), self.registry, self.batch)
        })
    }

    fn death_unverifiable(&self) -> bool {
        self.release_tid().is_some_and(|t| {
            unverifiable_death(self.header(), &t, self.proof(), self.registry)
                && self.proof().canonical().len() <= MAX_PROOF_BYTES
        })
    }
}

/// What the checks of [`classify_evidence`] established about one log entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Finding<T> {
    /// Failed its checks, or no evidence at all.
    Junk,
    /// A valid vote of this constellation on the sigil by an accepted signer; `member`: the
    /// signer belongs to the version handed over.
    Vote { member: bool },
    /// A bind whose authorisation passed, of `(gen, tid)`.
    Bind(i128, T),
    /// A verified seal of `(gen, tid)` for the sigil and constellation.
    Seal(i128, T),
    /// A release whose death proof verified.
    Release(T),
    /// A release this member cannot check (STANDBY only, [`unverifiable_death`]).
    Unverifiable(T),
}

/// Where an entry goes: `log` is `Evidence::log`, `kept` is `Evidence::kept` (a superset).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Selected {
    pub log: bool,
    pub kept: bool,
}

/// The sets [`select_evidence`] builds and asks. A trait so that the Kani harness can give it
/// small array sets (`HashSet` is out of its reach); [`Index`] is the shipped one.
pub trait EvidenceIndex<T> {
    fn bind(&mut self, gen: i128, tid: &T);
    fn release(&mut self, tid: &T);
    fn seal(&mut self, gen: i128, tid: &T);
    /// Some binding at all was logged.
    fn any_bound(&self) -> bool;
    /// `tid` was bound at some generation.
    fn bound(&self, tid: &T) -> bool;
    fn bound_at(&self, gen: i128, tid: &T) -> bool;
    fn dead(&self, tid: &T) -> bool;
    /// Count one more unverifiable release of `tid` if fewer than `max` were counted.
    fn take_unverified(&mut self, tid: &T, max: usize) -> bool;
}

#[derive(Default)]
struct Index {
    bound_at: HashSet<(i128, String)>,
    bound: HashSet<String>,
    dead: HashSet<String>,
    sealed: HashSet<(i128, String)>,
    unverified: HashMap<String, usize>,
}

impl EvidenceIndex<String> for Index {
    fn bind(&mut self, gen: i128, tid: &String) {
        self.bound_at.insert((gen, tid.clone()));
        self.bound.insert(tid.clone());
    }
    fn release(&mut self, tid: &String) {
        self.dead.insert(tid.clone());
    }
    fn seal(&mut self, gen: i128, tid: &String) {
        self.sealed.insert((gen, tid.clone()));
    }
    fn any_bound(&self) -> bool {
        !self.bound.is_empty()
    }
    fn bound(&self, tid: &String) -> bool {
        self.bound.contains(tid)
    }
    fn bound_at(&self, gen: i128, tid: &String) -> bool {
        self.bound_at.contains(&(gen, tid.clone()))
    }
    fn dead(&self, tid: &String) -> bool {
        self.dead.contains(tid)
    }
    fn take_unverified(&mut self, tid: &String, max: usize) -> bool {
        let n = self.unverified.entry(tid.clone()).or_insert(0);
        let take = *n < max;
        *n += usize::from(take);
        take
    }
}

/// The second pass of [`classify_evidence`]: which entries it keeps. Binds always; releases and
/// seals only of what some bind in the same evidence names (anywhere in the log); votes (never in
/// `log`) for ADOPT (`voter`), for a sigil with a kept binding, or by a member; unverifiable
/// releases (never in `log`) only of a bound tid with no verified release, the first `max` each.
pub fn select_evidence<T, I: EvidenceIndex<T>>(
    findings: &[Finding<T>],
    voter: bool,
    max: usize,
    index: &mut I,
) -> Vec<Selected> {
    for f in findings {
        match f {
            Finding::Bind(g, t) => index.bind(*g, t),
            Finding::Release(t) => index.release(t),
            Finding::Seal(g, t) => index.seal(*g, t),
            _ => {}
        }
    }
    let mut out = Vec::with_capacity(findings.len());
    for f in findings {
        let log = match f {
            Finding::Bind(..) => true,
            Finding::Release(t) => index.bound(t),
            Finding::Seal(g, t) => index.bound_at(*g, t),
            _ => false,
        };
        let kept = log
            || match f {
                Finding::Vote { member } => voter || index.any_bound() || *member,
                Finding::Unverifiable(t) => {
                    index.bound(t) && !index.dead(t) && index.take_unverified(t, max)
                }
                _ => false,
            };
        out.push(Selected { log, kept });
    }
    out
}

/// `(v["gen"], v["tid"])` of one of our votes.
fn vote_key(v: &Json) -> Option<(i128, String)> {
    Some((v.get("gen")?.as_int()?, v.get("tid")?.as_str()?.to_string()))
}

/// The checkpoint set `entries` of a charter whose body's `checkpoint` is `body_ck`, as
/// `{sigil: (gen, tid)}` (`Witness._checkpoint_for`). A body without one has the empty set.
pub(crate) fn checkpoint_for(
    body_ck: Option<&Json>,
    entries: Option<&Json>,
) -> Result<HashMap<String, (i128, String)>, Error> {
    let entries = entries.filter(|e| !e.is_null());
    let Some(ck) = body_ck else {
        return match entries {
            None => Ok(HashMap::new()),
            Some(Json::Arr(a)) if a.is_empty() => Ok(HashMap::new()),
            Some(_) => rejected("this charter carries no checkpoint"),
        };
    };
    match entries {
        Some(e) if valid_checkpoint_set(e) && ck.as_str() == Some(checkpoint_hash(e).as_str()) => {
            Ok(e.as_arr()
                .expect("checked")
                .iter()
                .map(|x| {
                    let a = x.as_arr().expect("checked");
                    (
                        a[0].as_str().expect("checked").to_string(),
                        (
                            a[1].as_int().expect("checked"),
                            a[2].as_str().expect("checked").to_string(),
                        ),
                    )
                })
                .collect())
        }
        _ => rejected("checkpoint set does not match the charter"),
    }
}

/// Written with every settled or checkpointed record (`Witness._format_entry`): a binary from
/// before compaction refuses the unknown entry kind instead of opening a store whose
/// checkpointed records have no log to hand over. Retain format 3 after stamp-key pinning.
/// Always true; the crash sweep's `stamp_not_persisted` mutant (a burn that is never written) says no.
fn keep_stamp_burns() -> bool {
    #[cfg(feature = "failpoints")]
    return !crate::failpoint::mutant("stamp_not_persisted");
    #[cfg(not(feature = "failpoints"))]
    true
}

/// The durable fact that a stamp serial was redeemed.
fn stamp_entry(serial: String) -> Entry {
    ("stamp".into(), serial, Json::Bool(true))
}

fn format_entry(store_format: i128) -> Entry {
    (
        "format".into(),
        String::new(),
        Json::Int(2.max(store_format)),
    )
}

#[cfg(test)]
mod stamp_format_tests {
    use super::*;

    #[test]
    fn compacted_records_preserve_pinned_stamp_format() {
        // SETTLE and checkpointed ADOPT both use this writer.
        assert_eq!(format_entry(0).2, Json::Int(2));
        assert_eq!(format_entry(3).2, Json::Int(3));
    }
}

#[cfg(test)]
mod vote_meaning_tests {
    use super::*;

    #[test]
    fn one_vote_per_key_and_transition_the_latest_version_standing_for_the_rest() {
        let vote = |witness: &str, version: i128| {
            let v = obj([
                ("witness", Json::str(witness)),
                ("gen", Json::Int(0)),
                ("tid", Json::str("t")),
                ("version", Json::Int(version)),
            ]);
            obj([("kind", "vote".into()), ("vote", v)])
        };
        let entries = vec![vote("a", 0), vote("b", 0), vote("a", 2), vote("a", 1)];
        let kept = compact_evidence("s", entries, &HashSet::new(), false);
        assert_eq!(kept, vec![vote("a", 2), vote("b", 0)]);
    }
}

#[cfg(test)]
mod certificate_version_tests {
    use super::*;

    #[test]
    fn a_later_versions_certificate_does_not_cover_an_earlier_one() {
        let log = [obj([
            ("kind", "expired".into()),
            ("version", Json::Int(2)),
            ("gen", Json::Int(0)),
            ("tid", Json::str("t")),
            ("expires", Json::Int(10)),
            ("stored", Json::Bool(true)),
        ])];
        assert!(!covered(&log, 0, "t", 10, true, 1));
        assert!(covered(&log, 0, "t", 10, true, 2));
        assert!(covered(&log, 0, "t", 10, false, 3));
    }
}
