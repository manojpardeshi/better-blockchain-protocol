//! Votes, seals, equivocation proofs and death proofs (SPEC §3.6, §3.8, §3.9).
//!
//! Mirrors `sigil/proofs.py`, with one deliberate difference: a seal's vote entries must be
//! exactly `{witness, time, sig}` (SPEC §3.6). The reference builds each vote as
//! `dict(common, **entry)`, so extra keys in an entry silently *override* the seal-level
//! `constellation`/`version`/`sigil`/`gen`/`tid`; a seal can then be assembled from votes for
//! other transitions (or another constellation) and still verify. This implementation refuses
//! such seals. See docs/BENCHMARKS.md, "Compatibility notes".

use std::collections::HashSet;

use crate::charter::{quorum, Charter, Registry};
use crate::crypto::{decode_pk, decode_sig, signing_message, verify, verify_many, SigCheck};
use crate::json::{Json, Map};
use crate::model::{release_payload, sigil_of, vote_payload};

/// A vote's signature check, if the vote is complete and its key and signature decode.
fn vote_check(v: &Json, charter: Option<&Charter>) -> Option<SigCheck> {
    let payload = vote_payload(v)?;
    // A signature over `1.0` or `true` verifies, but it is not the generation 1: numbers are
    // integers and names are strings (docs/WIRE.md "Canonical forms").
    let int = |k| v.get(k).and_then(Json::as_int).is_some();
    let text = |k| v.get(k).and_then(Json::as_str).is_some();
    if !(["version", "gen", "time"].into_iter().all(int)
        && ["constellation", "sigil", "tid"].into_iter().all(text))
    {
        return None;
    }
    let pk_str = v.get("witness")?.as_str()?;
    let pk = match charter.and_then(|c| c.keys.get(pk_str)) {
        Some(k) => *k,
        None => decode_pk(pk_str)?,
    };
    let sig = decode_sig(v.get("sig")?.as_str()?)?;
    Some(SigCheck {
        pk,
        msg: signing_message("vote", &payload),
        sig,
    })
}

/// `verify_vote`: the vote's signature by its own `witness` key is valid.
pub fn verify_vote(v: &Json) -> bool {
    vote_check(v, None).is_some_and(|c| verify_many(&[c], false)[0])
}

/// `_counted_witnesses`: distinct, non-convicted members of one charter version with valid
/// votes. `None` means "not a consistent set of votes from a known charter" (the reference's
/// `(set(), None)`, or an exception it would turn into `False`).
pub fn counted_witnesses<'r>(
    votes: &[Json],
    registry: &'r Registry,
    convicted: &HashSet<String>,
    batch: bool,
) -> Option<(HashSet<String>, &'r Charter)> {
    let first = votes.first()?;
    let cid = first.get("constellation")?.as_str()?;
    let version = first.get("version")?.as_int()?;
    let charter = registry.charter(cid, version)?;
    let mut counted = HashSet::new();
    let consistent = tally(
        votes.len(),
        |i| {
            let v = &votes[i];
            ballot_of(
                v.get("constellation").and_then(Json::as_str),
                v.get("version").and_then(Json::as_int),
                v.get("witness").and_then(Json::as_str),
                (cid, version),
                |pk| charter.is_member(pk),
                |pk| convicted.contains(pk),
            )
        },
        &mut HashGroups::default(),
        |i| vote_check(&votes[i], Some(charter)),
        |checks| verify_many(checks, batch),
        |c| verify_many(&[c], false)[0],
        |pk: &str| {
            counted.insert(pk.to_string());
        },
    );
    consistent.then_some((counted, charter))
}

/// What one vote of a set contributes to the tally.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ballot<K> {
    /// Unreadable, or of another constellation or charter version: the whole set counts nothing.
    Inconsistent,
    /// Of a key that is not a member, or is convicted: passed over.
    Ineligible,
    /// A vote of the eligible member `K`.
    Of(K),
}

/// The membership and conviction step of the tally: what a vote with these fields contributes to
/// a set of votes of `(cid, charter_version)`.
pub fn ballot_of<'v>(
    constellation: Option<&str>,
    version: Option<i128>,
    signer: Option<&'v str>,
    (cid, charter_version): (&str, i128),
    member: impl FnOnce(&str) -> bool,
    convicted: impl FnOnce(&str) -> bool,
) -> Ballot<&'v str> {
    match (constellation, version, signer) {
        (Some(c), Some(v), Some(pk)) if c == cid && v == charter_version => {
            if member(pk) && !convicted(pk) {
                Ballot::Of(pk)
            } else {
                Ballot::Ineligible
            }
        }
        _ => Ballot::Inconsistent,
    }
}

/// Votes (by index) grouped by signer. [`HashGroups`] is the shipped one; the Kani harness gives
/// [`group_votes`] a fixed-size one.
pub trait Groups<K> {
    type Votes: AsRef<[usize]>;
    /// Append `vote` to the group of `signer`, which is created, last, if there is none.
    fn add(&mut self, signer: K, vote: usize);
    /// The groups, in the order they were created.
    fn all(&self) -> &[(K, Self::Votes)];
}

#[derive(Default)]
struct HashGroups<'a> {
    by_pk: Vec<(&'a str, Vec<usize>)>,
    index: std::collections::HashMap<&'a str, usize>,
}

impl<'a> Groups<&'a str> for HashGroups<'a> {
    type Votes = Vec<usize>;
    fn add(&mut self, pk: &'a str, vote: usize) {
        match self.index.get(pk) {
            Some(&i) => self.by_pk[i].1.push(vote),
            None => {
                self.index.insert(pk, self.by_pk.len());
                self.by_pk.push((pk, vec![vote]));
            }
        }
    }
    fn all(&self) -> &[(&'a str, Vec<usize>)] {
        &self.by_pk
    }
}

/// The grouping step of the tally, over votes `0..votes`: each eligible signer's votes, in order.
/// `false` (and the groups mean nothing) if any vote is inconsistent with the set.
pub fn group_votes<K>(
    votes: usize,
    ballot: impl Fn(usize) -> Ballot<K>,
    groups: &mut impl Groups<K>,
) -> bool {
    for i in 0..votes {
        match ballot(i) {
            Ballot::Inconsistent => return false,
            Ballot::Ineligible => {}
            Ballot::Of(k) => groups.add(k, i),
        }
    }
    true
}

/// [`group_votes`], then [`valid_signers`] over the groups: the whole tally.
pub fn tally<K: Copy, C>(
    votes: usize,
    ballot: impl Fn(usize) -> Ballot<K>,
    groups: &mut impl Groups<K>,
    prepare: impl Fn(usize) -> Option<C>,
    verify_all: impl FnOnce(&[C]) -> Vec<bool>,
    verify_one: impl Fn(C) -> bool,
    count: impl FnMut(K),
) -> bool {
    // Candidates: the first vote of each distinct, eligible member; later duplicates are only
    // looked at if an earlier vote by the same key turns out invalid (as in the reference).
    let consistent = group_votes(votes, ballot, groups);
    if consistent {
        valid_signers(groups.all(), |&i| prepare(i), verify_all, verify_one, count);
    }
    consistent
}

/// The signers that count, of `groups` of `(signer, their votes in order)`, at least one vote
/// each: the first vote of every signer is checked in one `verify_all` (which may batch), and
/// for a signer whose first vote is incomplete or invalid the later ones are tried one by one.
/// `count` is called once for each signer with a valid vote, and for no other.
pub fn valid_signers<K: Copy, V, S: AsRef<[V]>, C>(
    groups: &[(K, S)],
    prepare: impl Fn(&V) -> Option<C>,
    verify_all: impl FnOnce(&[C]) -> Vec<bool>,
    verify_one: impl Fn(C) -> bool,
    mut count: impl FnMut(K),
) {
    let mut checks = Vec::with_capacity(groups.len());
    let mut owners = Vec::with_capacity(groups.len());
    for (i, (_, vs)) in groups.iter().enumerate() {
        if let Some(c) = prepare(&vs.as_ref()[0]) {
            checks.push(c);
            owners.push(i);
        }
    }
    let mut first_ok = vec![false; groups.len()];
    for (ok, i) in verify_all(&checks).into_iter().zip(owners) {
        first_ok[i] = ok;
    }
    for ((k, vs), ok) in groups.iter().zip(first_ok) {
        if ok
            || vs.as_ref()[1..]
                .iter()
                .any(|v| prepare(v).is_some_and(&verify_one))
        {
            count(*k);
        }
    }
}

const SEAL_COMMON: [&str; 5] = ["constellation", "version", "sigil", "gen", "tid"];

/// What [`seal_common`] and [`seal_entry_vote`] need of a JSON object. [`Map`] is the shipped
/// one; the Kani harness gives them a small array one (`Map` is out of its reach).
pub trait Fields: Default + Clone {
    type Value: Clone;
    fn field(&self, key: &str) -> Option<&Self::Value>;
    fn count(&self) -> usize;
    /// Insert or replace.
    fn set(&mut self, key: &str, value: Self::Value);
    fn each(&self) -> impl Iterator<Item = (&str, &Self::Value)>;
}

impl Fields for Map {
    type Value = Json;
    fn field(&self, key: &str) -> Option<&Json> {
        self.get(key)
    }
    fn count(&self) -> usize {
        self.len()
    }
    fn set(&mut self, key: &str, value: Json) {
        self.insert(key.to_string(), value);
    }
    fn each(&self) -> impl Iterator<Item = (&str, &Json)> {
        self.iter().map(|(k, v)| (k.as_str(), v))
    }
}

/// The five fields every vote of `seal` shares; `None` if one is missing.
pub fn seal_common<O: Fields>(seal: &O) -> Option<O> {
    let mut common = O::default();
    for k in SEAL_COMMON {
        common.set(k, seal.field(k)?.clone());
    }
    Some(common)
}

/// The vote one seal entry stands for: `common` plus the entry, which must be exactly
/// `{witness, time, sig}` (so it cannot override a common field).
pub fn seal_entry_vote<O: Fields>(common: &O, entry: &O) -> Option<O> {
    if entry.count() != 3
        || !["witness", "time", "sig"]
            .iter()
            .all(|k| entry.field(k).is_some())
    {
        return None;
    }
    let mut v = common.clone();
    for (k, x) in entry.each() {
        v.set(k, x.clone());
    }
    Some(v)
}

/// The loop of [`votes_of_seal`] over a seal's entries: `push` gets `step` of each, in order;
/// `None` as soon as one has none. It knows nothing about entries or votes but `step`.
pub fn collect_votes<E, V>(
    entries: &[E],
    step: impl Fn(&E) -> Option<V>,
    mut push: impl FnMut(V),
) -> Option<()> {
    for e in entries {
        push(step(e)?);
    }
    Some(())
}

/// What [`votes_of_seal_in`] needs of a JSON value. [`Json`] is the shipped one; the Kani
/// harness gives it a small model (`Json` and `Map` are out of its reach).
pub trait SealValue: Sized {
    type Object: Fields;
    /// The object this value is, if it is one.
    fn object(&self) -> Option<&Self::Object>;
    /// The list `object` holds under `key`, if it holds one there.
    fn list<'a>(object: &'a Self::Object, key: &str) -> Option<&'a [Self]>;
    /// The value that is `object`.
    fn of(object: Self::Object) -> Self;
}

impl SealValue for Json {
    type Object = Map;
    fn object(&self) -> Option<&Map> {
        self.as_obj()
    }
    fn list<'a>(object: &'a Map, key: &str) -> Option<&'a [Json]> {
        object.get(key)?.as_arr().map(Vec::as_slice)
    }
    fn of(object: Map) -> Json {
        Json::Obj(object)
    }
}

/// [`votes_of_seal`], over any [`SealValue`].
pub fn votes_of_seal_in<V: SealValue>(seal: &V) -> Option<Vec<V>> {
    let s = seal.object()?;
    let common = seal_common(s)?;
    let entries = V::list(s, "votes")?;
    let mut out = Vec::with_capacity(entries.len());
    collect_votes(
        entries,
        |e| Some(V::of(seal_entry_vote(&common, e.object()?)?)),
        |v| out.push(v),
    )?;
    Some(out)
}

/// `votes_of_seal`, refusing entries that are not exactly `{witness, time, sig}`.
pub fn votes_of_seal(seal: &Json) -> Option<Vec<Json>> {
    votes_of_seal_in(seal)
}

/// The verdict of [`verify_seal`]: the seal gave votes, the tally of them succeeded with
/// `(signers counted, members of the charter version)`, and the signers are a quorum.
pub fn seal_verdict<W>(
    votes: Option<W>,
    tallied: impl FnOnce(W) -> Option<(usize, usize)>,
) -> bool {
    votes
        .and_then(tallied)
        .is_some_and(|(counted, members)| counted >= quorum(members))
}

/// `verify_seal`: at least a quorum of distinct, non-convicted members voted for exactly the
/// seal's `(constellation, version, sigil, gen, tid)`.
pub fn verify_seal(
    seal: &Json,
    registry: &Registry,
    convicted: &HashSet<String>,
    batch: bool,
) -> bool {
    seal_verdict(votes_of_seal(seal), |votes| {
        counted_witnesses(&votes, registry, convicted, batch)
            .map(|(counted, charter)| (counted.len(), charter.witnesses.len()))
    })
}

/// `quorum_signed`: do `need` of this seal's votes verify? Stops as soon as they no longer can, so a seal of
/// forged signatures costs `votes - need + 1` verifications and no more. A pre-check for a witness that must
/// ration work (SPEC §5.1 step 4b): the caller has already required distinct charter members, and still judges
/// the seal with [`verify_seal`].
pub fn quorum_signed(seal: &Json, need: usize) -> bool {
    let Some(votes) = votes_of_seal(seal) else {
        return false;
    };
    let Some(mut spare) = votes.len().checked_sub(need) else {
        return false;
    };
    for v in &votes {
        if !verify_vote(v) {
            let Some(left) = spare.checked_sub(1) else {
                return false;
            };
            spare = left;
        }
    }
    true
}

/// `verify_equivocation`: two valid votes by one witness, same constellation, sigil and
/// generation, different transitions.
pub fn verify_equivocation(proof: &Json, batch: bool) -> bool {
    let (Some(a), Some(b)) = (proof.get("a"), proof.get("b")) else {
        return false;
    };
    let same_str = |k: &str| matches!((a.get(k), b.get(k)), (Some(Json::Str(x)), Some(Json::Str(y))) if x == y);
    let same_gen =
        matches!((a.get("gen"), b.get("gen")), (Some(Json::Int(x)), Some(Json::Int(y))) if x == y);
    let differ =
        matches!((a.get("tid"), b.get("tid")), (Some(Json::Str(x)), Some(Json::Str(y))) if x != y);
    if !(same_str("witness")
        && same_str("constellation")
        && same_str("sigil")
        && same_gen
        && differ)
    {
        return false;
    }
    match (vote_check(a, None), vote_check(b, None)) {
        (Some(x), Some(y)) => verify_many(&[x, y], batch).iter().all(|ok| *ok),
        _ => false,
    }
}

/// `verify_ack`: a mirror ack's signature by its own `member` key (SPEC §5.5).
pub fn verify_ack(a: &Json) -> bool {
    let (Some(payload), Some(member), Some(sig)) = (
        crate::model::ack_payload(a),
        a.get("member").and_then(Json::as_str),
        a.get("sig").and_then(Json::as_str),
    ) else {
        return false;
    };
    crate::crypto::verify(member, "mirror", &payload, sig)
}

/// `verify_heartbeat`: a heartbeat's signature by its own `witness` key (SPEC §5.5).
pub fn verify_heartbeat(h: &Json) -> bool {
    let (Some(payload), Some(witness), Some(sig)) = (
        crate::model::heartbeat_payload(h),
        h.get("witness").and_then(Json::as_str),
        h.get("sig").and_then(Json::as_str),
    ) else {
        return false;
    };
    crate::crypto::verify(witness, "heartbeat", &payload, sig)
}

/// `acked_by`: the distinct members of `committee` with a valid mirror ack for exactly
/// `(cid, version, sigil, gen, tid)`. Like the reference, `acks` must be a list, at most
/// `4 * |committee| + 4` entries are looked at, only a member's first ack for this binding is
/// verified (one signature check per member), and anything else (malformed entries, other
/// bindings, keys outside the committee) is ignored.
pub fn acked_by(
    acks: Option<&Json>,
    committee: &[String],
    cid: &str,
    version: i128,
    sigil: &str,
    gen: i128,
    tid: &str,
) -> HashSet<String> {
    let mut out = HashSet::new();
    let Some(Json::Arr(acks)) = acks else {
        return out;
    };
    let members: HashSet<&str> = committee.iter().map(String::as_str).collect();
    let mut tried: HashSet<&str> = HashSet::new();
    let str_is =
        |a: &Json, k: &str, want: &str| matches!(a.get(k), Some(Json::Str(x)) if x == want);
    let int_is =
        |a: &Json, k: &str, want: i128| matches!(a.get(k), Some(Json::Int(x)) if *x == want);
    for a in acks.iter().take(4 * members.len() + 4) {
        let Some(member) = a.get("member").and_then(Json::as_str) else {
            continue;
        };
        if members.contains(member)
            && !tried.contains(member)
            && str_is(a, "constellation", cid)
            && int_is(a, "version", version)
            && str_is(a, "sigil", sigil)
            && int_is(a, "gen", gen)
            && str_is(a, "tid", tid)
        {
            tried.insert(member);
            if verify_ack(a) {
                out.insert(member.to_string());
            }
        }
    }
    out
}

/// `proves_dead`: does `proof` show that transition `tid` (with `header`) can never be sealed?
/// The evidence must come from the target sigil's home (SPEC §3.9).
/// Signing domains of a release certificate (SPEC §5.8): a member's and a standby member's statement.
pub const RELEASE_WITNESS: &str = "unheld";
pub const RELEASE_STANDBY: &str = "unmirrored";
/// ... and of their storage receipts, which make a certificate final.
pub const STORED_WITNESS: &str = "stored";
pub const STORED_STANDBY: &str = "stored_mirror";

/// `release_cert_key`: `(gen, tid, expires)` if `entry` is a valid release certificate of `sigil` in
/// `cid`: every member of the charter version it names signed it, and so did **every** member of that
/// version's successor committee if it has one; every signature verifies and no other key is listed. All,
/// not a quorum: a standby member left out may be the only one that holds the binding (SPEC §5.8).
///
/// Two forms: a **bare** certificate carries the UNHELD statements; a **final** one says `"stored": true`
/// and carries, over the same payload, every signer's receipt of having stored the bare one.
pub fn release_cert_key(
    sigil: &str,
    entry: &Json,
    cid: &str,
    registry: &Registry,
) -> Option<(i128, String, i128)> {
    let int = |k: &str| match entry.get(k) {
        Some(Json::Int(v)) if (0..(1i128 << 62)).contains(v) => Some(*v),
        _ => None,
    };
    let hash = |s: &str| crate::charter::is_hash_str(s);
    if entry.get("kind").and_then(Json::as_str) != Some("expired") || !hash(sigil) {
        return None;
    }
    let (version, gen, expires) = (int("version")?, int("gen")?, int("expires")?);
    let tid = entry.get("tid")?.as_str().filter(|t| hash(t))?;
    let sigs = entry.get("sigs")?.as_obj()?;
    let standby = entry.get("standby")?.as_obj()?;
    let charter = registry.charter(cid, version)?;
    let members: HashSet<&str> = charter.witnesses.iter().map(String::as_str).collect();
    let committee: HashSet<&str> = charter
        .successor
        .as_ref()
        .map(|k| k.committee.iter().map(String::as_str).collect())
        .unwrap_or_default();
    if sigs.len() != members.len()
        || !sigs.keys().all(|k| members.contains(k.as_str()))
        || standby.len() != committee.len()
        || !standby.keys().all(|k| committee.contains(k.as_str()))
    {
        return None;
    }
    let (by_member, by_standby) = match entry.get("stored") {
        None => (RELEASE_WITNESS, RELEASE_STANDBY),
        Some(Json::Bool(true)) => (STORED_WITNESS, STORED_STANDBY),
        Some(_) => return None,
    };
    let body = release_payload(cid, version, sigil, gen, tid, expires);
    let all = |m: &crate::json::Map, tag: &str| {
        m.iter()
            .all(|(pk, s)| s.as_str().is_some_and(|s| verify(pk, tag, &body, s)))
    };
    (all(sigs, by_member) && all(standby, by_standby)).then(|| (gen, tid.to_string(), expires))
}

/// `unverifiable_death`: does `proof` pass every check of [`proves_dead`] that needs no charter,
/// while the charter version its evidence names is one `registry` does not know (no chain for the
/// home, or not that version yet)? It cannot be verified here, but may be by someone who knows it.
pub fn unverifiable_death(header: &Json, tid: &str, proof: &Json, registry: &Registry) -> bool {
    unverifiable_inner(header, tid, proof, registry).unwrap_or(false)
}

fn unverifiable_inner(header: &Json, tid: &str, proof: &Json, registry: &Registry) -> Option<bool> {
    let target = proof.get("sigil")?.as_str()?;
    let gen = proof.get("gen")?.as_int()?;
    let wanted = Json::Arr(vec![Json::str(target), Json::Int(gen)]);
    let p = proof.get("parcel")?;
    let home = p.get("home")?;
    if !header.get("inputs")?.as_arr()?.contains(&wanted)
        || sigil_of(home, p.get("lock")?, p.get("salt")?) != target
    {
        return Some(false);
    }
    let home = home.as_str()?;
    let str_is = |v: &Json, k: &str, want: &str| v.get(k).and_then(Json::as_str) == Some(want);
    let other_tid = |v: &Json| {
        v.get("tid")
            .and_then(Json::as_str)
            .is_some_and(|t| t != tid)
    };
    let version = match proof.get("kind")?.as_str()? {
        "seal" => {
            let seal = proof.get("seal")?;
            let votes = votes_of_seal(seal)?;
            if !(str_is(seal, "sigil", target)
                && seal.get("gen")?.as_int()? == gen
                && other_tid(seal)
                && str_is(seal, "constellation", home)
                && !votes.is_empty())
            {
                return Some(false);
            }
            seal.get("version")?.as_int()?
        }
        "votes" => {
            let votes = proof.get("votes")?.as_arr()?;
            let version = votes.first()?.get("version")?.as_int()?;
            for v in votes {
                if !(str_is(v, "sigil", target)
                    && v.get("gen")?.as_int()? == gen
                    && other_tid(v)
                    && str_is(v, "constellation", home)
                    && v.get("version")?.as_int()? == version)
                {
                    return Some(false);
                }
            }
            version
        }
        _ => return Some(false),
    };
    Some(registry.charter(home, version).is_none())
}

pub fn proves_dead(
    header: &Json,
    tid: &str,
    proof: &Json,
    registry: &Registry,
    batch: bool,
) -> bool {
    proves_dead_inner(header, tid, proof, registry, batch).unwrap_or(false)
}

fn proves_dead_inner(
    header: &Json,
    tid: &str,
    proof: &Json,
    registry: &Registry,
    batch: bool,
) -> Option<bool> {
    let target = proof.get("sigil")?.as_str()?;
    let gen = proof.get("gen")?.as_int()?;
    let wanted = Json::Arr(vec![Json::str(target), Json::Int(gen)]);
    if !header.get("inputs")?.as_arr()?.contains(&wanted) {
        return Some(false);
    }
    let p = proof.get("parcel")?;
    let home = p.get("home")?;
    if sigil_of(home, p.get("lock")?, p.get("salt")?) != target {
        return Some(false);
    }
    let home = home.as_str()?;
    let str_is = |v: &Json, k: &str, want: &str| v.get(k).and_then(Json::as_str) == Some(want);
    let other_tid = |v: &Json| {
        v.get("tid")
            .and_then(Json::as_str)
            .is_some_and(|t| t != tid)
    };
    match proof.get("kind")?.as_str()? {
        "seal" => {
            let seal = proof.get("seal")?;
            Some(
                str_is(seal, "sigil", target)
                    && seal.get("gen")?.as_int()? == gen
                    && other_tid(seal)
                    && str_is(seal, "constellation", home)
                    && verify_seal(seal, registry, &HashSet::new(), batch),
            )
        }
        "votes" => {
            let votes = proof.get("votes")?.as_arr()?;
            for v in votes {
                if !(str_is(v, "sigil", target)
                    && v.get("gen")?.as_int()? == gen
                    && other_tid(v)
                    && str_is(v, "constellation", home))
                {
                    return Some(false);
                }
            }
            let (counted, charter) = counted_witnesses(votes, registry, &HashSet::new(), batch)?;
            Some(counted.len() >= quorum(charter.witnesses.len()))
        }
        _ => Some(false),
    }
}

/// One input of a settlement certificate: `(sigil, gen, home, seal)`.
pub type SettledInput = (String, i128, String, Json);

/// `parse_settlement`: the shape of a settlement certificate (SPEC §3.12), without its
/// signatures. `(tid, inputs)` in header order, or `None` if malformed: inputs and header
/// disagree, a parcel does not hash to its sigil, or a seal names another sigil, generation,
/// transition or home.
pub fn parse_settlement(cert: &Json) -> Option<(String, Vec<SettledInput>)> {
    let header = cert.get("header")?;
    let ins = cert.get("inputs")?.as_arr()?;
    let hin = header.get("inputs")?.as_arr()?;
    if ins.is_empty() || ins.len() != hin.len() {
        return None;
    }
    let tid = crate::model::transition_id(header);
    let mut out = Vec::with_capacity(ins.len());
    let mut seen: HashSet<&str> = HashSet::new();
    for (pair, e) in hin.iter().zip(ins) {
        let [s, g] = <&[Json; 2]>::try_from(pair.as_arr()?.as_slice()).ok()?;
        let (s, g) = (s.as_str()?, g.as_int()?);
        let p = e.get("parcel")?;
        let seal = e.get("seal")?;
        if seen.contains(s)
            || !(0..(1i128 << 62)).contains(&g)
            || p.as_obj().is_none()
            || seal.as_obj().is_none()
        {
            return None;
        }
        let home = p.get("home")?;
        if sigil_of(home, p.get("lock")?, p.get("salt")?) != s {
            return None;
        }
        let home = home.as_str()?;
        let str_is = |k: &str, want: &str| seal.get(k).and_then(Json::as_str) == Some(want);
        if !(str_is("sigil", s)
            && seal.get("gen")?.as_int()? == g
            && str_is("tid", &tid)
            && str_is("constellation", home))
        {
            return None;
        }
        seen.insert(s);
        out.push((s.to_string(), g, home.to_string(), seal.clone()));
    }
    Some((tid, out))
}
