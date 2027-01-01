//! Successor committees (SPEC §3.7, §5.5): standby members who mirror a charter version and
//! succeed it. Mirrors `sigil/succession.py`.
//!
//! A charter may name a successor committee. Its members are *standby members*: while the
//! version lives they store every binding a client asks them to (MIRROR) and answer with a
//! signed *mirror ack*; a witness of the version creates a vote only with acks from a quorum of
//! the committee (SPEC §5.1). When the version is to be replaced (cooperatively, because its
//! members froze and signed the next charter, or after a dead-man period of silence) a standby
//! member signs the next charter and *fences*: it never stores anything for that version again.
//! The new version's members ADOPT from the signing standby members' mirror logs, so they
//! inherit every binding behind every vote the old version ever cast, even if that version was
//! only partitioned and comes back. Safety against a second seal needs no clock: the dead-man
//! period only decides when an honest standby member is willing to sign without the version's
//! cooperation. One clock check is there for the owner: a new binding is stored only while its
//! authorisation is live, or on a seal of it ([`Standby::mirror_bind`]), so a payment the owner
//! released as failed does not come back.
//!
//! Every state change is submitted to the store before the call returns, and the caller waits
//! for it to be durable before it answers (as for the witness). A restart starts a new
//! observation window, so a member never declares a version dead because of heartbeats it
//! missed while down.
//!
//! What one client can make a member store is bounded like a witness's records: MIRROR takes an
//! authorisation of at most [`MAX_AUTH_BYTES`], only below generation [`MAX_GEN`], and at most
//! [`MAX_MIRROR_TIDS`] transitions per sigil and generation; a release entry needs a death proof
//! of at most [`MAX_PROOF_BYTES`] for a binding the member holds. Each refusal only withholds an
//! ack (no ack, no vote), which costs liveness, never safety. The handover of STANDBY, like
//! ADOPT, keeps every verifiable entry it is given, each meaning once and in bounded form
//! (`compact_evidence`), and drops the rest.

use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, RwLock};
use std::time::Instant;

use crate::charter::{
    charter_hash, quorum, short, Registry, Successor, MAX_CHARTER_BYTES, MAX_WITNESSES,
};
use crate::crypto::{verify, KeyPair};
use crate::gossip::{check_message, CowRegistry, GossipStore};
use crate::json::{obj, Json};
use crate::model::{ack_payload, release_payload, transition_id};
use crate::paging::{self, Source};
use crate::proofs::{
    proves_dead, release_cert_key, verify_heartbeat, verify_seal, RELEASE_STANDBY, STORED_STANDBY,
};
use crate::store::{charter_entries, charter_entry, restore_charters, Entry, Loaded, Store};
use crate::witness::checkpoint_for;
use crate::witness::{
    authorises, bind_key, certs_of, classify_evidence, compact_evidence, covered, features,
    release_request, reply_auth, retired_ok, stored_payload, vetoed, with_certificate, Clock,
    Error, HandoverSize, Outcome, MAX_AUTH_BYTES, MAX_CERT_BYTES, MAX_GEN, MAX_PROOF_BYTES,
    MAX_SEAL_BYTES, MAX_STATUS_AUTHS, MAX_STATUS_SCAN,
};

/// Distinct transitions a member mirrors per (sigil, generation) (`succession.MAX_MIRROR_TIDS`).
/// Only the owner can authorise its sigil, so the cap only ever limits an owner flooding its own
/// sigil.
pub const MAX_MIRROR_TIDS: usize = 4;

fn rejected<T>(msg: &str) -> Result<T, Error> {
    Err(Error::Rejected(msg.to_string()))
}

fn bad<T>(msg: &str) -> Result<T, Error> {
    Err(Error::BadRequest(msg.to_string()))
}

struct State {
    /// `(cid, version)` stood by for (`None` while awaiting STANDBY).
    member: Option<(String, i128)>,
    /// sigil -> log entries (handover evidence + mirrored).
    mirror: HashMap<String, Vec<Json>>,
    /// `(sigil, gen, tid)` of every verified binding stored.
    mirrored: HashSet<(String, i128, String)>,
    /// `(sigil, gen)` -> how many of them.
    tids: HashMap<(String, i128), usize>,
    /// sigil -> `(gen, tid)` of its mirrored bindings, for STATUS.
    by_sigil: HashMap<String, HashSet<(i128, String)>>,
    /// The hash of the one successor we signed (we fenced for it).
    fenced_for: Option<String>,
    /// member pk -> when it last answered one of our challenges.
    heard: HashMap<String, i128>,
    /// The start of our observation window.
    since: i128,
    /// Our version's checkpoint set (SPEC §5.7), as given at STANDBY.
    checkpoint: Json,
}

impl State {
    fn set_mirrored(&mut self, binds: HashSet<(String, i128, String)>) {
        self.mirrored.clear();
        self.tids.clear();
        self.by_sigil.clear();
        for (s, g, t) in binds {
            self.add_mirrored(s, g, t);
        }
    }

    fn add_mirrored(&mut self, sigil: String, gen: i128, tid: String) {
        let key = (sigil.clone(), gen);
        if self.mirrored.insert((sigil.clone(), gen, tid.clone())) {
            *self.tids.entry(key).or_insert(0) += 1;
            self.by_sigil.entry(sigil).or_default().insert((gen, tid));
        }
    }
}

/// `_bindings`: the `(sigil, gen, tid)` of every bind entry of a mirror log that verifies.
fn bindings(mirror: &HashMap<String, Vec<Json>>, batch: bool) -> HashSet<(String, i128, String)> {
    let mut out = HashSet::new();
    for (sigil, log) in mirror {
        let sigil_j = Json::str(sigil);
        for e in log {
            if e.get("kind").and_then(Json::as_str) != Some("bind") {
                continue;
            }
            let auth = e
                .get("auth")
                .cloned()
                .unwrap_or(Json::Obj(Default::default()));
            if let Ok(Some((g, t))) = authorises(&sigil_j, &auth, None, batch) {
                out.insert((sigil.clone(), g, t));
            }
        }
    }
    out
}

/// The reference's `next_charter == charter_body(...)` with string witness keys: exactly the
/// keys `name, version, witnesses, prev` and an optional valid `successor`, and a non-empty list
/// of at most [`MAX_WITNESSES`] distinct string keys.
pub(crate) fn well_formed_body(b: &Json) -> bool {
    let Some(m) = b.as_obj() else { return false };
    const KEYS: [&str; 4] = ["name", "version", "witnesses", "prev"];
    if !KEYS.iter().all(|k| m.contains_key(k)) {
        return false;
    }
    for (k, v) in m {
        let ok = KEYS.contains(&k.as_str())
            || (k == "successor" && Successor::parse(v).is_ok())
            || (k == "checkpoint" && crate::charter::is_hash(v))
            || (k == "evidence" && matches!(v, Json::Bool(true)));
        if !ok {
            return false;
        }
    }
    let Some(ws) = m["witnesses"].as_arr() else {
        return false;
    };
    let mut keys = Vec::with_capacity(ws.len());
    for w in ws {
        match w.as_str() {
            Some(s) => keys.push(s),
            None => return false,
        }
    }
    let n = keys.len();
    keys.sort_unstable();
    keys.dedup();
    n > 0 && keys.len() == n && n <= MAX_WITNESSES
}

/// One member of a successor committee, standing by for one charter version at a time.
pub struct Standby {
    kp: KeyPair,
    pub pk: String,
    /// The charter registry; gossip replaces it with a longer one (copy on write).
    registry: RwLock<Arc<Registry>>,
    gossip: Mutex<GossipStore>,
    state: Mutex<State>,
    /// The SUCCEED snapshot being fetched in pages (taken under `state`'s lock, never before it).
    paged: Mutex<Option<paging::Capture>>,
    pub store: Arc<Store>,
    clock: Clock,
    /// Use Ed25519 batch verification for death proofs and gossip.
    pub batch_verify: bool,
    /// The constellations the registry file names: only their chains are persisted.
    keep: HashSet<String>,
    /// TLS settings for probing `https://` members; `None`: the system trust roots.
    probe_tls: RwLock<Option<crate::client::TlsConfig>>,
}

impl Standby {
    /// Restore a standby member from its store, exactly like `sigil.witnessd.build_standby`: a
    /// fresh store stands by for version 0 at once if the key is in version 0's committee and
    /// the constellation has not rotated; otherwise (or with `wait`) it waits for `/v0/standby`
    /// with the handover of a later version.
    pub fn open(
        kp: KeyPair,
        mut registry: Registry,
        cid: &str,
        store: Arc<Store>,
        loaded: Loaded,
        clock: Clock,
        wait: bool,
    ) -> Result<Standby, String> {
        // Charter chains learned before the restart: the registry file may predate them.
        let keep: HashSet<String> = registry.ids().map(str::to_string).collect();
        restore_charters(&mut registry, &loaded.charters);
        if !registry.contains(cid) {
            return Err(format!("constellation {cid} is not in the registry"));
        }
        match &loaded.pk {
            None => {
                let seq = store.submit(vec![("pk".into(), String::new(), Json::str(&kp.pk))]);
                store.wait(seq);
            }
            Some(pk) if *pk != kp.pk => return Err("store belongs to a different key".into()),
            _ => {}
        }
        let now = clock();
        let mut st = State {
            member: None,
            mirror: HashMap::new(),
            mirrored: HashSet::new(),
            tids: HashMap::new(),
            by_sigil: HashMap::new(),
            fenced_for: None,
            heard: HashMap::new(),
            since: now,
            checkpoint: Json::Arr(vec![]),
        };
        if let Some(sb) = &loaded.standby {
            let c = sb
                .get("constellation")
                .and_then(Json::as_str)
                .ok_or("corrupt standby entry")?;
            let v = sb
                .get("version")
                .and_then(Json::as_int)
                .ok_or("corrupt standby entry")?;
            let since = sb
                .get("since")
                .and_then(Json::as_int)
                .ok_or("corrupt standby entry")?;
            if c != cid {
                return Err(format!("store belongs to constellation {c}, not {cid}"));
            }
            // A restart starts a new observation window.
            st.since = since.max(now);
            let prefix = format!("{v}|");
            for (k, log) in &loaded.mirror {
                if let Some(sigil) = k.strip_prefix(&prefix) {
                    st.mirror.insert(
                        sigil.to_string(),
                        log.as_arr().ok_or("corrupt mirror entry")?.clone(),
                    );
                }
            }
            let binds = bindings(&st.mirror, true);
            st.set_mirrored(binds);
            if let Some(f) = &loaded.fenced {
                if f.get("constellation").and_then(Json::as_str) == Some(c)
                    && f.get("version").and_then(Json::as_int) == Some(v)
                {
                    st.fenced_for = f.get("charter").and_then(Json::as_str).map(str::to_string);
                }
            }
            if let Some(ck) = loaded.checkpoint.get(&v.to_string()) {
                st.checkpoint = ck.clone();
            }
            st.member = Some((c.to_string(), v));
        }
        let fresh = st.member.is_none();
        let s = Standby {
            pk: kp.pk.clone(),
            kp,
            registry: RwLock::new(Arc::new(registry)),
            gossip: Mutex::new(GossipStore::default()),
            state: Mutex::new(st),
            paged: Mutex::new(None),
            store,
            clock,
            batch_verify: false,
            keep,
            probe_tls: RwLock::new(None),
        };
        if fresh && !wait {
            let reg = s.registry();
            let chain = reg.chain(cid);
            let in_committee = chain
                .first()
                .and_then(|c| c.successor.as_ref())
                .is_some_and(|k| k.is_member(&s.pk));
            if !in_committee {
                return Err(format!(
                    "{} is not in the successor committee of {} version 0",
                    short(&s.pk),
                    short(cid)
                ));
            }
            if chain.len() > 1 {
                return Err(format!(
                    "{} has rotated past version 0: start with --wait for /v0/standby",
                    short(cid)
                ));
            }
            let (r, seq) = s.enter(&Json::str(cid), &Json::Int(0), &[], None);
            r.map_err(|e| format!("{e:?}"))?;
            s.store.wait(seq);
        }
        Ok(s)
    }

    pub fn now(&self) -> i128 {
        (self.clock)()
    }

    /// The current charter registry (a snapshot: gossip may replace it later).
    pub fn registry(&self) -> Arc<Registry> {
        self.registry.read().expect("registry lock").clone()
    }

    /// The `(cid, version)` stood by for, if any.
    pub fn member(&self) -> Option<(String, i128)> {
        self.state.lock().expect("state lock").member.clone()
    }

    pub fn fenced(&self) -> bool {
        self.state.lock().expect("state lock").fenced_for.is_some()
    }

    /// STANDBY: stand by for `(cid, version)` with the evidence its members adopt (SPEC §5.5):
    /// the freezing members' and previous committee's snapshots for a rotation, the signing
    /// standby members' for a succession, none for version 0. A member only moves forward, and
    /// acts for one version at a time; a retry for the version it stands by for changes nothing.
    /// With a checkpoint in the version's charter, `checkpoint` must be its set (SPEC §5.7); it
    /// is kept for the extension rule and handed on with nothing else.
    pub fn enter(
        &self,
        cid: &Json,
        version: &Json,
        snapshots: &[Json],
        checkpoint: Option<&Json>,
    ) -> Outcome {
        self.enter_from(cid, version, Source::Snapshots(snapshots), checkpoint)
    }

    /// [`Standby::enter`] from the snapshots of a request or the pages of a paged one.
    pub fn enter_from(
        &self,
        cid: &Json,
        version: &Json,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Outcome {
        let r = self.enter_inner(cid, version, from, checkpoint);
        (r, self.store.last_submitted())
    }

    fn enter_inner(
        &self,
        cid: &Json,
        version: &Json,
        from: Source<'_>,
        checkpoint: Option<&Json>,
    ) -> Result<Json, Error> {
        let Json::Int(version) = *version else {
            return bad("version must be an integer");
        };
        let Some(cid) = cid.as_str() else {
            return bad("not a member of this version's successor committee");
        };
        let registry = self.registry();
        let body = registry
            .charter(cid, version)
            .filter(|c| c.successor.as_ref().is_some_and(|k| k.is_member(&self.pk)));
        let Some(body) = body else {
            return bad("not a member of this version's successor committee");
        };
        let ck = checkpoint_for(body.body.get("checkpoint"), checkpoint)?;
        let ck_json = if ck.is_empty() {
            Json::Arr(vec![])
        } else {
            checkpoint.cloned().expect("non-empty")
        };
        let answer = obj([
            ("constellation", Json::str(cid)),
            ("version", Json::Int(version)),
        ]);
        let mut st = self.state.lock().expect("state lock");
        if let Some((c, v)) = &st.member {
            if c == cid && *v == version {
                return Ok(answer); // a retried STANDBY
            }
            if c != cid || version <= *v {
                return rejected("already standing by for another version");
            }
        }
        // Like ADOPT, the handover keeps every verifiable entry whatever its size (dropping
        // evidence could lose a sealed binding), and nothing else: junk a Byzantine predecessor
        // added would otherwise be handed on to every later committee.
        let members: HashSet<String> = registry
            .charter(cid, version)
            .map(|c| c.witnesses.iter().cloned().collect())
            .unwrap_or_default();
        let mut mirror: HashMap<String, Vec<Json>> = HashMap::new();
        // A paged hand-over comes a page at a time; every sigil is whole in one group.
        from.for_each_group(|evidence| {
            mirror.extend(evidence.into_iter().filter_map(|(s, (log, _))| {
                let ev = classify_evidence(
                    &s,
                    log,
                    cid,
                    &registry,
                    self.batch_verify,
                    None,
                    &members,
                    version,
                );
                let kept = compact_evidence(&s, ev.kept, &ev.dead, self.batch_verify);
                (!kept.is_empty()).then_some((s, kept))
            }));
        })?;
        let since = self.now();
        let mut entries: Vec<Entry> = Vec::with_capacity(mirror.len() + 2);
        // The charter chain of the version we stand by for: a restart from an older registry
        // file must still know it.
        if self.keep.contains(cid) {
            entries.push(charter_entry(&registry, cid));
        }
        entries.push((
            "standby".into(),
            String::new(),
            obj([
                ("constellation", Json::str(cid)),
                ("version", Json::Int(version)),
                ("since", Json::Int(since)),
            ]),
        ));
        if !ck.is_empty() {
            entries.push(("checkpoint".into(), version.to_string(), ck_json.clone()));
        }
        entries.extend(mirror.iter().map(|(s, log)| {
            (
                "mirror".to_string(),
                format!("{version}|{s}"),
                Json::Arr(log.clone()),
            )
        }));
        self.store.submit(entries);
        let binds = bindings(&mirror, self.batch_verify);
        st.member = Some((cid.to_string(), version));
        st.since = since;
        st.mirror = mirror;
        st.fenced_for = None;
        st.heard.clear();
        st.checkpoint = ck_json;
        st.set_mirrored(binds);
        Ok(answer)
    }

    /// `_active`: standing by, and not fenced.
    fn active(st: &State) -> Result<(String, i128), Error> {
        let Some(m) = st.member.clone() else {
            return rejected("not standing by");
        };
        if st.fenced_for.is_some() {
            return rejected("fenced: this member signed a successor of the version");
        }
        Ok(m)
    }

    /// Does `req.seal` show `(sigil, gen, tid)` sealed by a quorum of `(cid, version)`
    /// (`sigil.witness.seals_binding`)? The evidence of SPEC §5.1 step 4a: a plain valid seal (no
    /// vote is discounted), of this constellation and version, for exactly this binding.
    fn seals_binding(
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
        seal.canonical().len() <= MAX_SEAL_BYTES
            && seal.get("constellation").and_then(Json::as_str) == Some(cid)
            && seal.get("version").and_then(Json::as_int) == Some(version)
            && seal.get("sigil").and_then(Json::as_str) == Some(sigil)
            && seal.get("gen").and_then(Json::as_int) == Some(gen)
            && seal.get("tid").and_then(Json::as_str) == Some(tid)
            && verify_seal(seal, &self.registry(), &HashSet::new(), self.batch_verify)
    }

    /// MIRROR: store an owner-authorised binding and answer a signed mirror ack. `req` is a SPEND
    /// request (`sigil, header, home, lock, salt, unlock`) plus the `version` it is for, and
    /// optionally `seal`. The ack attests that the binding is in our mirror log, durably, before
    /// it leaves.
    ///
    /// A binding we do not hold yet is stored only while its authorisation is live by our clock,
    /// or on a seal of exactly this binding by the version we stand by for: otherwise anyone
    /// holding an expired authorisation nobody had seen could push it to us after its owner
    /// released the pledge (SPEC §4 rule 3), and a successor would adopt and seal it. A binding
    /// we hold is acknowledged again whatever the time.
    pub fn mirror_bind(&self, req: &Json) -> Outcome {
        let r = self.mirror_inner(req);
        (r, self.store.last_submitted())
    }

    fn mirror_inner(&self, req: &Json) -> Result<Json, Error> {
        let (cid, version) = Self::active(&self.state.lock().expect("state lock"))?;
        if req.as_obj().is_none() {
            return rejected("malformed request");
        }
        if req.get("home").and_then(Json::as_str) != Some(cid.as_str())
            || !matches!(req.get("version"), Some(Json::Int(v)) if *v == version)
        {
            return rejected("not standing by for this constellation version");
        }
        let null = Json::Null;
        let sigil_v = req.get("sigil").unwrap_or(&null);
        let auth = obj(["home", "lock", "salt", "unlock", "header"]
            .map(|k| (k, req.get(k).cloned().unwrap_or(Json::Null))));
        if auth.canonical().len() > MAX_AUTH_BYTES {
            return rejected("authorisation too large");
        }
        // Verified outside the lock (owner signatures).
        let Ok(Some((gen, tid))) = authorises(sigil_v, &auth, None, self.batch_verify) else {
            return rejected("malformed request or lock not satisfied");
        };
        let sigil = sigil_v
            .as_str()
            .expect("authorised sigil is a string")
            .to_string();
        let expires = auth
            .get("unlock")
            .and_then(|u| u.get("expires"))
            .and_then(Json::as_int)
            .expect("authorised unlock has an integer expiry");
        // The seal's signatures are checked outside the lock too, and only for an authorisation
        // that has expired or expires within this second (a later clock then refuses: retry).
        // A seal also outranks the veto of a certificate we hold (SPEC §5.8).
        let holds_cert = self
            .state
            .lock()
            .expect("state lock")
            .mirror
            .get(&sigil)
            .is_some_and(|log| certs_of(log) > 0);
        let sealed = ((self.clock)() >= expires || holds_cert)
            && self.seals_binding(req, &cid, version, &sigil, gen, &tid);
        let mut st = self.state.lock().expect("state lock");
        if Self::active(&st)? != (cid.clone(), version) {
            return rejected("not standing by for this constellation version"); // moved on since we looked
        }
        // The veto (SPEC §5.8): no ack for what a certificate in our mirror log released; a later
        // authorisation of it is stored before the ack, or a later handover could drop the binding the ack
        // lets a member vote.
        let held = st.mirrored.contains(&(sigil.clone(), gen, tid.clone()));
        let (refuse, record) = vetoed(
            &sigil,
            st.mirror.get(&sigil).map_or(&[][..], Vec::as_slice),
            gen,
            &tid,
            expires,
        );
        if !held {
            // A binding already stored is acknowledged again whatever these say: it costs nothing.
            if gen >= MAX_GEN {
                return rejected("generation limit reached for this sigil");
            }
            if st.tids.get(&(sigil.clone(), gen)).copied().unwrap_or(0) >= MAX_MIRROR_TIDS {
                return rejected("too many transitions mirrored at this generation");
            }
            // Never *newly* store one on an expired authorisation (as SPEND never newly binds),
            // unless a seal shows it is sealed already: a successor inherits what we store, so a
            // late MIRROR would otherwise revive a pledge its owner released after expiry
            // (SPEC §4 rule 3, issue #81). The clock is read under the lock that stores, so a
            // STATUS answered before never misses a binding stored after.
            if (self.clock)() > expires && !sealed {
                return rejected("authorisation expired");
            }
        }
        if refuse && !sealed {
            return rejected("released by a certificate we hold");
        }
        if !held || record {
            let mut log = st.mirror.get(&sigil).cloned().unwrap_or_default();
            log.push(obj([
                ("kind", "bind".into()),
                ("gen", Json::Int(gen)),
                ("auth", auth),
            ]));
            // Durable before the ack leaves (the caller waits).
            self.store.submit(vec![(
                "mirror".into(),
                format!("{version}|{sigil}"),
                Json::Arr(log.clone()),
            )]);
            st.mirror.insert(sigil.clone(), log);
            st.add_mirrored(sigil.clone(), gen, tid.clone());
        }
        drop(st);
        let mut a = obj([
            ("constellation", Json::str(&cid)),
            ("version", Json::Int(version)),
            ("member", Json::str(&self.pk)),
            ("sigil", Json::str(&sigil)),
            ("gen", Json::Int(gen)),
            ("tid", Json::str(&tid)),
        ]);
        let sig = self
            .kp
            .sign("mirror", &ack_payload(&a).expect("complete ack"));
        if let Json::Obj(m) = &mut a {
            m.insert("sig".into(), Json::Str(sig));
        }
        Ok(a)
    }

    /// Store a release entry whose death proof verifies, for a binding we hold. Releases need no
    /// ack (they are not needed for safety); they let a successor see that a binding died
    /// instead of finding the record contested. Answers whether the entry was new.
    /// `standby.unheld` (SPEC §5.8): our statement for a release certificate. The authorisation has
    /// expired by our clock and our mirror log holds no binding of its transition. A fenced member signs
    /// it only for a request that says `retired_ok`, and stores no certificate (`expire`).
    pub fn unheld(&self, req: &Json) -> Outcome {
        let r = self.unheld_inner(req);
        (r, self.store.last_submitted())
    }

    fn unheld_inner(&self, req: &Json) -> Result<Json, Error> {
        // A request that says `retired_ok` is answered fenced or not.
        let ok = retired_ok(req);
        let serving = |st: &State| match st.member.clone() {
            Some(m) if ok => Ok(m),
            _ => Self::active(st),
        };
        let (cid, version) = serving(&self.state.lock().expect("state lock"))?;
        let (sigil, gen, tid, expires) =
            release_request(req, &cid, version, &self.clock, self.batch_verify)?;
        let st = self.state.lock().expect("state lock");
        if serving(&st)? != (cid.clone(), version) {
            return rejected("not standing by for this constellation version");
        }
        if st.mirrored.contains(&(sigil.clone(), gen, tid.clone())) {
            return rejected("this member holds the binding");
        }
        let body = release_payload(&cid, version, &sigil, gen, &tid, expires);
        Ok(obj([
            ("witness", Json::str(&self.pk)),
            ("sig", Json::str(self.kp.sign(RELEASE_STANDBY, &body))),
        ]))
    }

    /// `standby.expire`: keep a release certificate of our version in `sigil`'s mirror log.
    pub fn expire(&self, sigil: &Json, cert: &Json) -> Outcome {
        let r = self.expire_inner(sigil, cert);
        (r, self.store.last_submitted())
    }

    fn expire_inner(&self, sigil: &Json, cert: &Json) -> Result<Json, Error> {
        let (cid, version) = Self::active(&self.state.lock().expect("state lock"))?;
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
        if Self::active(&st)? != (cid, version) {
            return rejected("not standing by for this constellation version");
        }
        let mut log = st.mirror.get(sigil).cloned().unwrap_or_default();
        if covered(
            &log,
            gen,
            &tid,
            expires,
            matches!(cert.get("stored"), Some(Json::Bool(true))),
            version,
        ) {
            return Ok(Json::Bool(true));
        }
        with_certificate(&mut log, cert, gen, &tid, expires)?;
        self.store.submit(vec![(
            "mirror".into(),
            format!("{version}|{sigil}"),
            Json::Arr(log.clone()),
        )]);
        st.mirror.insert(sigil.to_string(), log);
        Ok(Json::Bool(true))
    }

    /// `standby.receipt` (SPEC §5.8): store a bare release certificate and sign that we did.
    pub fn receipt(&self, sigil: &Json, cert: &Json) -> Outcome {
        let r = self.receipt_inner(sigil, cert);
        (r, self.store.last_submitted())
    }

    fn receipt_inner(&self, sigil: &Json, cert: &Json) -> Result<Json, Error> {
        if cert.as_obj().is_none_or(|m| m.contains_key("stored")) {
            return rejected("invalid release certificate");
        }
        self.expire_inner(sigil, cert)?;
        // As `standby.receipt`: no receipt for a binding our mirror log holds.
        let named = sigil
            .as_str()
            .zip(cert.get("gen").and_then(Json::as_int))
            .zip(cert.get("tid").and_then(Json::as_str));
        if let Some(((s, gen), tid)) = named {
            let st = self.state.lock().expect("state lock");
            if st.mirrored.contains(&(s.to_string(), gen, tid.to_string())) {
                return rejected("this member holds the binding");
            }
        }
        let (cid, _) = Self::active(&self.state.lock().expect("state lock"))?;
        let body = stored_payload(&cid, sigil, cert);
        Ok(obj([
            ("witness", Json::str(&self.pk)),
            ("sig", Json::str(self.kp.sign(STORED_STANDBY, &body))),
        ]))
    }

    pub fn note_release(&self, sigil: &Json, entry: &Json) -> Outcome {
        let r = self.release_inner(sigil, entry);
        (r, self.store.last_submitted())
    }

    fn release_inner(&self, sigil: &Json, entry: &Json) -> Result<Json, Error> {
        let (cid, version) = Self::active(&self.state.lock().expect("state lock"))?;
        let invalid = || rejected("invalid release evidence");
        let (Some(h), Some(t), Some(proof)) =
            (entry.get("header"), entry.get("tid"), entry.get("proof"))
        else {
            return invalid();
        };
        let (Some(sigil), Some(Json::Int(gen)), Some(t)) =
            (sigil.as_str(), entry.get("gen"), t.as_str())
        else {
            return invalid();
        };
        let gen = *gen;
        let listed = h
            .get("inputs")
            .and_then(Json::as_arr)
            .is_some_and(|ins| ins.contains(&Json::Arr(vec![Json::str(sigil), Json::Int(gen)])));
        let held = self.state.lock().expect("state lock").mirrored.contains(&(
            sigil.to_string(),
            gen,
            t.to_string(),
        ));
        if entry.get("kind").and_then(Json::as_str) != Some("release")
            || transition_id(h) != t
            || !listed
            || !held
        {
            return invalid();
        }
        if proof.canonical().len() > MAX_PROOF_BYTES {
            return rejected("death proof too large");
        }
        if !proves_dead(h, t, proof, &self.registry(), self.batch_verify) {
            return invalid();
        }
        let mut st = self.state.lock().expect("state lock");
        if Self::active(&st)? != (cid, version) {
            return rejected("not standing by for this constellation version");
        }
        let mut log = st.mirror.get(sigil).cloned().unwrap_or_default();
        let is_rel = |e: &Json| {
            e.get("kind").and_then(Json::as_str) == Some("release")
                && e.get("tid").and_then(Json::as_str) == Some(t)
        };
        let null = Json::Null;
        let registry = self.registry();
        if log.iter().filter(|e| is_rel(e)).any(|e| {
            proves_dead(
                e.get("header").unwrap_or(&null),
                t,
                e.get("proof").unwrap_or(&null),
                &registry,
                self.batch_verify,
            )
        }) {
            return Ok(Json::Bool(false));
        }
        // Releases kept from a handover that we could not verify give way to one that verifies.
        log.retain(|e| !is_rel(e));
        log.push(obj([
            ("kind", "release".into()),
            ("gen", Json::Int(gen)),
            ("tid", Json::str(t)),
            ("header", h.clone()),
            ("proof", proof.clone()),
        ]));
        self.store.submit(vec![(
            "mirror".into(),
            format!("{version}|{sigil}"),
            Json::Arr(log.clone()),
        )]);
        st.mirror.insert(sigil.to_string(), log);
        Ok(Json::Bool(true))
    }

    /// Record a member's answer to our `challenge`; true if it counted.
    pub fn observe(&self, heartbeat: &Json, challenge: &str) -> bool {
        let Some((cid, version)) = self.member() else {
            return false;
        };
        let registry = self.registry();
        let Some(body) = registry.charter(&cid, version) else {
            return false;
        };
        let str_is = |k: &str, want: &str| heartbeat.get(k).and_then(Json::as_str) == Some(want);
        let Some(witness) = heartbeat.get("witness").and_then(Json::as_str) else {
            return false;
        };
        let ok = str_is("constellation", &cid)
            && matches!(heartbeat.get("version"), Some(Json::Int(v)) if *v == version)
            && str_is("challenge", challenge)
            && body.is_member(witness)
            && verify_heartbeat(heartbeat);
        if ok {
            let now = self.now();
            self.state
                .lock()
                .expect("state lock")
                .heard
                .insert(witness.to_string(), now);
        }
        ok
    }

    /// The dead-man condition (SPEC §5.5): for the last `dead_man` seconds we have stood by,
    /// fewer than a quorum of the version's members have answered.
    pub fn dead(&self) -> bool {
        let st = self.state.lock().expect("state lock");
        self.dead_locked(&st)
    }

    fn dead_locked(&self, st: &State) -> bool {
        let Some((cid, version)) = &st.member else {
            return false;
        };
        let registry = self.registry();
        let Some(body) = registry.charter(cid, *version) else {
            return false;
        };
        let Some(d) = body.successor.as_ref().map(|k| k.dead_man) else {
            return false;
        };
        let now = self.now();
        let alive = st.heard.values().filter(|t| now - **t <= d).count();
        now - st.since >= d && alive < quorum(body.witnesses.len())
    }

    /// SUCCEED: sign the next charter version and fence; answers `{sig, snapshot}`. Signs only a
    /// well-formed successor of the version we stand by for, at most one, and only cooperatively
    /// (`sigs` holds a quorum of the version's members' signatures on it) or once the dead-man
    /// condition holds. Asked again for the same successor, answers the same.
    /// With a checkpoint in `next`, `checkpoint` is its set: it must keep every entry of our
    /// version's set (the extension rule, SPEC §5.7), and equal it for a dead-man takeover.
    pub fn succeed(&self, next: &Json, sigs: Option<&Json>, checkpoint: Option<&Json>) -> Outcome {
        self.succeed_paged(next, sigs, checkpoint, None)
    }

    /// SUCCEED for a caller that takes a snapshot larger than `page` bytes in pages: then the
    /// answer is `{sig, capture, pages}` and `snapshot_page` gives them.
    pub fn succeed_paged(
        &self,
        next: &Json,
        sigs: Option<&Json>,
        checkpoint: Option<&Json>,
        page: Option<usize>,
    ) -> Outcome {
        let r = self.succeed_inner(next, sigs, checkpoint, page);
        (r, self.store.last_submitted())
    }

    /// `snapshot_page` of the snapshot the last paged SUCCEED holds.
    pub fn snapshot_page(&self, body: &Json) -> Outcome {
        // Under the state lock, so that no change lands between the check and the answer.
        let _st = self.state.lock().expect("state lock");
        let mut slot = self.paged.lock().expect("paging lock");
        let r = paging::snapshot_page(&mut slot, body, self.store.rev(), Instant::now());
        (r, self.store.last_submitted())
    }

    fn succeed_inner(
        &self,
        next: &Json,
        sigs: Option<&Json>,
        checkpoint: Option<&Json>,
        page: Option<usize>,
    ) -> Result<Json, Error> {
        let mut st = self.state.lock().expect("state lock");
        let Some((cid, version)) = st.member.clone() else {
            return rejected("not standing by");
        };
        let registry = self.registry();
        let cur = registry
            .charter(&cid, version)
            .ok_or_else(|| Error::Rejected("own charter version unknown".into()))?;
        if !well_formed_body(next) {
            return bad("malformed charter body");
        }
        if obj([
            ("body", next.clone()),
            ("sigs", Json::Obj(Default::default())),
        ])
        .canonical()
        .len()
            > MAX_CHARTER_BYTES
        {
            // Never valid (SPEC §3.7): fencing for it would leave us unable to sign any successor.
            return rejected("charter too large");
        }
        if next.get("prev").and_then(Json::as_str) != Some(charter_hash(&cur.body).as_str())
            || !matches!(next.get("version"), Some(Json::Int(v)) if *v == version + 1)
        {
            return rejected("charter does not extend the version we stand by for");
        }
        let nxt = checkpoint_for(next.get("checkpoint"), checkpoint)?;
        let mine = checkpoint_for(cur.body.get("checkpoint"), Some(&st.checkpoint))?;
        if mine.iter().any(|(s, e)| nxt.get(s) != Some(e)) {
            // The extension rule (SPEC §5.7): a sigil of our checkpoint has no log here.
            return rejected("checkpoint drops a sigil of our version's checkpoint");
        }
        let h = charter_hash(next);
        match &st.fenced_for {
            Some(f) if *f != h => return rejected("already signed a different successor"),
            Some(_) => {}
            None => {
                let signers = sigs
                    .and_then(Json::as_obj)
                    .map(|m| {
                        m.iter()
                            .filter(|(pk, sig)| {
                                cur.is_member(pk)
                                    && sig.as_str().is_some_and(|s| verify(pk, "charter", next, s))
                            })
                            .count()
                    })
                    .unwrap_or(0);
                let cooperative = signers >= quorum(cur.witnesses.len());
                if !cooperative && !self.dead_locked(&st) {
                    return rejected("the version is alive: no quorum of its members asked, and the dead-man period has not passed");
                }
                if !cooperative && nxt.len() != mine.len() {
                    // Alone, the committee cannot check settlements: only the version's checkpoint.
                    return rejected(
                        "a dead-man successor carries exactly the version's checkpoint",
                    );
                }
                self.store.submit(vec![(
                    "fenced".into(),
                    String::new(),
                    obj([
                        ("constellation", Json::str(&cid)),
                        ("version", Json::Int(version)),
                        ("charter", Json::str(&h)),
                    ]),
                )]);
                st.fenced_for = Some(h.clone());
            }
        }
        let sig = self.kp.sign("charter", next);
        let handed = || st.mirror.iter().filter(|(s, _)| !nxt.contains_key(*s));
        if let Some(target) = page {
            // Canonical bytes straight away: no second copy of the mirror log.
            let mut logs: Vec<(String, Vec<Vec<u8>>)> = handed()
                .map(|(s, log)| (s.clone(), log.iter().map(Json::canonical).collect()))
                .collect();
            logs.sort_by(|a, b| a.0.cmp(&b.0));
            let mut slot = self.paged.lock().expect("paging lock");
            if let Some((name, pages)) = paging::hold(
                &mut slot,
                &h,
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
            handed()
                .map(|(s, log)| (s.clone(), Json::Arr(log.clone())))
                .collect(),
        );
        drop(st);
        Ok(obj([("sig", Json::str(sig)), ("snapshot", snapshot)]))
    }

    fn snapshot_locked(st: &State) -> Json {
        Json::Obj(
            st.mirror
                .iter()
                .map(|(s, log)| (s.clone(), Json::Arr(log.clone())))
                .collect(),
        )
    }

    /// Our mirror log, in FREEZE snapshot format (SPEC §5.4).
    pub fn snapshot(&self) -> Json {
        Self::snapshot_locked(&self.state.lock().expect("state lock"))
    }

    /// Trust only the CA bundle in `path` (PEM) when probing `https://` members, in place of the
    /// system roots (`--ca-file`). The chain and host name are verified either way.
    pub fn set_probe_ca_file(&self, path: &str) -> Result<(), String> {
        let config = crate::client::tls_config(Some(path))?;
        *self.probe_tls.write().expect("probe tls lock") = Some(config);
        Ok(())
    }

    /// Challenge each member at `urls` for a heartbeat (outside any lock); count valid answers.
    /// Members are asked at once and each answer is recorded as it arrives, so a member that
    /// stalls its reply (up to the client deadline) never delays hearing the others.
    pub fn probe(&self, urls: &[String]) -> usize {
        let tls = self.probe_tls.read().expect("probe tls lock").clone();
        let tls = tls.as_ref();
        let mut seen = std::collections::BTreeSet::new();
        let urls: Vec<&String> = urls.iter().filter(|u| seen.insert(u.as_str())).collect();
        std::thread::scope(|scope| {
            let asks: Vec<_> = urls
                .into_iter()
                .map(|url| {
                    scope.spawn(move || {
                        let challenge = hex::encode(rand::random::<[u8; 16]>());
                        let body = obj([("challenge", Json::str(&challenge))]);
                        match crate::client::post_with(
                            url,
                            "heartbeat",
                            &body,
                            std::time::Duration::from_secs(5),
                            tls,
                        ) {
                            Ok(hb) => self.observe(&hb, &challenge) as usize,
                            Err(_) => 0,
                        }
                    })
                })
                .collect();
            asks.into_iter().map(|a| a.join().unwrap_or(0)).sum()
        })
    }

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

    /// STATUS: the `[gen, tid]` of every binding of `sigil` in our mirror log, so a holder can
    /// see a binding a successor would inherit before it concludes an expired pledge bound
    /// nothing (SPEC §4 rule 3).
    pub fn status(&self, sigil: &Json) -> Outcome {
        self.status_at(sigil, None)
    }

    /// STATUS with an optional `gen` (SPEC §5.3): the reply also carries `auths`, the owner
    /// authorisation behind each mirrored binding at `gen` (`{gen, tid, auth}`, at most
    /// [`MAX_STATUS_AUTHS`], among the first [`MAX_STATUS_SCAN`] `bind` entries of the sigil's
    /// mirror log). `Standby.status`.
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
        // Before STANDBY we know nothing yet: "no binding" would read as an answer about the version
        // (SPEC §4 rule 3), and the handover may still bring one.
        if st.member.is_none() {
            return (
                Err(Error::Rejected("not standing by".into())),
                self.store.last_submitted(),
            );
        }
        let mut binds: Vec<(i128, String)> = sigil
            .as_str()
            .and_then(|s| st.by_sigil.get(s))
            .map(|b| b.iter().cloned().collect())
            .unwrap_or_default();
        binds.sort();
        // With the version we stand by for and whether we fenced for its successor: after a
        // takeover our mirror log no longer covers what the successor binds (issue #81).
        let version = st
            .member
            .as_ref()
            .map(|m| Json::Int(m.1))
            .unwrap_or(Json::Null);
        let mut out = obj([
            (
                "bindings",
                Json::Arr(
                    binds
                        .iter()
                        .map(|(g, t)| Json::Arr(vec![Json::Int(*g), Json::str(t)]))
                        .collect(),
                ),
            ),
            ("version", version),
            ("fenced", Json::Bool(st.fenced_for.is_some())),
        ]);
        if let (Some(g), Some(s)) = (gen, sigil.as_str()) {
            let wanted: Vec<&(i128, String)> = binds.iter().filter(|(bg, _)| *bg == g).collect();
            let mut found: Vec<Option<&Json>> = vec![None; wanted.len()];
            let mut scanned = 0;
            for e in st.mirror.get(s).map(Vec::as_slice).unwrap_or(&[]) {
                if scanned >= MAX_STATUS_SCAN || found.iter().all(Option::is_some) {
                    break;
                }
                if e.get("kind").and_then(Json::as_str) != Some("bind") {
                    continue;
                }
                scanned += 1;
                if let Some((bg, bt)) = bind_key(s, e) {
                    if let Some(i) = wanted.iter().position(|(wg, wt)| *wg == bg && *wt == bt) {
                        if found[i].is_none() {
                            found[i] = e.get("auth");
                        }
                    }
                }
            }
            let auths: Vec<Json> = wanted
                .iter()
                .zip(found)
                .filter_map(|((wg, wt), a)| {
                    a.and_then(|a| {
                        Some(obj([
                            ("gen", Json::Int(*wg)),
                            ("tid", Json::str(wt)),
                            ("auth", reply_auth(s, a)?),
                        ]))
                    })
                })
                .take(MAX_STATUS_AUTHS)
                .collect();
            if let Json::Obj(m) = &mut out {
                m.insert("auths".to_string(), Json::Arr(auths));
            }
        } else if gen.is_some() {
            if let Json::Obj(m) = &mut out {
                m.insert("auths".to_string(), Json::Arr(vec![]));
            }
        }
        let seq = self.store.last_submitted();
        (Ok(out), seq)
    }

    /// HANDOVER_SIZE: what SUCCEED would hand over (`succession.handover_size`).
    pub fn handover_size(&self, checkpoint: Option<&Json>) -> Outcome {
        let st = self.state.lock().expect("state lock");
        let Some((own, _)) = st.member.as_ref() else {
            return (rejected("not standing by"), 0);
        };
        let mut size = match HandoverSize::new(checkpoint) {
            Ok(s) => s,
            Err(e) => return (Err(e), 0),
        };
        for (sigil, log) in st.mirror.iter() {
            size.add(sigil, log.iter());
        }
        (
            Ok(size.reply(st.fenced_for.is_some(), own)),
            self.store.last_submitted(),
        )
    }

    /// SETTLED (SPEC §5.7): a standby member only knows its version's checkpoint.
    pub fn settled_records(&self) -> Json {
        let st = self.state.lock().expect("state lock");
        obj([
            ("settled", Json::Arr(vec![])),
            ("checkpointed", st.checkpoint.clone()),
        ])
    }

    /// `/v0/info`, as the reference's `StandbyServer.info`.
    pub fn info(&self) -> Json {
        let st = self.state.lock().expect("state lock");
        let (cid, version) = match &st.member {
            Some((c, v)) => (Json::str(c), Json::Int(*v)),
            None => (Json::Null, Json::Null),
        };
        obj([
            ("pk", Json::str(&self.pk)),
            ("role", Json::str("standby")),
            ("constellation", cid),
            ("version", version),
            ("fenced", Json::Bool(st.fenced_for.is_some())),
            ("dead", Json::Bool(self.dead_locked(&st))),
            ("frozen", Json::Bool(false)),
            ("stamps", Json::Null),
            ("features", features()),
        ])
    }
}
