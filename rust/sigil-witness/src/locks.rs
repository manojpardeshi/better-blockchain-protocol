//! The lock language (SPEC §3.5): total predicates deciding who may consume a sigil.
//!
//! Mirrors `sigil/locks.py` exactly, including the node budget and the order in which
//! `all`/`any` short-circuit. Values must be well typed (strings are strings, integers are
//! integers and not booleans); where the reference would duck-type an odd value this
//! implementation answers `false`, which can only make a witness abstain.

use std::cell::RefCell;
use std::collections::HashMap;

use crate::crypto::{decode_pk, decode_sig, hash_preimage, signing_message, verify_message};
use crate::json::{Json, Map};
use crate::model::unlock_message;
use crate::proofs::verify_equivocation;

pub const MAX_DEPTH: usize = 8;
pub const MAX_NODES: i64 = 64;
/// Keys a lock may name in all (`sig` and `multi`): bounds signature checks per spend.
pub const MAX_KEYS: i64 = 64;
/// Equivocation proofs one unlock may carry (`locks.MAX_EQUIVOCATIONS`). A well-formed lock has
/// at most 64 nodes, so it never needs more; an unlock with more satisfies no lock. This bounds
/// one evaluation to 3 signature checks per proof, at most 192, where a 1 MiB body could
/// otherwise carry about 1,400 proofs.
pub const MAX_EQUIVOCATIONS: usize = 64;

fn is_int(v: Option<&Json>) -> bool {
    matches!(v, Some(Json::Int(_)))
}

fn is_str(v: Option<&Json>) -> bool {
    matches!(v, Some(Json::Str(_)))
}

pub fn well_formed(lock: &Json) -> bool {
    let mut budget = MAX_NODES;
    let mut keys = MAX_KEYS;
    wf(lock, 0, &mut budget, &mut keys)
}

fn wf(lock: &Json, depth: usize, budget: &mut i64, keys: &mut i64) -> bool {
    *budget -= 1;
    let m = match lock {
        Json::Obj(m) if *budget >= 0 && depth <= MAX_DEPTH => m,
        _ => return false,
    };
    match m.get("op").and_then(Json::as_str) {
        Some("sig") => {
            *keys -= 1;
            is_str(m.get("pk")) && m.len() == 2 && *keys >= 0
        }
        Some("multi") => {
            let (Some(Json::Int(k)), Some(Json::Arr(pks))) = (m.get("k"), m.get("pks")) else {
                return false;
            };
            *keys -= pks.len() as i64;
            if *keys < 0 {
                return false;
            }
            let mut seen: Vec<&str> = Vec::with_capacity(pks.len());
            for p in pks {
                match p {
                    Json::Str(s) => seen.push(s),
                    _ => return false,
                }
            }
            seen.sort_unstable();
            seen.dedup();
            *k >= 1 && *k <= pks.len() as i128 && seen.len() == pks.len() && m.len() == 3
        }
        Some("after" | "before") => is_int(m.get("t")) && m.len() == 2,
        Some("hash") => is_str(m.get("h")) && m.len() == 2,
        Some("equivocation") => is_str(m.get("witness")) && m.len() == 2,
        Some("all" | "any") => match m.get("of") {
            Some(Json::Arr(of)) if !of.is_empty() && m.len() == 2 => {
                of.iter().all(|x| wf(x, depth + 1, budget, keys))
            }
            _ => false,
        },
        Some("never") => m.len() == 1,
        _ => false,
    }
}

/// Every public key a lock could ask a signature from.
pub fn keys_in(lock: &Json) -> Vec<String> {
    let mut out = Vec::new();
    fn walk(l: &Json, out: &mut Vec<String>) {
        match l.get("op").and_then(Json::as_str) {
            Some("sig") => out.extend(l.get("pk").and_then(Json::as_str).map(str::to_string)),
            Some("multi") => {
                for p in l.get("pks").and_then(Json::as_arr).into_iter().flatten() {
                    out.extend(p.as_str().map(str::to_string));
                }
            }
            Some("all" | "any") => {
                for x in l.get("of").and_then(Json::as_arr).into_iter().flatten() {
                    walk(x, out);
                }
            }
            _ => {}
        }
    }
    walk(lock, &mut out);
    out.sort();
    out.dedup();
    out
}

static EMPTY_MAP: std::sync::OnceLock<Map> = std::sync::OnceLock::new();

/// The `after` leaf: holds from `t` on, and always when time is ignored (`now = None`). The only
/// place the clock enters the evaluator besides `before`, so the monotonicity of the lock
/// language rests on these two (Kani: `time_leaves_are_monotone`).
pub fn time_after(now: Option<i128>, t: i128) -> bool {
    now.is_none_or(|now| now >= t)
}

/// The `before` leaf: holds until `t`, and always when time is ignored.
pub fn time_before(now: Option<i128>, t: i128) -> bool {
    now.is_none_or(|now| now < t)
}

/// One node of a lock as [`eval_tree`] sees it. Only `after`, `before`, `all` and `any` are
/// left to it; every other leaf (`sig`, `multi`, `hash`, `equivocation`, `never`) is a `Fact`,
/// decided by the reader, which is never given the clock.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Node<C> {
    Fact(bool),
    After(i128),
    Before(i128),
    All(C),
    Any(C),
}

/// The combinators and time leaves of the lock language: the only code through which the clock
/// reaches a verdict (Kani: `lock_eval_monotone_induction_step`). `read` is called on a node only when
/// it is visited; `all` and `any` stop at the first child that decides.
pub fn eval_tree<N: Copy, C: IntoIterator<Item = N>>(
    node: N,
    now: Option<i128>,
    read: &impl Fn(N) -> Node<C>,
) -> bool {
    eval_node(read(node), now, |x| eval_tree(x, now, read))
}

/// One step of [`eval_tree`]: a node's verdict from its children's, which `child` gives
/// (Kani: `lock_eval_monotone_induction_step`).
pub fn eval_node<N, C: IntoIterator<Item = N>>(
    node: Node<C>,
    now: Option<i128>,
    child: impl FnMut(N) -> bool,
) -> bool {
    match node {
        Node::Fact(b) => b,
        Node::After(t) => time_after(now, t),
        Node::Before(t) => time_before(now, t),
        Node::All(of) => of.into_iter().all(child),
        Node::Any(of) => of.into_iter().any(child),
    }
}

/// Is `lock` satisfied for consuming `sigil` in `tid`? `now = None` treats time conditions as
/// satisfied (holder re-check). `batch` lets equivocation proofs use batch verification.
pub fn evaluate(
    lock: &Json,
    unlock: &Json,
    sigil: &str,
    tid: &str,
    now: Option<i128>,
    batch: bool,
) -> bool {
    if !well_formed(lock) {
        return false;
    }
    let Json::Obj(u) = unlock else { return false };
    let empty = EMPTY_MAP.get_or_init(Map::new);
    let msg = signing_message(
        "unlock",
        &unlock_message(sigil, tid, u.get("expires").cloned().unwrap_or(Json::Null)),
    );
    let sigs = u.get("sigs").and_then(Json::as_obj).unwrap_or(empty);
    let preimages = u.get("preimages").and_then(Json::as_obj).unwrap_or(empty);
    let equivocations: &[Json] = u
        .get("equivocations")
        .and_then(Json::as_arr)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    if equivocations.len() > MAX_EQUIVOCATIONS {
        return false;
    }
    let ctx = Ctx {
        msg,
        sigs,
        preimages,
        equivocations,
        batch,
        cache: RefCell::new(HashMap::new()),
        equiv: RefCell::new(HashMap::new()),
    };
    eval_tree(lock, now, &|node| ctx.read(node))
}

struct Ctx<'a> {
    msg: Vec<u8>,
    sigs: &'a Map,
    preimages: &'a Map,
    equivocations: &'a [Json],
    batch: bool,
    cache: RefCell<HashMap<&'a str, bool>>,
    // Per witness key: does some proof convict it? Without this every `equivocation` node
    // re-verifies every proof, (nodes x proofs) signature checks per request.
    equiv: RefCell<HashMap<String, bool>>,
}

impl<'a> Ctx<'a> {
    fn has_sig(&self, pk: &'a str) -> bool {
        if let Some(r) = self.cache.borrow().get(pk) {
            return *r;
        }
        let ok = match self.sigs.get(pk) {
            Some(Json::Str(s)) => match (decode_pk(pk), decode_sig(s)) {
                (Some(k), Some(sig)) => verify_message(&k, &self.msg, &sig),
                _ => false,
            },
            _ => false,
        };
        self.cache.borrow_mut().insert(pk, ok);
        ok
    }

    fn read(&self, node: &'a Json) -> Node<&'a [Json]> {
        let get = |k: &str| node.get(k);
        match get("op").and_then(Json::as_str).unwrap_or("never") {
            "sig" => Node::Fact(self.has_sig(get("pk").and_then(Json::as_str).unwrap_or(""))),
            "multi" => {
                let k = get("k").and_then(Json::as_int).unwrap_or(i128::MAX);
                let mut n = 0i128;
                for pk in get("pks").and_then(Json::as_arr).into_iter().flatten() {
                    if self.has_sig(pk.as_str().unwrap_or("")) {
                        n += 1;
                        if n >= k {
                            return Node::Fact(true);
                        }
                    }
                }
                Node::Fact(n >= k)
            }
            "after" => Node::After(get("t").and_then(Json::as_int).unwrap_or(i128::MAX)),
            "before" => Node::Before(get("t").and_then(Json::as_int).unwrap_or(i128::MIN)),
            "hash" => {
                let h = get("h").and_then(Json::as_str).unwrap_or("");
                Node::Fact(match self.preimages.get(h) {
                    Some(Json::Str(pre)) => hash_preimage(pre).is_some_and(|x| x == h),
                    _ => false,
                })
            }
            "equivocation" => {
                let w = get("witness");
                let key = w.and_then(Json::as_str); // well_formed: always a string
                if let Some(r) = key.and_then(|k| self.equiv.borrow().get(k).copied()) {
                    return Node::Fact(r);
                }
                let r = self.equivocations.iter().any(|p| {
                    matches!(p.get("a"), Some(Json::Obj(_)))
                        && p.get("a")
                            .and_then(|a| a.get("witness"))
                            .is_some_and(|x| Some(x) == w)
                        && verify_equivocation(p, self.batch)
                });
                if let Some(k) = key {
                    self.equiv.borrow_mut().insert(k.to_string(), r);
                }
                Node::Fact(r)
            }
            // Without an array of children, `all` and `any` are both false.
            "all" => get("of")
                .and_then(Json::as_arr)
                .map_or(Node::Fact(false), |of| Node::All(of.as_slice())),
            "any" => get("of")
                .and_then(Json::as_arr)
                .map_or(Node::Fact(false), |of| Node::Any(of.as_slice())),
            _ => Node::Fact(false), // "never"
        }
    }
}
