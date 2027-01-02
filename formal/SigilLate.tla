------------------------------ MODULE SigilLate ------------------------------
(***************************************************************************)
(* Late bind on the evidence of a seal (docs/SPEC.md §5.1 step 4a).         *)
(*                                                                         *)
(* Sigil.tla lets an honest witness receive a spend request for any (sigil, *)
(* transition) at ANY time: the owner is adversarial and no authorisation   *)
(* ever expires.  The witness protocol is more restrictive: it never NEWLY  *)
(* binds on an expired authorisation (§5.1 step 4), which is what lets an   *)
(* honest owner release a failed pledge after the expiry (§4 rule 3).       *)
(* That restriction left a seal short by a convicted member's vote, with    *)
(* members that never bound the transition, unrepairable for good.  Step   *)
(* 4a lets an unbound member bind an EXPIRED authorisation when the request *)
(* carries a valid seal of exactly that (sigil, gen, tid).                 *)
(*                                                                         *)
(* This module is Sigil.tla with the authorisation's life made explicit:   *)
(*   live        the transitions whose authorisation has not expired;      *)
(*   Spend       binds a NEW binding only while the transition is live     *)
(*               (re-voting an existing binding is always allowed);        *)
(*   LateSpend   binds a new binding of an expired one when at least       *)
(*               LateMin distinct members of the home voted for exactly    *)
(*               that (sigil, gen, tid) -- LateMin = q is the rule;        *)
(*   Unpledge    the wallet's release by expiry (SPEC §4 rule 3): the       *)
(*               authorisation expired and no honest member holds the      *)
(*               transition (bound to it or voted for it) at that input.   *)
(*                                                                         *)
(* Every Sigil.tla invariant is kept (late binds are Spend steps with an    *)
(* extra guard, so none can fail; they are checked all the same), and two   *)
(* are added, which are what the guard is FOR:                              *)
(*   ReleasedFree     a transition released by expiry has no honest holder, *)
(*                    ever after (so rule 3a's count of holders is sound);  *)
(*   ReleasedNotSealed  and it is never sealed.                             *)
(* Mutations (each must be refuted): LateMin <= |Byz| (a Byzantine vote is  *)
(* evidence), LateMin = 0 (no evidence), LateAnyTid (a seal of ANOTHER      *)
(* transition is evidence).  LateMin = |Byz| + 1 (f + 1 votes: some honest  *)
(* member voted) is sound as well and checked, but q is the rule: the      *)
(* transition is then complete at this input.                               *)
(*                                                                         *)
(* Probes: the stuck state (a seal that a holder convicting X discounts     *)
(* below its quorum, authorisation expired) is reachable, is repaired only  *)
(* with LateOn, and stays stuck without it.                                 *)
(***************************************************************************)
EXTENDS Sigil

CONSTANTS
    LateOn,         \* FALSE: no late bind at all (the protocol before step 4a)
    LateMin,        \* votes of the home needed as evidence (the rule: q)
    LateAnyTid,     \* MUTATION: a seal of ANY transition at (s, g) is evidence
    Convicted       \* members the holder discounts (subset of Byz)

ASSUME Convicted \subseteq Byz

VARIABLES
    live,           \* transitions whose authorisation has not expired
    released,       \* <<t, s>> pairs released by expiry (SPEC §4 rule 3)
    shortSeen       \* <<s, g, t>> seen sealed but short for the holder, expired

lvars == <<live, released>>
allvars == <<header, gen, bound, votes, live, released, shortSeen>>

Holds(w, s, g, t) ==
    \/ gen[w][s] = g /\ bound[w][s] = t
    \/ <<ConsOf(w), w, s, g, t>> \in votes

\* The votes a holder that discounts Convicted counts.
CountedSealed(s, g, t) ==
    Cardinality(VotersFor(Home[s], s, g, t) \ Convicted) >= Quorum[Home[s]]

LateEvidence(s, g, t) ==
    IF LateAnyTid
        THEN \E u \in Tids : Cardinality(VotersFor(Home[s], s, g, u)) >= LateMin
        ELSE Cardinality(VotersFor(Home[s], s, g, t)) >= LateMin

-----------------------------------------------------------------------------
TypeOKL ==
    /\ TypeOK
    /\ live \subseteq Tids
    /\ released \subseteq Tids \X Sigils
    /\ shortSeen \subseteq Sigils \X Gens \X Tids

InitL ==
    /\ Init
    /\ live = Tids
    /\ released = {}
    /\ shortSeen = {}

\* A new binding needs a live authorisation; a re-vote of the existing binding does not (§5.1 step 4).
SpendL(w, s, t) ==
    /\ \/ bound[w][s] = t
       \/ t \in live
    /\ Spend(w, s, t)
    /\ UNCHANGED lvars

\* §5.1 step 4a: an expired authorisation binds a member that holds nothing at this generation, on a seal.
LateSpend(w, s, t) ==
    /\ LateOn
    /\ s \in SigilsOf(t)
    /\ t \notin live
    /\ bound[w][s] = NoTid
    /\ LateEvidence(s, GenOf(t, s), t)
    /\ Spend(w, s, t)
    /\ UNCHANGED lvars

Expire(t) ==
    /\ t \in live
    /\ live' = live \ {t}
    /\ UNCHANGED <<header, gen, bound, votes, released>>

\* Wallet.unpledge_if_unbound: expired, and every honest member answers that it holds nothing for t at s.
Unpledge(t, s) ==
    /\ s \in SigilsOf(t)
    /\ t \notin live
    /\ \A w \in Honest : ~Holds(w, s, GenOf(t, s), t)
    /\ released' = released \cup {<<t, s>>}
    /\ UNCHANGED <<header, gen, bound, votes, live>>

ReleaseL(w, s) == Release(w, s) /\ UNCHANGED lvars
ByzVoteL(b, s, g, t) == ByzVote(b, s, g, t) /\ UNCHANGED lvars

Core ==
    \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
    \/ \E w \in Honest, s \in Sigils : ReleaseL(w, s)
    \/ \E b \in Byz, s \in Sigils, g \in Gens, t \in Tids : ByzVoteL(b, s, g, t)
    \/ \E t \in Tids : Expire(t)
    \/ \E t \in Tids, s \in Sigils : Unpledge(t, s)

\* Probe bookkeeping: a seal that is sealed with every vote but short for the holder, once expired, is remembered.
StuckAfter ==
    { x \in Sigils \X Gens \X Tids :
        LET s == x[1] g == x[2] t == x[3] c == Home[s] IN
        /\ Cardinality({ w \in Members[c] : <<c, w, s, g, t>> \in votes' }) >= Quorum[c]
        /\ Cardinality({ w \in Members[c] \ Convicted : <<c, w, s, g, t>> \in votes' }) < Quorum[c]
        /\ t \notin live' }

NextL == Core /\ shortSeen' = shortSeen \cup StuckAfter

SpecL == InitL /\ [][NextL]_allvars

-----------------------------------------------------------------------------
\* What the guard is for.
ReleasedFree ==
    \A p \in released :
        \A w \in Honest : ~Holds(w, p[2], GenOf(p[1], p[2]), p[1])

ReleasedNotSealed ==
    \A p \in released : ~Sealed(p[2], GenOf(p[1], p[2]), p[1])

\* Probes.  Repaired: a seal once seen stuck now has a quorum of votes the holder counts.
Repaired == \E x \in shortSeen : CountedSealed(x[1], x[2], x[3])
NotRepaired == ~Repaired
NotStuck == shortSeen = {}
=============================================================================
