---------------------------- MODULE SigilLateRot -----------------------------
(***************************************************************************)
(* The late bind on the evidence of a seal (SPEC 5.1 step 4a) TOGETHER     *)
(* with charter rotation and constellation succession (SPEC 5.4, 5.5).     *)
(*                                                                         *)
(* The base is the succession spec the TLAPS proof is about                *)
(* (SigilSuccProofs.tla, through the computable instance MC_succ.tla); a   *)
(* version without a committee gives plain rotation.  Added, as in         *)
(* SigilLate.tla:                                                          *)
(*   live       transitions whose authorisation has not expired;           *)
(*   SpendL     a NEW binding only while live (a re-vote of a binding      *)
(*              held is always allowed);                                   *)
(*   LateSpend  a new binding of an expired one, on a seal of the member's *)
(*              own version for exactly (sigil, gen, tid);                 *)
(*   MirrorL    MIRROR (SPEC 5.5): a standby member stores a binding it   *)
(*              does not hold only while it is live, or on a seal of its  *)
(*              own version for exactly (sigil, gen, tid);                *)
(*   Unpledge   the wallet's release by expiry (SPEC 4 rule 3) in the      *)
(*              CURRENT version v: every honest member of v runs v,        *)
(*              unfrozen, and holds nothing for t; no standby member of    *)
(*              v's committee has fenced or mirrors the binding.           *)
(* ADOPT inherits whatever its evidence shows.  So a released transition   *)
(* CAN come back in a LATER version when that evidence holds its binding   *)
(* (REVIVED): a faulty signer can put it there (Forge); SPEC 4 rule 3a     *)
(* counts those holders.  With MIRROR taking an expired authorisation      *)
(* (MirrorNeed = "none", the rule before) no faulty member was needed: see *)
(* MC_lrot_mirror_mutant.  What must hold:                                 *)
(*   ReleasedFreeThere      no honest member still in version v ever holds *)
(*                          a transition released in v;                    *)
(*   ReleasedNotSealedUpTo  and it is never sealed by v or an earlier one; *)
(*   ReleasedVoteRevived    an honest vote for it from v on exists only in *)
(*                          a later version whose ADOPT revived it: the    *)
(*                          late bind alone never brings it back;          *)
(*   SealInherited          a member of a version later than a seal's is   *)
(*                          never free to bind that (sigil, gen): it holds *)
(*                          it by ADOPT (so a late bind on an OLDER        *)
(*                          version's seal has nothing left to do).        *)
(*   ReleasedNotMirrored    no honest standby member of v's committee ever *)
(*                          stores a binding released in v;                *)
(*   ReleasedNeverSealed    without forged evidence it is never sealed, by *)
(*                          any version.                                   *)
(* together with Inv and the theorems of the proved spec.                  *)
(***************************************************************************)
EXTENDS MC_succ

CONSTANTS
    LateOn,      \* FALSE: no late bind
    LateNeed,    \* evidence needed: "q" (the rule), "byz" (f votes), "none"
    LateAnyTid,  \* MUTATION: a seal of another transition at (s, g) is evidence
    LateVer,     \* versions whose seal is evidence: "own" (the rule), "older" (own or
                 \* earlier), "newer" (own or later: MUTATION)
    LateStale,   \* MUTATION: the late bind ignores that the record moved past g (a release)
    Forge,       \* TRUE: a Byzantine signer may add a bind entry to the ADOPT evidence
    MirrorNeed,  \* evidence a standby member needs for a NEW binding of an expired
                 \* authorisation: "q" (the rule), "byz" (f votes: MUTATION), "none"
                 \* (no expiry check, the rule before: MUTATION)
    Probe        \* TRUE: record the ghost ev (probe configs only)

VARIABLES live, released, ev
lvars == <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, mir, fz, sa,
           live, released, ev>>

ForgeT == { [s \in Sigils |-> {}] }
          \cup (IF Forge THEN { [s \in Sigils |-> {<<0, t>>}] : t \in Tids } ELSE {})

Need(v) == CASE LateNeed = "q"    -> Quorum[v]
             [] LateNeed = "byz"  -> Faults(Cardinality(Members[v]))
             [] LateNeed = "none" -> 0

EvidenceVers(w) ==
    CASE LateVer = "own"   -> {kv[w]}
      [] LateVer = "older" -> { v \in Vers : v <= kv[w] }
      [] LateVer = "newer" -> { v \in Vers : v >= kv[w] }

MirrorEvidence(v, s, g, t) ==
    Cardinality(Voters(v, s, g, t)) >=
        CASE MirrorNeed = "q"    -> Quorum[v]
          [] MirrorNeed = "byz"  -> Faults(Cardinality(Members[v]))
          [] MirrorNeed = "none" -> 0

LateEvidence(w, s, g, t) ==
    \E v \in EvidenceVers(w) :
        \E u \in (IF LateAnyTid THEN Tids ELSE {t}) : Cardinality(Voters(v, s, g, u)) >= Need(v)

-----------------------------------------------------------------------------
\* w holds <<g, t>> for s: bound to it, a contested candidate, or voted (STATUS shows all votes).
Holds(w, s, g, t) ==
    \/ bnd[w][s] = t /\ gen[w][s] = g
    \/ bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s]
    \/ \E v \in Vers : HV(v, w, s, g, t)

\* ADOPT of a version after v1 and up to v2 was handed the binding (a ghost: hev).
Revived(t, s, v1, v2) ==
    \E v \in Vers : /\ v1 < v /\ v <= v2
                    /\ \E w \in Honest : <<MCGenOf(t, s), t>> \in hev[v][w][s]

Note(x) == ev' = IF Probe THEN ev \cup x ELSE ev

\* ---- steps of the authorisation's life ----
SpendL(w, s, t) ==
    /\ bnd[w][s] = t \/ t \in live
    /\ Spend(w, s, t)
    /\ UNCHANGED <<live, released>>
    \* a binding held, voted for the first time under a successor after it expired
    /\ Note(IF t \notin live /\ kv[w] > 0 /\ fr[0] = {} /\ ~HV(kv[w], w, s, MCGenOf(t, s), t)
            THEN {"expired_successor_vote"} ELSE {})

LateSpend(w, s, t) ==
    /\ LateOn
    /\ s \in SigilsOf(t)
    /\ t \notin live
    /\ bnd[w][s] = NoTid
    /\ LateEvidence(w, s, MCGenOf(t, s), t)
    /\ Spend(w, s, t)
    /\ UNCHANGED <<live, released>>
    /\ Note({"late"}
            \cup (IF kv[w] > 0 /\ fr[0] # {} THEN {"late_rot"} ELSE {})
            \* a committee member of version 0 that became a member of the successor
            \cup (IF kv[w] > 0 /\ fr[0] = {} /\ w \in Committee[0] THEN {"late_standby"} ELSE {})
            \cup (IF \E r \in released : r[1] = t /\ r[2] = s /\ r[3] < kv[w] THEN {"late_revived"} ELSE {}))

\* MIRROR (SPEC 5.5): a binding held is acknowledged again (a stutter); a new one only
\* while live, or on a seal of the standby member's version.
MirrorL(m, v, s, b) ==
    /\ b \in mir[v][m][s] \/ b[2] \in live \/ MirrorEvidence(v, s, b[1], b[2])
    /\ MirrorAck(m, v, s, b)
    /\ UNCHANGED <<live, released>>
    /\ Note(IF b[2] \notin live /\ b \notin mir[v][m][s] THEN {"late_mirror"} ELSE {})

\* MUTATION: the record was released past g and the member binds g again on the seal.
StaleSpend(w, s, t) ==
    /\ LateStale
    /\ act[w] /\ ~frz[w]
    /\ s \in SigilsOf(t) /\ t \notin live
    /\ LET g == MCGenOf(t, s) IN
        /\ bnd[w][s] = NoTid /\ g < gen[w][s]
        /\ LateEvidence(w, s, g, t)
        /\ HasSucc(kv[w]) => MirQ(kv[w], s, g, t)
        /\ gen'   = [gen EXCEPT ![w][s] = g]
        /\ bnd'   = [bnd EXCEPT ![w][s] = t]
        /\ lg'    = [lg  EXCEPT ![w][s] = @ \cup {<<g, t>>}]
        /\ votes' = votes \cup {Vote(kv[w], w, s, g, t)}
    /\ UNCHANGED <<act, kv, adv, frz, cand, abst, ld, fr, sb, sd, hev, mir, fz, sa, live, released, ev>>

Expire(t) ==
    /\ t \in live
    /\ live' = live \ {t}
    /\ UNCHANGED <<vars, released, ev>>

Unpledge(t, s, v) ==
    /\ t \notin live /\ s \in SigilsOf(t)
    /\ \A r \in released : r[1] # t \/ r[2] # s
    /\ \A w \in Members[v] \cap Honest :
          act[w] /\ kv[w] = v /\ ~frz[w] /\ ~Holds(w, s, MCGenOf(t, s), t)
    /\ fz[v] = {}
    /\ \A m \in Committee[v] \cap Honest : <<MCGenOf(t, s), t>> \notin mir[v][m][s]
    /\ released' = released \cup {<<t, s, v>>}
    /\ UNCHANGED <<vars, live, ev>>

\* Every other step of the proved spec, unchanged: SigilSuccProofs HonestNext without Spend and
\* MirrorAck. Only the
\* bounds of its choices are narrowed, to what can satisfy the actions anyway: a freezing quorum F
\* and a signing quorum T are subsets of the version they belong to, v ranges over the versions.
Forged == \E w \in Honest : \E v \in Vers \ {0} :
    \/ \E F \in SUBSET Members[v - 1], XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals,
          g \in 0..(MaxGen + 1) : Adopt(w, v, F, XB, XD, XS, [s \in Sigils |-> g])
    \/ \E T \in SUBSET Committee[v - 1], XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals,
          g \in 0..(MaxGen + 1) : AdoptS(w, v, T, XB, XD, XS, [s \in Sigils |-> g])

Other ==
    /\ \/ \E w \in Honest, s \in Sigils : Release(w, s)
       \/ \E w \in Honest, s \in Sigils, c \in (0..MaxGen) \X Tids, ng \in 0..(MaxGen + 1) :
             ReleaseCand(w, s, c, ng)
       \/ \E w \in Honest, s \in Sigils, b \in (0..MaxGen) \X Tids : ResolveContested(w, s, b)
       \/ \E w \in Honest, s \in Sigils, b \in (0..MaxGen) \X Tids : LoneSurvivor(w, s, b)
       \/ \E w \in Honest : Freeze(w)
       \/ Forged
       \/ \E m \in Honest, v \in Vers : Fence(m, v)
       \/ \E m \in Honest, XB \in ForgeBinds : Standby0(m, XB)
       \/ \E m \in Honest : \E v \in Vers \ {0} : \E F \in SUBSET Members[v - 1], XB \in ForgeBinds :
             StandbyR(m, v, F, XB)
       \/ \E m \in Honest : \E v \in Vers \ {0} : \E T \in SUBSET Committee[v - 1], XB \in ForgeBinds :
             StandbyS(m, v, T, XB)
    /\ UNCHANGED <<live, released, ev>>

LNext ==
    \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t) \/ StaleSpend(w, s, t)
    \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in (0..MaxGen) \X Tids : MirrorL(m, v, s, b)
    \/ \E t \in Tids : Expire(t)
    \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
    \/ Other

LInit == MCInit /\ live = Tids /\ released = {} /\ ev = {}
LSpec == LInit /\ [][LNext]_lvars

-----------------------------------------------------------------------------
ReleasedFreeThere ==
    \A r \in released :
        \A w \in Members[r[3]] \cap Honest :
            kv[w] = r[3] => ~Holds(w, r[2], MCGenOf(r[1], r[2]), r[1])

ReleasedNotSealedUpTo ==
    \A r \in released :
        \A v \in Vers : v <= r[3] => ~SealedIn(v, r[2], MCGenOf(r[1], r[2]), r[1])

ReleasedVoteRevived ==
    \A r \in released :
        \A v \in Vers, w \in Honest :
            (v >= r[3] /\ HV(v, w, r[2], MCGenOf(r[1], r[2]), r[1])) => Revived(r[1], r[2], r[3], v)

SealInherited ==
    \A w \in Honest, s \in Sigils, t \in Tids, v \in Vers :
        (act[w] /\ v < kv[w] /\ s \in SigilsOf(t) /\ SealedIn(v, s, MCGenOf(t, s), t))
            => ~(bnd[w][s] = NoTid /\ gen[w][s] <= MCGenOf(t, s))

ReleasedNotMirrored ==
    \A r \in released :
        \A m \in Committee[r[3]] \cap Honest : <<MCGenOf(r[1], r[2]), r[1]>> \notin mir[r[3]][m][r[2]]

\* Holds without forged evidence (Forge = FALSE). With MirrorNeed = "none" it is FALSE with no faulty
\* member at all: the expired authorisation is replayed to a standby member and the successor seals it
\* (MC_lrot_mirror_mutant.cfg).
ReleasedNeverSealed ==
    \A r \in released : ~Sealed(r[2], MCGenOf(r[1], r[2]), r[1])

\* ---- Probes: each must be VIOLATED (the situation is reached) ----
NoLate            == "late" \notin ev
NoLateRotation    == "late_rot" \notin ev
NoLateStandby     == "late_standby" \notin ev
NoLateRevived     == "late_revived" \notin ev
NoLateMirror      == "late_mirror" \notin ev
\* A successor holds both of two transitions of s, one of which only a standby member ever held in
\* version 0 (every honest member of version 0 voted the other, which is sealed): what a holder that
\* lost its pledge produces (SPEC 4 rule 6 asks members only). Inv and OneSealAcrossVersions hold there.
NoRivalOverStandbyOnly ==
    ~\E s \in Sigils, t \in Tids, u \in Tids :
        /\ t # u
        /\ \A w \in Members[0] \cap Honest : HV(0, w, s, MCGenOf(u, s), u)
        /\ \E m \in Committee[0] \cap Honest : <<MCGenOf(t, s), t>> \in mir[0][m][s]
        /\ \E w \in Honest : act[w] /\ kv[w] = 1 /\ bnd[w][s] = Contested
NoExpiredSuccessorVote == "expired_successor_vote" \notin ev
\* a release in version 0, then version 1 runs (without the released transition having been revived)
NoReleaseThenNewVersion ==
    ~\E r \in released : r[3] = 0 /\ (\E w \in Honest : act[w] /\ kv[w] = 1)
                                 /\ ~Revived(r[1], r[2], 0, 1)

(* Instances: one coin s; Ta and Tb spend it at generation 0.               *)
CONSTANTS ta, tb      \* model values, so that the two rival transitions are interchangeable too
TidsL == {ta, tb}
HdrL  == [t \in TidsL |-> {<<"s", 0>>}]
TidsOne == {ta}       \* probes that need one transition only
HdrOne  == [t \in TidsOne |-> {<<"s", 0>>}]
\* Members that play the same role are interchangeable.
LSymmetry == Permutations((M0 \cap M1) \ (K0 \cup Byz)) \cup Permutations(TidsL)
=============================================================================
