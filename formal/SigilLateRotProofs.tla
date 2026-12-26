------------------------- MODULE SigilLateRotProofs --------------------------
(***************************************************************************)
(* The late bind on the evidence of a seal (SPEC 5.1 step 4a) under charter *)
(* rotation and constellation succession, for UNBOUNDED versions, members, *)
(* committees, sigils, transitions and generations (TLAPS).                *)
(*                                                                         *)
(* It builds on SigilSuccProofs.tla without changing it (tlapm checks only *)
(* the obligations of this module; CI checks that module's own proofs in   *)
(* its own job).  Added, as in SigilLateRot.tla (its TLC instances):       *)
(* authorisations expire (live), a NEW binding needs a live one (SpendL)   *)
(* or a seal of the member's OWN version for exactly (sigil, gen, tid)     *)
(* (LateSpend); a standby member stores a binding it does not hold only     *)
(* while it is live, or on a seal of its own version for it (MirrorL, SPEC *)
(* 5.5); and the wallet releases an expired pledge that no honest member   *)
(* of the current version v holds (Unpledge, SPEC 4 rule 3).               *)
(*                                                                         *)
(* PROVED:                                                                 *)
(*   LateRefines      every run is a run of SigilSuccProofs' Spec, so Inv, *)
(*                    Safety, one seal per generation across versions,     *)
(*                    death-proof soundness and honest non-equivocation    *)
(*                    hold with the late bind (LateSpecInv, LateSafety).   *)
(*   LateReleaseHeld  for a pledge released in version v, in every later   *)
(*                    state: no honest member of v has voted for the       *)
(*                    transition in v or an earlier version, or holds it   *)
(*                    while it is still in v.                              *)
(*   LateReleaseNotSealed  and version v itself never seals it.            *)
(*   LateReleaseNoReplay   and no MIRROR step ever stores it at an honest  *)
(*                    standby member of v's committee: what a successor of *)
(*                    v adopts from them cannot be fed by a replay of the  *)
(*                    expired authorisation.                               *)
(*   SealInherited    a member of a version later than a sealing one is    *)
(*                    never free to bind that (sigil, gen): it got the     *)
(*                    binding by ADOPT, so a seal of an OLDER version has  *)
(*                    no unbound member to persuade.                       *)
(* NOT proved HERE: that a released transition is never sealed by a LATER *)
(* version.  It is FALSE with a faulty member (ADOPT revives it from a     *)
(* Byzantine signer's evidence; SPEC 4 rule 3a counts the holders for that *)
(* reason), and FALSE for this machine without one: it lets a standby      *)
(* member that enters late take the snapshots of any freezing quorum, not   *)
(* those the members adopted, and mirror before it entered standby, which   *)
(* no operator does (_install) and no standby member does (_active).        *)
(* SigilLateRotAll.tla proves it for every number of versions for this      *)
(* machine restricted by those two rules and by the absence of forged       *)
(* evidence; MC_lrotp_*_mutant.cfg are the counterexamples without them.   *)
(* That the late bind alone never revives a released transition is checked *)
(* by TLC too (ReleasedVoteRevived), and proved there (ReleasedNoHonestVote).*)
(***************************************************************************)
EXTENDS SigilSuccProofs

VARIABLES
    live,       \* transitions whose authorisation has not expired
    released    \* <<t, s, v>>: the pledge of (s, t) released by expiry in version v

lvars == <<vars, live, released>>

\* A new binding needs a live authorisation; a re-vote of the binding held does not (5.1 step 4).
SpendL(w, s, t) ==
    /\ bnd[w][s] = t \/ t \in live
    /\ Spend(w, s, t)
    /\ UNCHANGED <<live, released>>

\* 5.1 step 4a: an unbound member binds an expired authorisation on a seal of its own version.
LateSpend(w, s, t) ==
    /\ t \notin live
    /\ bnd[w][s] = NoTid
    /\ SealedIn(kv[w], s, GenOf(t, s), t)
    /\ Spend(w, s, t)
    /\ UNCHANGED <<live, released>>

\* 5.5 MIRROR: a binding held is acknowledged again; a new one needs a live authorisation or a
\* seal of the standby member's version (the evidence of 5.1 step 4a).
MirrorL(m, v, s, b) ==
    /\ b \in mir[v][m][s] \/ b[2] \in live \/ SealedIn(v, s, b[1], b[2])
    /\ MirrorAck(m, v, s, b)

Expire(t) ==
    /\ t \in live
    /\ live' = live \ {t}
    /\ UNCHANGED <<vars, released>>

Holds(w, s, g, t) ==
    \/ bnd[w][s] = t /\ gen[w][s] = g
    \/ bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s]
    \/ \E v \in Vers : HV(v, w, s, g, t)

Unpledge(t, s, v) ==
    /\ t \notin live /\ s \in SigilsOf(t)
    /\ \A w \in Members[v] \cap Honest :
          act[w] /\ kv[w] = v /\ ~frz[w] /\ ~Holds(w, s, GenOf(t, s), t)
    /\ fz[v] = {}
    /\ \A m \in Committee[v] \cap Honest : <<GenOf(t, s), t>> \notin mir[v][m][s]
    /\ released' = released \cup {<<t, s, v>>}
    /\ UNCHANGED <<vars, live>>

\* Every step of SigilSuccProofs' Next other than Spend and MirrorAck, unchanged.
Other ==
    /\ \/ \E w \in Honest, s \in Sigils : Release(w, s)
       \/ \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
       \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
       \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
       \/ \E w \in Honest : Freeze(w)
       \/ \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
             XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
               Adopt(w, v, F, XB, XD, XS, NG)
       \/ \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
             XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
               AdoptS(w, v, T, XB, XD, XS, NG)
       \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL(m, v, s, b)
       \/ \E m \in Honest, v \in Vers : Fence(m, v)
       \/ \E m \in Honest, XB \in ForgeBinds : Standby0(m, XB)
       \/ \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds : StandbyR(m, v, F, XB)
       \/ \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds : StandbyS(m, v, T, XB)
       \/ \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
    /\ UNCHANGED <<live, released>>

LNext ==
    \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
    \/ Other
    \/ \E t \in Tids : Expire(t)
    \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)

LInit == Init /\ live = Tids /\ released = {}
LSpec == LInit /\ [][LNext]_lvars

-----------------------------------------------------------------------------
(* PART 1: the late bind is one of the proved machine's Spend steps.        *)

LEMMA NextRefines == LNext => [Next]_vars
<1> SUFFICES ASSUME LNext PROVE [Next]_vars OBVIOUS
<1>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
    <2>1. \E w \in Honest, s \in Sigils, t \in Tids : Spend(w, s, t) BY <1>1 DEF SpendL, LateSpend
    <2>. QED BY <2>1 DEF Next, HonestNext
<1>2. CASE Other BY <1>2 DEF Other, MirrorL, Next, HonestNext
<1>3. CASE \E t \in Tids : Expire(t) BY <1>3 DEF Expire
<1>4. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <1>4 DEF Unpledge
<1>. QED BY <1>1, <1>2, <1>3, <1>4 DEF LNext

THEOREM LateRefines == LSpec => Spec
<1>1. LInit => Init BY DEF LInit
<1>2. [LNext]_lvars => [Next]_vars
    <2>1. LNext => [Next]_vars BY NextRefines
    <2>2. UNCHANGED lvars => UNCHANGED vars BY DEF lvars
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, PTL DEF LSpec, Spec

THEOREM LateSpecInv == LSpec => []Inv
BY LateRefines, SpecInv

THEOREM LateSafety ==
    LSpec => [](Safety /\ OneSealAcrossVersions /\ DeathProofsSound /\ HonestNoEquiv)
BY LateRefines, SpecSafety, SpecOneSealAcrossVersions, SpecDeathProofsSound, SpecHonestNoEquiv, PTL

-----------------------------------------------------------------------------
(* PART 2: a released pledge, with the late bind in the run.                *)
RelOK(t, s, v) ==
    \A w \in Members[v] \cap Honest :
        /\ act[w] /\ kv[w] >= v
        /\ \A u \in Vers : u <= v => ~HV(u, w, s, GenOf(t, s), t)
        /\ kv[w] = v =>
              /\ ~(bnd[w][s] = t /\ gen[w][s] = GenOf(t, s))
              /\ ~(bnd[w][s] = Contested /\ <<GenOf(t, s), t>> \in cand[w][s])

RI ==
    /\ live \subseteq Tids
    /\ released \subseteq Tids \X Sigils \X Vers
    /\ \A r \in released :
          r[1] \notin live /\ r[2] \in SigilsOf(r[1]) /\ RelOK(r[1], r[2], r[3])

\* Steps that keep every honest record and every honest vote keep RelOK.
LEMMA Frame ==
    ASSUME NEW t, NEW s, NEW v, RelOK(t, s, v),
           UNCHANGED <<act, kv, gen, bnd, cand>>,
           \A u : \A w \in Honest : \A g, x : HV(u, w, s, g, x)' => HV(u, w, s, g, x)
    PROVE  RelOK(t, s, v)'
BY DEF RelOK

LEMMA RIStep ==
    ASSUME Inv, RI, [LNext]_lvars
    PROVE  RI'
<1> USE DEF RI
<1>0. TypeOK BY DEF Inv
<1>a. CASE UNCHANGED lvars
    BY <1>a DEF lvars, vars, RelOK, HV
<1>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
    <2>1. PICK w0 \in Honest, s0 \in Sigils, t0 \in Tids : SpendL(w0, s0, t0) \/ LateSpend(w0, s0, t0)
        BY <1>1
    <2>2. Spend(w0, s0, t0) /\ UNCHANGED <<live, released>> BY <2>1 DEF SpendL, LateSpend
    <2>3. GenOf(t0, s0) \in Nat BY <2>2, GenOfSpec DEF Spend
    <2> SUFFICES ASSUME NEW r \in released PROVE RelOK(r[1], r[2], r[3])'
        BY <2>2
    <2> DEFINE t == r[1]
               s == r[2]
               v == r[3]
               g == GenOf(t, s)
    <2>4. t \in Tids /\ s \in Sigils /\ v \in Vers /\ t \notin live /\ s \in SigilsOf(t) /\ RelOK(t, s, v)
        OBVIOUS
    <2>5. g \in Nat BY <2>4, GenOfSpec
    <2> SUFFICES ASSUME NEW w \in Members[v] \cap Honest
                 PROVE  /\ act'[w] /\ kv'[w] >= v
                        /\ \A u \in Vers : u <= v => ~HV(u, w, s, g, t)'
                        /\ kv'[w] = v =>
                              /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                              /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
        BY DEF RelOK
    <2>6. act[w] /\ kv[w] >= v /\ (\A u \in Vers : u <= v => ~HV(u, w, s, g, t))
        BY <2>4 DEF RelOK
    <2>7. act' = act /\ kv' = kv /\ cand' = cand BY <2>2 DEF Spend
    <2>8. kv[w] \in Vers /\ kv[w] \in Nat /\ v \in Nat BY <1>0, VersType DEF TypeOK
    \* The new vote is not the released one by a member of v in v or earlier.
    <2>9. ~(w = w0 /\ s = s0 /\ g = GenOf(t0, s0) /\ t = t0 /\ kv[w0] = v)
        <3> SUFFICES ASSUME w = w0, s = s0, g = GenOf(t0, s0), t = t0, kv[w0] = v PROVE FALSE
            OBVIOUS
        <3>1. ~(bnd[w][s] = t /\ gen[w][s] = g) BY <2>4 DEF RelOK
        <3>2. CASE SpendL(w0, s0, t0)
            <4>1. bnd[w0][s0] = t0 \/ t0 \in live BY <3>2 DEF SpendL
            <4>2. bnd[w0][s0] = t0 BY <4>1, <2>4
            <4>3. t0 # NoTid BY TidsNoTid, <2>4
            <4>4. GenOf(t0, s0) = gen[w0][s0] BY <2>2, <4>2, <4>3 DEF Spend
            <4>. QED BY <3>1, <4>2, <4>4
        <3>3. CASE LateSpend(w0, s0, t0)
            <4>1. SealedIn(v, s, g, t) BY <3>3 DEF LateSpend
            <4>2. \E x \in Voters(v, s, g, t) : x \in Honest
                BY <4>1, <2>4, QuorumHasHonest DEF SealedIn, SealedInV, Voters, VotersV
            <4>3. PICK x \in Voters(v, s, g, t) : x \in Honest BY <4>2
            <4>4. x \in Members[v] \cap Honest /\ HV(v, x, s, g, t) BY <4>3 DEF Voters, VotersV, HV
            <4>. QED BY <4>4, <2>4, <2>8 DEF RelOK
        <3>. QED BY <2>1, <3>2, <3>3
    <2>10. \A u \in Vers : u <= v => ~HV(u, w, s, g, t)'
        <3> SUFFICES ASSUME NEW u \in Vers, u <= v, HV(u, w, s, g, t)' PROVE FALSE OBVIOUS
        <3>1. votes' = votes \cup {Vote(kv[w0], w0, s0, GenOf(t0, s0), t0)} BY <2>2 DEF Spend
        <3>2. ~HV(u, w, s, g, t) BY <2>6
        <3>3. Vote(u, w, s, g, t) = Vote(kv[w0], w0, s0, GenOf(t0, s0), t0) BY <3>1, <3>2 DEF HV
        <3>4. u = kv[w0] /\ w = w0 /\ s = s0 /\ g = GenOf(t0, s0) /\ t = t0 BY <3>3, VoteEq
        <3>5. u \in Nat BY VersType
        <3>6. kv[w0] = v BY <3>4, <3>5, <2>6, <2>8
        <3>. QED BY <3>4, <3>6, <2>9
    <2>11. ASSUME kv[w] = v
           PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                  /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand[w][s])
        <3>1. ~(bnd[w][s] = t /\ gen[w][s] = g) /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
            BY <2>4, <2>11 DEF RelOK
        <3>2. CASE w = w0 /\ s = s0
            <4>1. bnd'[w][s] = t0 /\ gen'[w][s] = GenOf(t0, s0) BY <3>2, <2>2, <1>0 DEF Spend, TypeOK
            <4>2. ~(t = t0 /\ g = GenOf(t0, s0)) BY <2>9, <2>11, <3>2
            <4>3. t0 # Contested BY ContestedFresh
            <4>. QED BY <4>1, <4>2, <4>3
        <3>3. CASE ~(w = w0 /\ s = s0)
            <4>1. bnd'[w][s] = bnd[w][s] /\ gen'[w][s] = gen[w][s] BY <3>3, <2>2, <2>4, <1>0 DEF Spend, TypeOK
            <4>. QED BY <4>1, <3>1
        <3>. QED BY <3>2, <3>3
    <2>. QED BY <2>6, <2>7, <2>10, <2>11
<1>2. CASE \E t \in Tids : Expire(t)
    BY <1>2 DEF Expire, vars, RelOK, HV
<1>3. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
    <2>1. PICK t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <1>3
    <2>2. RelOK(t, s, v)
        BY <2>1, VersType DEF Unpledge, RelOK, Holds
    <2>3. \A a, b, c : RelOK(a, b, c)' <=> RelOK(a, b, c)
        BY <2>1 DEF Unpledge, vars, RelOK, HV
    <2>. QED BY <2>1, <2>2, <2>3 DEF Unpledge
<1>4. CASE Other
    <2> SUFFICES ASSUME NEW r \in released PROVE RelOK(r[1], r[2], r[3])'
        BY <1>4 DEF Other
    <2> DEFINE t == r[1]
               s == r[2]
               v == r[3]
               g == GenOf(t, s)
    <2>1. t \in Tids /\ s \in Sigils /\ v \in Vers /\ RelOK(t, s, v) OBVIOUS
    <2>2. v \in Nat /\ g \in Nat /\ t # NoTid /\ t # Contested
        BY <2>1, VersType, GenOfSpec, TidsNoTid, ContestedFresh
    <2>3. CASE \E w \in Honest, x \in Sigils : Release(w, x)
        <3>1. PICK w0 \in Honest, s0 \in Sigils : Release(w0, s0) BY <2>3
        <3>2. UNCHANGED <<votes, act, kv, cand>> BY <3>1 DEF Release
        <3>3. \A w \in Honest : bnd'[w][s] = t => bnd[w][s] = t /\ gen'[w][s] = gen[w][s]
            BY <3>1, <2>2, <2>1, <1>0 DEF Release, TypeOK
        <3>4. \A w \in Honest : bnd'[w][s] = Contested => bnd[w][s] = Contested
            BY <3>1, <2>1, <1>0, ContestedFresh DEF Release, TypeOK
        <3>. QED BY <3>2, <3>3, <3>4, <2>1 DEF RelOK, HV
    <2>4. CASE \E w \in Honest, x \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, x, c, ng)
        <3>1. PICK w0 \in Honest, s0 \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w0, s0, c, ng)
            BY <2>4
        <3>2. UNCHANGED <<votes, act, kv>> BY <3>1 DEF ReleaseCand
        <3>3. \A w \in Honest : /\ bnd'[w][s] # t \/ (bnd[w][s] = t /\ gen'[w][s] = gen[w][s])
            <4> SUFFICES ASSUME NEW w \in Honest, bnd'[w][s] = t
                         PROVE  bnd[w][s] = t /\ gen'[w][s] = gen[w][s]
                OBVIOUS
            <4>1. CASE w = w0 /\ s = s0
                <5>1. bnd'[w][s] \in {NoTid, Contested} BY <4>1, <3>1, <1>0 DEF ReleaseCand, TypeOK
                <5>. QED BY <5>1, <2>2
            <4>2. CASE ~(w = w0 /\ s = s0)
                BY <4>2, <3>1, <2>1, <1>0 DEF ReleaseCand, TypeOK
            <4>. QED BY <4>1, <4>2
        <3>4. \A w \in Honest : (bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
                  => (bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
            <4> SUFFICES ASSUME NEW w \in Honest, bnd'[w][s] = Contested, <<g, t>> \in cand'[w][s]
                         PROVE  bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s]
                OBVIOUS
            <4>1. CASE w = w0 /\ s = s0
                <5>1. bnd[w][s] = Contested BY <4>1, <3>1 DEF ReleaseCand
                <5>2. cand'[w][s] \subseteq cand[w][s] BY <4>1, <3>1, <1>0 DEF ReleaseCand, TypeOK
                <5>. QED BY <5>1, <5>2
            <4>2. CASE ~(w = w0 /\ s = s0)
                BY <4>2, <3>1, <2>1, <1>0 DEF ReleaseCand, TypeOK
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <3>2, <3>3, <3>4, <2>1 DEF RelOK, HV
    <2>5. CASE \/ \E w \in Honest, x \in Sigils, b \in Nat \X Tids : ResolveContested(w, x, b)
               \/ \E w \in Honest, x \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, x, b)
        <3>1. PICK w0 \in Honest, s0 \in Sigils, b \in Nat \X Tids :
                  /\ bnd[w0][s0] = Contested /\ b \in cand[w0][s0]
                  /\ gen' = [gen EXCEPT ![w0][s0] = b[1]]
                  /\ bnd' = [bnd EXCEPT ![w0][s0] = b[2]]
                  /\ cand' = [cand EXCEPT ![w0][s0] = {}]
                  /\ UNCHANGED <<votes, act, kv>>
            BY <2>5 DEF ResolveContested, LoneSurvivor
        <3>2. \A w \in Honest : kv[w] = v /\ w \in Members[v] =>
                  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                  /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
            <4> SUFFICES ASSUME NEW w \in Honest, kv[w] = v, w \in Members[v]
                         PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                                /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
                OBVIOUS
            <4>1. /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
                  /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
                BY <2>1 DEF RelOK
            <4>2. CASE w = w0 /\ s = s0
                <5>1. bnd'[w][s] = b[2] /\ gen'[w][s] = b[1] BY <4>2, <3>1, <1>0 DEF TypeOK
                <5>2. b[2] \in Tids /\ b = <<b[1], b[2]>> OBVIOUS
                <5>3. ~(b[2] = t /\ b[1] = g) BY <5>2, <3>1, <4>1, <4>2
                <5>. QED BY <5>1, <5>2, <5>3, ContestedFresh
            <4>3. CASE ~(w = w0 /\ s = s0)
                <5>1. bnd'[w][s] = bnd[w][s] /\ gen'[w][s] = gen[w][s] /\ cand'[w][s] = cand[w][s]
                    BY <4>3, <3>1, <2>1, <1>0 DEF TypeOK
                <5>. QED BY <5>1, <4>1
            <4>. QED BY <4>2, <4>3
        <3>. QED BY <3>1, <3>2, <2>1 DEF RelOK, HV
    <2>6. CASE \E w \in Honest : Freeze(w)
        <3>. QED BY <2>6, <2>1, Frame DEF Freeze, HV
    <2>7. CASE \/ \E w \in Honest, u \in Vers, F \in SUBSET Witnesses,
                     XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                       Adopt(w, u, F, XB, XD, XS, NG)
               \/ \E w \in Honest, u \in Vers, T \in SUBSET Witnesses,
                     XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                       AdoptS(w, u, T, XB, XD, XS, NG)
        <3>0. \E w0 \in Honest, v1 \in Vers : \E EB, ED, XS, NG : AdoptCore(w0, v1, EB, ED, XS, NG)
            BY <2>7 DEF Adopt, AdoptS
        <3>a. PICK w0 \in Honest, v1 \in Vers : \E EB, ED, XS, NG : AdoptCore(w0, v1, EB, ED, XS, NG)
            BY <3>0
        <3>1. PICK EB, ED, XS, NG : AdoptCore(w0, v1, EB, ED, XS, NG) BY <3>a
        <3> SUFFICES ASSUME NEW w \in Members[v] \cap Honest
                     PROVE  /\ act'[w] /\ kv'[w] >= v
                            /\ \A u \in Vers : u <= v => ~HV(u, w, s, g, t)'
                            /\ kv'[w] = v =>
                                  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                                  /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
            BY DEF RelOK
        <3>2. /\ act[w] /\ kv[w] >= v
              /\ \A u \in Vers : u <= v => ~HV(u, w, s, g, t)
              /\ kv[w] = v =>
                    /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
                    /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
            BY <2>1 DEF RelOK
        <3>3. votes' = votes BY <3>1 DEF AdoptCore
        <3>4. CASE w = w0
            <4>1. kv[w] < v1 BY <3>4, <3>1, <3>2 DEF AdoptCore
            <4>2. act'[w] /\ kv'[w] = v1 BY <3>4, <3>1, <1>0 DEF AdoptCore, TypeOK
            <4>3. kv[w] \in Nat /\ v1 \in Nat BY <1>0, VersType DEF TypeOK
            <4>4. v1 > v BY <4>1, <4>3, <3>2, <2>2
            <4>. QED BY <4>2, <4>3, <4>4, <3>2, <3>3, <2>2 DEF HV
        <3>5. CASE w # w0
            <4>1. /\ act'[w] = act[w] /\ kv'[w] = kv[w] /\ gen'[w] = gen[w]
                  /\ bnd'[w] = bnd[w] /\ cand'[w] = cand[w]
                BY <3>5, <3>1, <1>0 DEF AdoptCore, TypeOK
            <4>. QED BY <4>1, <3>2, <3>3 DEF HV
        <3>. QED BY <3>4, <3>5
    <2>8. CASE \/ \E m \in Honest, u \in Vers, x \in Sigils, b \in Nat \X Tids : MirrorL(m, u, x, b)
               \/ \E m \in Honest, u \in Vers : Fence(m, u)
               \/ \E m \in Honest, XB \in ForgeBinds : Standby0(m, XB)
               \/ \E m \in Honest, u \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds : StandbyR(m, u, F, XB)
               \/ \E m \in Honest, u \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds : StandbyS(m, u, T, XB)
        <3>1. UNCHANGED <<votes, act, kv, gen, bnd, cand>>
            BY <2>8 DEF MirrorL, MirrorAck, Fence, Standby0, StandbyR, StandbyS, StandbyCore
        <3>. QED BY <3>1, <2>1, Frame DEF HV
    <2>9. CASE \E b \in Byz, u \in Vers, x \in Sigils, gg \in Nat, y \in Tids : ByzVote(b, u, x, gg, y)
        <3>1. PICK b \in Byz, u \in Vers, x \in Sigils, gg \in Nat, y \in Tids : ByzVote(b, u, x, gg, y)
            BY <2>9
        <3>2. \A uu : \A w \in Honest : \A a, c, d : HV(uu, w, a, c, d)' => HV(uu, w, a, c, d)
            <4> SUFFICES ASSUME NEW uu, NEW w \in Honest, NEW a, NEW c, NEW d, HV(uu, w, a, c, d)'
                         PROVE  HV(uu, w, a, c, d)
                OBVIOUS
            <4>1. w # b BY HonestByzDisjoint
            <4>2. Vote(uu, w, a, c, d) # Vote(u, b, x, gg, y) BY <4>1, VoteEq
            <4>. QED BY <3>1, <4>2 DEF ByzVote, HV
        <3>3. UNCHANGED <<act, kv, gen, bnd, cand>> BY <3>1 DEF ByzVote
        <3>. QED BY <3>2, <3>3, <2>1, Frame
    <2>. QED BY <1>4, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Other
<1>. QED BY <1>a, <1>1, <1>2, <1>3, <1>4 DEF LNext

THEOREM LateSpecRI == LSpec => []RI
<1>1. LInit => RI BY DEF LInit, RI
<1>2. Inv /\ RI /\ [LNext]_lvars => RI' BY RIStep
<1>. QED BY <1>1, <1>2, LateSpecInv, PTL DEF LSpec

\* What the release rests on, for the version it was decided in and every earlier one.
ReleasedHeldByNoOne ==
    \A r \in released : RelOK(r[1], r[2], r[3])

ReleasedNotSealedThere ==
    \A r \in released : ~SealedIn(r[3], r[2], GenOf(r[1], r[2]), r[1])

THEOREM LateReleaseHeld == LSpec => []ReleasedHeldByNoOne
<1>1. RI => ReleasedHeldByNoOne BY DEF RI, ReleasedHeldByNoOne
<1>. QED BY <1>1, LateSpecRI, PTL

THEOREM LateReleaseNotSealed == LSpec => []ReleasedNotSealedThere
<1>1. RI => ReleasedNotSealedThere
    <2> SUFFICES ASSUME RI, NEW r \in released,
                        SealedIn(r[3], r[2], GenOf(r[1], r[2]), r[1])
                 PROVE  FALSE
        BY DEF ReleasedNotSealedThere
    <2> DEFINE t == r[1]
               s == r[2]
               v == r[3]
               g == GenOf(t, s)
    <2>1. v \in Vers /\ RelOK(t, s, v) BY DEF RI
    <2>2. \E x \in Voters(v, s, g, t) : x \in Honest
        BY <2>1, QuorumHasHonest DEF SealedIn, SealedInV, Voters, VotersV
    <2>3. PICK x \in Voters(v, s, g, t) : x \in Honest BY <2>2
    <2>4. x \in Members[v] \cap Honest /\ HV(v, x, s, g, t) BY <2>3 DEF Voters, VotersV, HV
    <2>5. v <= v BY <2>1, VersType
    <2>. QED BY <2>1, <2>4, <2>5 DEF RelOK
<1>. QED BY <1>1, LateSpecRI, PTL

-----------------------------------------------------------------------------
(* The replay path: a MIRROR of a released transition, at the committee of  *)
(* the version that released it, never stores anything.                    *)
NoReplayStep ==
    \A r \in released, m \in Honest :
        MirrorL(m, r[3], r[2], <<GenOf(r[1], r[2]), r[1]>>) => mir' = mir

LEMMA NoReplay == Inv /\ RI => NoReplayStep
<1> SUFFICES ASSUME Inv, RI, NEW r \in released, NEW m \in Honest,
                    MirrorL(m, r[3], r[2], <<GenOf(r[1], r[2]), r[1]>>)
             PROVE  mir' = mir
    BY DEF NoReplayStep
<1> DEFINE t == r[1]
           s == r[2]
           v == r[3]
           g == GenOf(t, s)
           b == <<g, t>>
<1>1. t \in Tids /\ s \in Sigils /\ v \in Vers /\ t \notin live /\ RelOK(t, s, v) BY DEF RI
<1>2. ~SealedIn(v, s, g, t)
    <2> SUFFICES ASSUME SealedIn(v, s, g, t) PROVE FALSE OBVIOUS
    <2>1. \E x \in Voters(v, s, g, t) : x \in Honest
        BY <1>1, QuorumHasHonest DEF SealedIn, SealedInV, Voters, VotersV
    <2>2. PICK x \in Voters(v, s, g, t) : x \in Honest BY <2>1
    <2>3. x \in Members[v] \cap Honest /\ HV(v, x, s, g, t) BY <2>2 DEF Voters, VotersV, HV
    <2>4. v <= v BY <1>1, VersType
    <2>. QED BY <1>1, <2>3, <2>4 DEF RelOK
<1>3. b[1] = g /\ b[2] = t OBVIOUS
<1>4. b \in mir[v][m][s] BY <1>1, <1>2, <1>3 DEF MirrorL
<1>5. mir' = [mir EXCEPT ![v][m][s] = @ \cup {b}] BY DEF MirrorL, MirrorAck
<1>6. mir \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]] BY DEF Inv, TypeOK
<1>7. mir[v][m][s] \cup {b} = mir[v][m][s] BY <1>4
<1>. QED BY <1>1, <1>5, <1>6, <1>7

THEOREM LateReleaseNoReplay == LSpec => [][NoReplayStep]_lvars
<1>1. Inv /\ RI => [NoReplayStep]_lvars BY NoReplay
<1>. QED BY <1>1, LateSpecInv, LateSpecRI, PTL

-----------------------------------------------------------------------------
(* PART 3: a later version's member already holds what an earlier one sealed. *)
SealInherited ==
    \A w \in Honest, s \in Sigils, t \in Tids, v \in Vers :
        (act[w] /\ v < kv[w] /\ s \in SigilsOf(t) /\ SealedIn(v, s, GenOf(t, s), t))
            => ~(bnd[w][s] = NoTid /\ gen[w][s] <= GenOf(t, s))

THEOREM Inv_SealInherited == Inv => SealInherited
<1> SUFFICES ASSUME Inv, NEW w \in Honest, NEW s \in Sigils, NEW t \in Tids, NEW v \in Vers,
                    act[w], v < kv[w], s \in SigilsOf(t), SealedIn(v, s, GenOf(t, s), t),
                    bnd[w][s] = NoTid, gen[w][s] <= GenOf(t, s)
             PROVE  FALSE
    BY DEF SealInherited
<1> DEFINE g == GenOf(t, s)
           A == Voters(v, s, g, t)
<1>1. g \in Nat BY GenOfSpec
<1>2. TypeOK BY DEF Inv
<1>3. kv[w] \in Vers /\ kv[w] \in adv[w] BY <1>2 DEF Inv, AdvShape, TypeOK
<1>4. A \subseteq Members[v] /\ Cardinality(A) >= Quorum[v]
    BY DEF Voters, VotersV, SealedIn, SealedInV
<1>5. PICK h \in A : /\ h \in Honest
                     /\ \A x \in Sigils, c \in Nat, u \in Tids :
                            HV(v, h, x, c, u) => <<c, u>> \in hev[kv[w]][w][x]
    BY <1>3, <1>4, InheritVote
<1>6. HV(v, h, s, g, t) BY <1>5 DEF Voters, VotersV, HV
<1>7. <<g, t>> \in hev[kv[w]][w][s] BY <1>5, <1>6, <1>1
<1>8. <<g, t>> \in lg[w][s] BY <1>7 DEF Inv, EvLogged
<1>9. LET b == <<g, t>> IN
        \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
        \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
        \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
        \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
           /\ NSealed(s, gen[w][s], bnd[w][s])
    BY <1>8 DEF Inv, LogOK
<1>10. gen[w][s] \in Nat BY <1>2 DEF TypeOK
<1>11. t # NoTid /\ Contested # NoTid /\ NoTid \notin Tids BY TidsNoTid, ContestedFresh
<1>. QED BY <1>9, <1>10, <1>11, <1>1

THEOREM LateSpecSealInherited == LSpec => []SealInherited
BY Inv_SealInherited, LateSpecInv, PTL
=============================================================================
