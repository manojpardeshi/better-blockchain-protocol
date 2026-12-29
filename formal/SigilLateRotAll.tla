------------------------- MODULE SigilLateRotAll --------------------------
(***************************************************************************)
(* A pledge released by expiry is never sealed, by ANY later version, and  *)
(* no honest member ever votes for it from the releasing version on:       *)
(* UNBOUNDED versions, members, committees, sigils, transitions and        *)
(* generations (TLAPS).  It completes the late-bind proof of               *)
(* SigilLateRotProofs.tla, which covers the releasing version only.        *)
(*                                                                         *)
(* WHY SigilLateRotProofs.tla STOPPED AT THE RELEASING VERSION.  Its machine *)
(* lets a member of a successor committee enter standby LATE, after a      *)
(* pledge was released in that version, with ANY freezing quorum's         *)
(* snapshots.  A quorum that no member of the version used may hold the    *)
(* released binding (a member that voted it while it was live, and froze   *)
(* after the others handed over); the late standby member mirrors it, its  *)
(* successor adopts it and seals it.  TLC finds it with three versions on  *)
(* this very module (MC_lrotp_standby_mutant.cfg), and the code could do it: *)
(* the wallet released while a standby member had not entered standby yet  *)
(* (tests/test_late_standby_release.py).                                   *)
(*                                                                         *)
(* THEREFORE the property is proved for the machine of SigilLateRotProofs.tla *)
(* RESTRICTED by three guards; every run of the restricted machine is a run *)
(* of that machine (LateRefines2), so everything proved there still holds: *)
(*   ForgeOK     no Byzantine signer adds a binding released below the      *)
(*               adopting version to the evidence of an ADOPT or STANDBY.   *)
(*               ASSUMED by LSpec2 and LSpec3 (MC_lrotp_forge_mutant.cfg   *)
(*               shows the property false without it), ENFORCED by LSpec4,  *)
(*               the machine with release certificates (SPEC 5.8).          *)
(*   EntryOK     a standby member enters standby for v either with evidence *)
(*               that an adopter of v adopted (EvOK), or while nothing has *)
(*               been released in v.                                       *)
(*   MirrorGate  (SPEC 5.5 MIRROR, succession.py _active) a standby member *)
(*               mirrors only for the version it entered standby for.      *)
(* A pledge whose transition already had a death proof when it was         *)
(* released (the ghost rd) is outside the claim: such a transition can     *)
(* never complete anyway (DeathProofsSound), whatever is sealed.           *)
(*                                                                         *)
(* THE CODE'S MACHINE (LSpec3) has no guard on the evidence a standby member *)
(* takes.  Instead the release waits (Entered): a pledge is released in v  *)
(* only once every honest member of v's committee stands by for v, as      *)
(* Unpledge already asks every honest member of v to have adopted v.  The  *)
(* code enforces it in sigil/wallet.py unpledge_if_unbound (_serves: each  *)
(* member of the current charter says, before its STATUS, that it serves   *)
(* this version).  LSpec3 => LSpec2 (CodeRefines): an honest member enters *)
(* standby for v once, so it never enters after a release in v.            *)
(*                                                                         *)
(* THE CODE'S MACHINE WITH RELEASE CERTIFICATES (LSpec4, last part) has no *)
(* ForgeOK: a release leaves a certificate at every member and standby      *)
(* member, handovers carry it, and the adopter strips what it names from    *)
(* the evidence.  LSpec4 => LSpec3 (CertRefines).                           *)
(* NOT COVERED: the code also drops what a certificate names from HONEST   *)
(* logs, and a certificate may be stored in part.  LSpec4 has neither, and *)
(* with both, two rival transitions can be sealed (MC_lrotd.tla).          *)
(*                                                                         *)
(* PROVED:                                                                 *)
(*   CodeRefines            every run of the code's machine is a run of    *)
(*                          the restricted one, so the results hold of it. *)
(*   LateRefines2           every run of the restricted machine is a run   *)
(*                          of SigilLateRotProofs.tla's LSpec.             *)
(*   ReleasedNoHonestVote   no honest key votes for a released transition  *)
(*                          in any version from the releasing one on.      *)
(*   ReleasedNeverSealed    no version seals it (not before the release's  *)
(*                          version either: the members of the release's   *)
(*                          version inherited every older seal).           *)
(*   ReleasedNeverComplete  a released transition never completes.         *)
(*   CertRefines            every run of the certificate machine is a run  *)
(*                          of the code's, so the results hold of it with  *)
(*                          no assumption on what a Byzantine signer adds  *)
(*                          (CertNeverSealed, CertNoHonestVote,            *)
(*                          CertNeverComplete).                            *)
(***************************************************************************)
EXTENDS SigilLateRotProofs

VARIABLE rd     \* (ghost) the released <<t, s, v>> whose t already had a death proof

lvars2 == <<lvars, rd>>

(* ---- the three guards (overridable by TLC mutants) ---------------------- *)
\* XB, taken into version x, holds no binding released in a version below x.
ForgeOK(x, XB) == \A r \in released \ rd : r[3] < x => <<GenOf(r[1], r[2]), r[1]>> \notin XB[r[2]]

EvOK(x, E) ==
    \/ \A w \in Honest : x \notin adv[w]
    \/ \E w \in Honest : x \in adv[w] /\ \A s \in Sigils : E[s] \subseteq hev[x][w][s]

\* A standby member enters v with adopted evidence, or before anything was released in v.
EntryOK(x, E) == EvOK(x, E) \/ \A r \in released \ rd : r[3] # x

MirrorGate(m, x) == m \in sa[x]

MirrorL2(m, v, s, b) == MirrorGate(m, v) /\ MirrorL(m, v, s, b)

HonestOther2 ==
    /\ \/ \E w \in Honest, s \in Sigils : Release(w, s)
       \/ \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
       \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
       \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
       \/ \E w \in Honest : Freeze(w)
       \/ \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
             XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
               ForgeOK(v, XB) /\ Adopt(w, v, F, XB, XD, XS, NG)
       \/ \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
             XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
               ForgeOK(v, XB) /\ AdoptS(w, v, T, XB, XD, XS, NG)
       \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
       \/ \E m \in Honest, v \in Vers : Fence(m, v)
       \/ \E m \in Honest, XB \in ForgeBinds : ForgeOK(1, XB) /\ Standby0(m, XB)
       \/ \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
             ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
                         /\ EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)])
       \/ \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
             ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
                         /\ EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)])
    /\ UNCHANGED <<live, released>>

Other2 ==
    \/ HonestOther2
    \/ /\ \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
       /\ UNCHANGED <<live, released>>

LNext2 ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
       \/ Other2
       \/ \E t \in Tids : Expire(t)
       \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
    /\ rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) }

LInit2 == LInit /\ rd = {}
LSpec2 == LInit2 /\ [][LNext2]_lvars2

-----------------------------------------------------------------------------
(* PART 1: the restricted machine is a run of SigilLateRotProofs.tla's.     *)

LEMMA Other2Refines == Other2 => Other
<1> SUFFICES ASSUME Other2 PROVE Other OBVIOUS
<1>1. CASE HonestOther2
    <2>0. UNCHANGED <<live, released>> BY <1>1 DEF HonestOther2
    <2>1. CASE \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                  XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                    ForgeOK(v, XB) /\ Adopt(w, v, F, XB, XD, XS, NG)
        BY <2>0, <2>1 DEF Other
    <2>2. CASE \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                  XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                    ForgeOK(v, XB) /\ AdoptS(w, v, T, XB, XD, XS, NG)
        BY <2>0, <2>2 DEF Other
    <2>3. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
        BY <2>0, <2>3 DEF Other, MirrorL2
    <2>4. CASE \E m \in Honest, XB \in ForgeBinds : ForgeOK(1, XB) /\ Standby0(m, XB)
        BY <2>0, <2>4 DEF Other
    <2>5. CASE \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                  ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
                              /\ EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)])
        BY <2>0, <2>5 DEF Other
    <2>6. CASE \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                  ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
                              /\ EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)])
        BY <2>0, <2>6 DEF Other
    <2>7. CASE \/ \E w \in Honest, s \in Sigils : Release(w, s)
               \/ \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
               \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
               \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
               \/ \E w \in Honest : Freeze(w)
               \/ \E m \in Honest, v \in Vers : Fence(m, v)
        BY <2>0, <2>7 DEF Other
    <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF HonestOther2
<1>2. CASE /\ \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
           /\ UNCHANGED <<live, released>>
    BY <1>2 DEF Other
<1>. QED BY <1>1, <1>2 DEF Other2

LEMMA Next2Refines == LNext2 => LNext
<1> SUFFICES ASSUME LNext2 PROVE LNext OBVIOUS
<1>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
    BY <1>1 DEF LNext
<1>2. CASE Other2 BY <1>2, Other2Refines DEF LNext
<1>3. CASE \E t \in Tids : Expire(t) BY <1>3 DEF LNext
<1>4. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <1>4 DEF LNext
<1>. QED BY <1>1, <1>2, <1>3, <1>4 DEF LNext2

THEOREM LateRefines2 == LSpec2 => LSpec
<1>1. LInit2 => LInit BY DEF LInit2
<1>2. [LNext2]_lvars2 => [LNext]_lvars
    <2>1. LNext2 => LNext BY Next2Refines
    <2>2. UNCHANGED lvars2 => UNCHANGED lvars BY DEF lvars2
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, PTL DEF LSpec2, LSpec

THEOREM Late2Inv == LSpec2 => [](Inv /\ RI)
BY LateRefines2, LateSpecInv, LateSpecRI, PTL


-----------------------------------------------------------------------------
(* PART 2: three static facts of the machine.                               *)
Aux ==
    /\ \A x \in Vers : \A h \in fr[x] : h \in Members[x]
    /\ \A x \in Vers : \A m \in sa[x] : m \in Committee[x]
    /\ \A x \in Vers, m \in Honest : m \notin sa[x] => \A s \in Sigils : mir[x][m][s] = {}

LEMMA AuxInit == LInit2 => Aux
BY DEF LInit2, LInit, Init, InitRecords, Aux

LEMMA StepClass ==
    ASSUME [LNext2]_lvars2
    PROVE  \/ UNCHANGED <<fr, sa, mir>>
           \/ \E w \in Honest : Freeze(w)
           \/ \E m \in Honest, v \in Vers : \E E : StandbyCore(m, v, E)
           \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
<1>0. CASE UNCHANGED lvars2 BY <1>0 DEF lvars2, lvars, vars
<1>1. CASE LNext2
    <2>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
        <3>1. PICK w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t) BY <2>1
        <3>. QED BY <3>1 DEF SpendL, LateSpend, Spend
    <2>2. CASE \E t \in Tids : Expire(t) BY <2>2 DEF Expire, vars
    <2>3. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <2>3 DEF Unpledge, vars
    <2>4. CASE Other2
        <3>1. CASE \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
            BY <3>1 DEF ByzVote
        <3>2. CASE HonestOther2
            <4>1. CASE \E w \in Honest, s \in Sigils : Release(w, s) BY <4>1 DEF Release
            <4>2. CASE \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
                BY <4>2 DEF ReleaseCand
            <4>3. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
                BY <4>3 DEF ResolveContested
            <4>4. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
                BY <4>4 DEF LoneSurvivor
            <4>5. CASE \E w \in Honest : Freeze(w) BY <4>5
            <4>6. CASE \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                          XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                            ForgeOK(v, XB) /\ Adopt(w, v, F, XB, XD, XS, NG)
                BY <4>6 DEF Adopt, AdoptCore
            <4>7. CASE \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                          XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                            ForgeOK(v, XB) /\ AdoptS(w, v, T, XB, XD, XS, NG)
                BY <4>7 DEF AdoptS, AdoptCore
            <4>8. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
                BY <4>8
            <4>9. CASE \E m \in Honest, v \in Vers : Fence(m, v) BY <4>9 DEF Fence
            <4>10. CASE \E m \in Honest, XB \in ForgeBinds : ForgeOK(1, XB) /\ Standby0(m, XB)
                BY <4>10 DEF Standby0
            <4>11. CASE \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                          ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
                                      /\ EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)])
                BY <4>11 DEF StandbyR
            <4>12. CASE \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                          ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
                                      /\ EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)])
                BY <4>12 DEF StandbyS
            <4>. QED BY <3>2, <4>1, <4>2, <4>3, <4>4, <4>5, <4>6, <4>7, <4>8, <4>9, <4>10, <4>11, <4>12
                     DEF HonestOther2
        <3>. QED BY <2>4, <3>1, <3>2 DEF Other2
    <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4 DEF LNext2
<1>. QED BY <1>0, <1>1

LEMMA AuxStep ==
    ASSUME Inv, Aux, [LNext2]_lvars2
    PROVE  Aux'
<1>0. TypeOK BY DEF Inv
<1>cls. \/ UNCHANGED <<fr, sa, mir>>
        \/ \E w \in Honest : Freeze(w)
        \/ \E m \in Honest, v \in Vers : \E E : StandbyCore(m, v, E)
        \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
    BY StepClass
<1>1. CASE UNCHANGED <<fr, sa, mir>> BY <1>1 DEF Aux
<1>2. CASE \E w \in Honest : Freeze(w)
    <2>1. PICK w0 \in Honest : Freeze(w0) BY <1>2
    <2>2. act[w0] /\ fr' = [fr EXCEPT ![kv[w0]] = @ \cup {w0}] /\ UNCHANGED <<sa, mir>>
        BY <2>1 DEF Freeze
    <2>3. kv[w0] \in Vers /\ w0 \in Members[kv[w0]] BY <2>2, <1>0 DEF Inv, AdvShape, TypeOK
    <2>4. \A x \in Vers : fr'[x] = IF x = kv[w0] THEN fr[x] \cup {w0} ELSE fr[x]
        BY <2>2, <1>0 DEF TypeOK
    <2>. QED BY <2>2, <2>3, <2>4 DEF Aux
<1>3. CASE \E m \in Honest, v \in Vers : \E E : StandbyCore(m, v, E)
    <2>0. PICK m0 \in Honest, v0 \in Vers : \E E : StandbyCore(m0, v0, E) BY <1>3
    <2>1. PICK E : StandbyCore(m0, v0, E) BY <2>0
    <2>2. /\ m0 \in Committee[v0] /\ m0 \notin sa[v0]
          /\ mir' = [mir EXCEPT ![v0][m0] = [s \in Sigils |-> mir[v0][m0][s] \cup E[s]]]
          /\ sa'  = [sa  EXCEPT ![v0] = @ \cup {m0}]
          /\ UNCHANGED fr
        BY <2>1 DEF StandbyCore
    <2>3. \A x \in Vers : sa'[x] = IF x = v0 THEN sa[x] \cup {m0} ELSE sa[x]
        BY <2>2, <1>0 DEF TypeOK
    <2>4. \A x \in Vers, m \in Honest, s \in Sigils :
              mir'[x][m][s] = IF x = v0 /\ m = m0 THEN mir[x][m][s] \cup E[s] ELSE mir[x][m][s]
        BY <2>2, <1>0 DEF TypeOK
    <2>5. \A x \in Vers : \A m \in sa'[x] : m \in Committee[x]
        <3> SUFFICES ASSUME NEW x \in Vers, NEW m \in sa'[x] PROVE m \in Committee[x] OBVIOUS
        <3>1. m \in sa[x] \/ (x = v0 /\ m = m0) BY <2>3
        <3>. QED BY <3>1, <2>2 DEF Aux
    <2>6. \A x \in Vers, m \in Honest : m \notin sa'[x] => \A s \in Sigils : mir'[x][m][s] = {}
        <3> SUFFICES ASSUME NEW x \in Vers, NEW m \in Honest, m \notin sa'[x], NEW s \in Sigils
                     PROVE  mir'[x][m][s] = {}
            OBVIOUS
        <3>1. ~(x = v0 /\ m = m0) BY <2>3
        <3>2. mir'[x][m][s] = mir[x][m][s] BY <2>4, <3>1
        <3>3. m \notin sa[x] BY <2>3
        <3>. QED BY <3>2, <3>3 DEF Aux
    <2>. QED BY <2>2, <2>5, <2>6 DEF Aux
<1>4. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
    <2>1. PICK m0 \in Honest, v0 \in Vers, s0 \in Sigils, b0 \in Nat \X Tids : MirrorL2(m0, v0, s0, b0) BY <1>4
    <2>2. /\ m0 \in sa[v0]
          /\ mir' = [mir EXCEPT ![v0][m0][s0] = @ \cup {b0}]
          /\ UNCHANGED <<fr, sa>>
        BY <2>1 DEF MirrorL2, MirrorGate, MirrorL, MirrorAck
    <2>3. \A x \in Vers, m \in Honest, s \in Sigils :
              mir'[x][m][s] = IF x = v0 /\ m = m0 /\ s = s0 THEN mir[x][m][s] \cup {b0} ELSE mir[x][m][s]
        BY <2>2, <1>0 DEF TypeOK
    <2>. QED BY <2>2, <2>3 DEF Aux
<1>. QED BY <1>cls, <1>1, <1>2, <1>3, <1>4

THEOREM Late2Aux == LSpec2 => []Aux
<1>1. Inv /\ Aux /\ [LNext2]_lvars2 => Aux' BY AuxStep
<1>2. LSpec2 => []Inv BY Late2Inv, PTL
<1>. QED BY <1>1, <1>2, AuxInit, PTL DEF LSpec2

LEMMA MembersHaveHonest ==
    ASSUME NEW v \in Vers
    PROVE  \E w \in Members[v] : w \in Honest
<1> DEFINE M == Members[v]
           n == Cardinality(M)
           f == (n - 1) \div 3
<1>mf. IsFiniteSet(M) BY MembersFinite
<1>ne. M # {} BY MembersNonempty
<1>n1. n \in Nat /\ n >= 1 BY <1>mf, <1>ne, FS_EmptySet, FS_CardinalityType
<1>ff. f \in Nat BY <1>n1
<1>fb. Quorum[v] = n - f BY VersionsFaultBounded DEF FaultBounded, Faults
<1>q. Cardinality(M) >= Quorum[v] BY <1>fb, <1>n1, <1>ff, SMT
<1>. QED BY <1>q, QuorumHasHonest

LEMMA NewRecBind ==
    ASSUME NEW EB \in SUBSET (Nat \X Tids), NEW ED, NEW ES, NEW O, NEW ng
    PROVE  LET r == NewRec(EB, ED, ES, O, ng) IN
           /\ r.t \in Tids => <<r.g, r.t>> \in EB
           /\ r.t = Contested => r.c \subseteq EB
<1> DEFINE A == Alive(EB, ED)
           r == NewRec(EB, ED, ES, O, ng)
<1>as. A \subseteq EB BY DEF Alive
<1>1. CASE HasLone(EB, ED, ES, O)
    <2> DEFINE b0 == TheLone(EB, ED, ES, O)
    <2>1. b0 \in EB BY <1>1 DEF HasLone, TheLone
    <2>2. r = [g |-> b0[1], t |-> b0[2], c |-> {},
               a |-> \E o \in O : o[1] = b0[1] /\ o[2] # b0[2]]
        BY <1>1 DEF NewRec
    <2>3. b0 \in Nat \X Tids /\ b0 = <<b0[1], b0[2]>> BY <2>1
    <2>4. r.t \in Tids => <<r.g, r.t>> \in EB BY <2>1, <2>2, <2>3
    <2>5. r.t = Contested => r.c \subseteq EB BY <2>2, <2>3, ContestedFresh
    <2>. QED BY <2>4, <2>5
<1>2. CASE ~HasLone(EB, ED, ES, O) /\ A # {}
    <2>1. r = [g |-> ng, t |-> Contested, c |-> A, a |-> FALSE] BY <1>2 DEF NewRec
    <2>. QED BY <2>1, <1>as, ContestedFresh
<1>3. CASE ~HasLone(EB, ED, ES, O) /\ A = {}
    <2>1. r = [g |-> ng, t |-> NoTid, c |-> {}, a |-> FALSE] BY <1>3 DEF NewRec
    <2>. QED BY <2>1, TidsNoTid, ContestedFresh
<1>. QED BY <1>1, <1>2, <1>3

-----------------------------------------------------------------------------
(* PART 3: what a released pledge leaves behind, version after version.     *)
(* PR(t, s, v): the pledge of (s, t) was released in version v; b = <<g, t>>. *)
(*   P0  every honest member of v ran v;                                    *)
(*   P1  no honest key voted for it in a version from v on;                 *)
(*   P2  no honest key from v on holds it (bound, candidate, logged);        *)
(*   P3  nothing an honest key adopted for a version from v on contains it;  *)
(*   P4  no snapshot of a version from v on contains it;                     *)
(*   P5  no mirror log of a version from v on contains it.                   *)
PR(t, s, v) ==
    /\ \A w \in Members[v] \cap Honest : v \in adv[w]
    /\ \A x \in Vers, w \in Honest : x >= v => ~HV(x, w, s, GenOf(t, s), t)
    /\ \A w \in Honest : (act[w] /\ kv[w] >= v) =>
          /\ ~(bnd[w][s] = t /\ gen[w][s] = GenOf(t, s))
          /\ ~(bnd[w][s] = Contested /\ <<GenOf(t, s), t>> \in cand[w][s])
          /\ <<GenOf(t, s), t>> \notin lg[w][s]
    /\ \A x \in Vers, w \in Honest : (x >= v /\ x \in adv[w]) => <<GenOf(t, s), t>> \notin hev[x][w][s]
    /\ \A x \in Vers : \A h \in fr[x] : x >= v => <<GenOf(t, s), t>> \notin sb[x][h][s]
    /\ \A x \in Vers : \A m \in sa[x] : x >= v => <<GenOf(t, s), t>> \notin mir[x][m][s]

RI2 ==
    /\ \A r \in rd : DeathProof(r[1])
    /\ \A r \in released \ rd : PR(r[1], r[2], r[3])

Ctx(t, s, v) ==
    /\ t \in Tids /\ s \in Sigils /\ v \in Vers
    /\ s \in SigilsOf(t) /\ t \notin live /\ RelOK(t, s, v)
    /\ PR(t, s, v)

LEMMA CtxOf ==
    ASSUME RI, RI2, NEW r \in released \ rd
    PROVE  Ctx(r[1], r[2], r[3])
<1>1. r \in released OBVIOUS
<1>2. r \in Tids \X Sigils \X Vers BY <1>1 DEF RI
<1>3. r[1] \notin live /\ r[2] \in SigilsOf(r[1]) /\ RelOK(r[1], r[2], r[3]) BY <1>1 DEF RI
<1>4. PR(r[1], r[2], r[3]) BY DEF RI2
<1>. QED BY <1>2, <1>3, <1>4 DEF Ctx

(* No version seals a released transition, whenever PR holds.               *)
LEMMA NoSeal ==
    ASSUME Inv, NEW t \in Tids, NEW s \in Sigils, NEW v \in Vers, s \in SigilsOf(t), PR(t, s, v)
    PROVE  \A u \in Vers : ~SealedIn(u, s, GenOf(t, s), t)
<1> SUFFICES ASSUME NEW u \in Vers, SealedIn(u, s, GenOf(t, s), t) PROVE FALSE OBVIOUS
<1> DEFINE g == GenOf(t, s)
           A == Voters(u, s, g, t)
<1>1. g \in Nat BY GenOfSpec
<1>2. A \subseteq Members[u] /\ Cardinality(A) >= Quorum[u]
    BY DEF Voters, VotersV, SealedIn, SealedInV
<1>3. u \in Nat /\ v \in Nat BY VersType
<1>4. CASE u >= v
    <2>1. PICK x \in A : x \in Honest BY <1>2, QuorumHasHonest
    <2>2. HV(u, x, s, g, t) BY <2>1 DEF Voters, VotersV, HV
    <2>. QED BY <2>1, <2>2, <1>4 DEF PR
<1>5. CASE u < v
    <2>1. PICK w \in Members[v] : w \in Honest BY MembersHaveHonest
    <2>2. v \in adv[w] BY <2>1 DEF PR
    <2>3. PICK h \in A : /\ h \in Honest
                         /\ \A s2 \in Sigils, g2 \in Nat, u2 \in Tids :
                                HV(u, h, s2, g2, u2) => <<g2, u2>> \in hev[v][w][s2]
        BY <1>2, <1>5, <2>1, <2>2, InheritVote
    <2>4. HV(u, h, s, g, t) BY <2>3 DEF Voters, VotersV, HV
    <2>5. <<g, t>> \in hev[v][w][s] BY <2>3, <2>4, <1>1
    <2>6. v >= v BY <1>3
    <2>. QED BY <2>1, <2>2, <2>5, <2>6 DEF PR
<1>. QED BY <1>3, <1>4, <1>5

(* A version whose members never froze or fenced has no successor, and no  *)
(* committee entered standby for a later version.                           *)
LEMMA NotCovered ==
    ASSUME Inv, NEW v \in Vers, fr[v] = {}, fz[v] = {}, NEW E
    PROVE  ~Covers(E, v)
<1> SUFFICES ASSUME Covers(E, v) PROVE FALSE BY DEF Covers
<1>1. CASE FrozeIntoV(E, v, fr, sb)
    <2>1. PICK F \in SUBSET Members[v] :
              Cardinality(F) >= Quorum[v] /\ F \cap Honest \subseteq fr[v]
        BY <1>1 DEF FrozeIntoV
    <2>2. PICK w \in F : w \in Honest BY <2>1, QuorumHasHonest
    <2>. QED BY <2>1, <2>2
<1>2. CASE FencedIntoV(E, v, fz, mir)
    <2>1. PICK T \in SUBSET Committee[v] :
              HasSucc(v) /\ Cardinality(T) >= KQuorum[v] /\ T \cap Honest \subseteq fz[v]
        BY <1>2 DEF FencedIntoV
    <2>2. PICK m \in T : m \in Honest BY <2>1, KQuorumHasHonest
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2 DEF Covers, CoversV

LEMMA NoAdvAbove ==
    ASSUME Inv, NEW v \in Vers, fr[v] = {}, fz[v] = {},
           NEW w \in Honest, NEW x \in adv[w], x > v
    PROVE  FALSE
<1>1. x \in Vers BY DEF Inv, TypeOK
<1>2. Covers(hev[x][w], v) BY <1>1 DEF Inv, Lineage
<1>. QED BY <1>2, NotCovered

LEMMA NoSaAbove ==
    ASSUME Inv, NEW v \in Vers, fr[v] = {}, fz[v] = {},
           NEW x \in Vers, NEW m \in sa[x], x > v
    PROVE  FALSE
<1>1. m \in Honest BY DEF Inv, TypeOK
<1>2. Covers(mir[x][m], v) BY <1>1 DEF Inv, StandbyLin
<1>. QED BY <1>2, NotCovered

(* The release itself establishes PR.                                       *)
LEMMA ReleasePR ==
    ASSUME Inv, Aux, NEW t \in Tids, NEW s \in Sigils, NEW v \in Vers,
           Unpledge(t, s, v), ~DeathProof(t)
    PROVE  PR(t, s, v)
<1> DEFINE g == GenOf(t, s)
<1>sg. s \in SigilsOf(t) BY DEF Unpledge
<1>g. g \in Nat BY <1>sg, GenOfSpec
<1>t. TypeOK BY DEF Inv
<1>G1. \A w \in Members[v] \cap Honest :
          act[w] /\ kv[w] = v /\ ~frz[w] /\ ~Holds(w, s, g, t)
    BY DEF Unpledge
<1>G2. fz[v] = {} BY DEF Unpledge
<1>G3. \A m \in Committee[v] \cap Honest : <<g, t>> \notin mir[v][m][s] BY DEF Unpledge
<1>fr. fr[v] = {}
    <2> SUFFICES ASSUME NEW h \in fr[v] PROVE FALSE OBVIOUS
    <2>1. h \in Honest BY <1>t DEF TypeOK
    <2>2. h \in Members[v] BY DEF Aux
    <2>3. act[h] /\ kv[h] = v /\ ~frz[h] BY <2>1, <2>2, <1>G1
    <2>. QED BY <2>1, <2>3 DEF Inv, FrozenStays
<1>noadv. \A w \in Honest : \A x \in adv[w] : x <= v
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in adv[w], ~(x <= v) PROVE FALSE OBVIOUS
    <2>1. x \in Nat /\ v \in Nat BY <1>t, VersType DEF TypeOK
    <2>. QED BY <2>1, <1>fr, <1>G2, NoAdvAbove
<1>kv. \A w \in Honest : (act[w] /\ kv[w] >= v) => (kv[w] = v /\ w \in Members[v])
    <2> SUFFICES ASSUME NEW w \in Honest, act[w], kv[w] >= v PROVE kv[w] = v /\ w \in Members[v] OBVIOUS
    <2>1. kv[w] \in adv[w] /\ w \in Members[kv[w]] BY DEF Inv, AdvShape
    <2>2. kv[w] <= v BY <2>1, <1>noadv
    <2>3. kv[w] \in Nat /\ v \in Nat BY <1>t, VersType DEF TypeOK
    <2>. QED BY <2>1, <2>2, <2>3
<1>lg. \A w \in Honest : (act[w] /\ kv[w] >= v) => <<g, t>> \notin lg[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act[w], kv[w] >= v, <<g, t>> \in lg[w][s] PROVE FALSE OBVIOUS
    <2>1. w \in Members[v] \cap Honest BY <1>kv
    <2>2. ~Holds(w, s, g, t) BY <2>1, <1>G1
    <2>3. \/ DeathProof(t) /\ g < gen[w][s]
          \/ g = gen[w][s] /\ bnd[w][s] = t
          \/ bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s] /\ g <= gen[w][s]
          \/ /\ g = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(t)
             /\ NSealed(s, gen[w][s], bnd[w][s])
        BY <1>sg DEF Inv, LogOK
    <2>. QED BY <2>2, <2>3 DEF Holds
<1>p0. \A w \in Members[v] \cap Honest : v \in adv[w]
    <2> SUFFICES ASSUME NEW w \in Members[v] \cap Honest PROVE v \in adv[w] OBVIOUS
    <2>1. act[w] /\ kv[w] = v BY <1>G1
    <2>. QED BY <2>1 DEF Inv, AdvShape
<1>p1. \A x \in Vers, w \in Honest : x >= v => ~HV(x, w, s, g, t)
    <2> SUFFICES ASSUME NEW x \in Vers, NEW w \in Honest, x >= v, HV(x, w, s, g, t) PROVE FALSE OBVIOUS
    <2>1. x \in adv[w] /\ w \in Members[x] BY VoteFields DEF Inv, VotesShape, HV
    <2>2. x <= v BY <2>1, <1>noadv
    <2>3. x \in Nat /\ v \in Nat BY VersType
    <2>4. x = v BY <2>2, <2>3
    <2>5. w \in Members[v] \cap Honest BY <2>1, <2>4
    <2>. QED BY <2>5, <2>4, <1>G1 DEF Holds
<1>p2. \A w \in Honest : (act[w] /\ kv[w] >= v) =>
          /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
          /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
          /\ <<g, t>> \notin lg[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act[w], kv[w] >= v
                 PROVE  /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
                        /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
                        /\ <<g, t>> \notin lg[w][s]
        OBVIOUS
    <2>1. w \in Members[v] \cap Honest BY <1>kv
    <2>2. ~Holds(w, s, g, t) BY <2>1, <1>G1
    <2>. QED BY <2>2, <1>lg DEF Holds
<1>p3. \A x \in Vers, w \in Honest : (x >= v /\ x \in adv[w]) => <<g, t>> \notin hev[x][w][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW w \in Honest, x >= v, x \in adv[w]
                 PROVE  <<g, t>> \notin hev[x][w][s]
        OBVIOUS
    <2>1. act[w] /\ x <= kv[w] /\ kv[w] \in adv[w] BY <1>t DEF Inv, AdvShape
    <2>2. x <= v BY <1>noadv
    <2>3. x \in Nat /\ v \in Nat /\ kv[w] \in Nat BY <1>t, VersType DEF TypeOK
    <2>4. kv[w] >= v BY <2>1, <2>3
    <2>5. kv[w] = v /\ x = v BY <1>kv, <2>1, <2>2, <2>3, <2>4
    <2>6. hev[kv[w]][w][s] \subseteq lg[w][s] BY <2>1 DEF Inv, EvLogged
    <2>. QED BY <2>1, <2>4, <2>5, <2>6, <1>lg
<1>p4. \A x \in Vers : \A h \in fr[x] : x >= v => <<g, t>> \notin sb[x][h][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW h \in fr[x], x >= v PROVE <<g, t>> \notin sb[x][h][s] OBVIOUS
    <2>1. h \in Honest BY <1>t DEF TypeOK
    <2>2. x \in adv[h] BY <2>1 DEF Inv, FrozenAdv
    <2>3. x <= v BY <2>1, <2>2, <1>noadv
    <2>4. x \in Nat /\ v \in Nat BY VersType
    <2>. QED BY <2>3, <2>4, <1>fr
<1>p5. \A x \in Vers : \A m \in sa[x] : x >= v => <<g, t>> \notin mir[x][m][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW m \in sa[x], x >= v PROVE <<g, t>> \notin mir[x][m][s] OBVIOUS
    <2>1. m \in Honest BY <1>t DEF TypeOK
    <2>2. x \in Nat /\ v \in Nat BY VersType
    <2>3. CASE x > v BY <2>3, <1>fr, <1>G2, NoSaAbove
    <2>4. CASE x = v
        <3>1. m \in Committee[v] BY <2>4 DEF Aux
        <3>. QED BY <3>1, <2>1, <2>4, <1>G3
    <2>. QED BY <2>2, <2>3, <2>4
<1>. QED BY <1>p0, <1>p1, <1>p2, <1>p3, <1>p4, <1>p5 DEF PR

-----------------------------------------------------------------------------
(* The steps, one lemma each: PR survives.                                  *)

LEMMA PRSpend ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW s0 \in Sigils, NEW t0 \in Tids,
           SpendL(w0, s0, t0) \/ LateSpend(w0, s0, t0)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
           g0 == GenOf(t0, s0)
           nv == Vote(kv[w0], w0, s0, g0, t0)
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ s \in SigilsOf(t) /\ t \notin live /\ PR(t, s, v)
    BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. Spend(w0, s0, t0) BY DEF SpendL, LateSpend
<1>2. /\ act[w0] /\ s0 \in SigilsOf(t0)
      /\ \/ g0 >= gen[w0][s0] /\ bnd[w0][s0] = NoTid
         \/ g0 = gen[w0][s0] /\ bnd[w0][s0] = t0 /\ ~abst[w0][s0]
      /\ gen' = [gen EXCEPT ![w0][s0] = g0]
      /\ bnd' = [bnd EXCEPT ![w0][s0] = t0]
      /\ lg'  = [lg  EXCEPT ![w0][s0] = @ \cup {<<g0, t0>>}]
      /\ votes' = votes \cup {nv}
      /\ UNCHANGED <<act, kv, adv, frz, cand, abst, ld, fr, sb, sd, hev, mir, fz, sa>>
    BY <1>1 DEF Spend
<1>3. g \in Nat /\ g0 \in Nat BY <1>c, <1>2, GenOfSpec
<1>4. ASSUME kv[w0] >= v, t0 = t, s0 = s PROVE FALSE
    <2>1. kv[w0] \in Vers BY <1>0 DEF TypeOK
    <2>2. CASE SpendL(w0, s0, t0)
        <3>1. bnd[w0][s0] = t0 \/ t0 \in live BY <2>2 DEF SpendL
        <3>2. bnd[w0][s] = t BY <3>1, <1>4, <1>c
        <3>3. t # NoTid BY <1>c, TidsNoTid
        <3>4. gen[w0][s] = g BY <3>2, <3>3, <1>2, <1>4
        <3>. QED BY <3>2, <3>4, <1>4, <1>2, <1>c DEF Ctx, PR
    <2>3. CASE LateSpend(w0, s0, t0)
        <3>1. SealedIn(kv[w0], s0, g0, t0) BY <2>3 DEF LateSpend
        <3>2. ~SealedIn(kv[w0], s, g, t) BY <1>c, <2>1, NoSeal
        <3>. QED BY <3>1, <3>2, <1>4
    <2>. QED BY <2>2, <2>3
<1>5. \A x \in Vers, w \in Honest : x >= v => ~HV(x, w, s, g, t)'
    <2> SUFFICES ASSUME NEW x \in Vers, NEW w \in Honest, x >= v, HV(x, w, s, g, t)' PROVE FALSE OBVIOUS
    <2>1. Vote(x, w, s, g, t) \in votes \/ Vote(x, w, s, g, t) = nv BY <1>2 DEF HV
    <2>2. CASE Vote(x, w, s, g, t) \in votes BY <2>2, <1>c DEF PR, HV
    <2>3. CASE Vote(x, w, s, g, t) = nv
        <3>1. x = kv[w0] /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0 BY <2>3, VoteEq
        <3>. QED BY <3>1, <1>4
    <2>. QED BY <2>1, <2>2, <2>3
<1>6. \A w \in Honest : (act'[w] /\ kv'[w] >= v) =>
          /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
          /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
          /\ <<g, t>> \notin lg'[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], kv'[w] >= v
                 PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                        /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
                        /\ <<g, t>> \notin lg'[w][s]
        OBVIOUS
    <2>1. act[w] /\ kv[w] >= v BY <1>2
    <2>2. CASE w = w0 /\ s0 = s
        <3>1. t0 # t BY <2>1, <2>2, <1>4
        <3>2. bnd'[w][s] = t0 /\ gen'[w][s] = g0 /\ lg'[w][s] = lg[w][s] \cup {<<g0, t0>>}
            BY <2>2, <1>2, <1>0, <1>c DEF TypeOK
        <3>3. cand'[w][s] = cand[w][s] BY <1>2
        <3>4. t0 # Contested BY ContestedFresh
        <3>5. <<g, t>> \notin lg[w][s] BY <2>1, <1>c DEF PR
        <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5
    <2>3. CASE ~(w = w0 /\ s0 = s)
        <3>1. bnd'[w][s] = bnd[w][s] /\ gen'[w][s] = gen[w][s] /\ lg'[w][s] = lg[w][s]
            BY <2>3, <1>2, <1>0, <1>c DEF TypeOK
        <3>2. /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
              /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
              /\ <<g, t>> \notin lg[w][s]
            BY <2>1, <1>c DEF PR
        <3>3. cand'[w][s] = cand[w][s] BY <1>2
        <3>. QED BY <3>1, <3>2, <3>3
    <2>. QED BY <2>2, <2>3
<1>. QED BY <1>5, <1>6, <1>2, <1>c DEF PR, HV

LEMMA PRRelease ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW s0 \in Sigils, Release(w0, s0)
    PROVE  PR(t, s, v)'
<1>c. t \in Tids /\ s \in Sigils /\ PR(t, s, v) BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ bnd' = [bnd EXCEPT ![w0][s0] = NoTid]
      /\ UNCHANGED <<votes, act, kv, adv, cand, lg, fr, sb, hev, mir, sa>>
    BY DEF Release
<1>2. \A w \in Honest : (act'[w] /\ kv'[w] >= v) =>
          /\ ~(bnd'[w][s] = t /\ gen'[w][s] = GenOf(t, s))
          /\ ~(bnd'[w][s] = Contested /\ <<GenOf(t, s), t>> \in cand'[w][s])
          /\ <<GenOf(t, s), t>> \notin lg'[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], kv'[w] >= v
                 PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = GenOf(t, s))
                        /\ ~(bnd'[w][s] = Contested /\ <<GenOf(t, s), t>> \in cand'[w][s])
                        /\ <<GenOf(t, s), t>> \notin lg'[w][s]
        OBVIOUS
    <2>1. CASE w = w0 /\ s = s0
        <3>1. bnd'[w][s] = NoTid BY <2>1, <1>1, <1>0, <1>c DEF TypeOK
        <3>. QED BY <3>1, <1>c, <1>1, TidsNoTid, ContestedFresh DEF PR
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. bnd'[w][s] = bnd[w][s] BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. gen'[w][s] = gen[w][s] BY <2>2, <1>0, <1>c DEF Release, TypeOK
        <3>. QED BY <3>1, <3>2, <1>1, <1>c DEF PR
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, <1>c DEF PR, HV

LEMMA PRReleaseCand ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW s0 \in Sigils, NEW c \in Nat \X Tids, NEW ng \in Nat,
           ReleaseCand(w0, s0, c, ng)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
<1>c. t \in Tids /\ s \in Sigils /\ PR(t, s, v) BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ bnd[w0][s0] = Contested
      /\ cand' = [cand EXCEPT ![w0][s0] = @ \ {c}]
      /\ bnd' = [bnd EXCEPT ![w0][s0] = IF cand[w0][s0] \ {c} = {} THEN NoTid ELSE Contested]
      /\ UNCHANGED <<votes, act, kv, adv, frz, abst, lg, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF ReleaseCand
<1>2. \A w \in Honest : (act'[w] /\ kv'[w] >= v) =>
          /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
          /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
          /\ <<g, t>> \notin lg'[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], kv'[w] >= v
                 PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                        /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
                        /\ <<g, t>> \notin lg'[w][s]
        OBVIOUS
    <2>0. /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
          /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
          /\ <<g, t>> \notin lg[w][s]
        BY <1>1, <1>c DEF PR
    <2>1. CASE w = w0 /\ s = s0
        <3>1. bnd'[w][s] \in {NoTid, Contested} BY <2>1, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. cand'[w][s] = cand[w][s] \ {c} BY <2>1, <1>1, <1>0, <1>c DEF TypeOK
        <3>3. <<g, t>> \notin cand[w][s] BY <2>0, <2>1, <1>1
        <3>. QED BY <3>1, <3>2, <3>3, <1>c, <1>1, <2>0, TidsNoTid, ContestedFresh
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s] BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. gen'[w][s] = gen[w][s] BY <2>2, <1>0, <1>c DEF ReleaseCand, TypeOK
        <3>. QED BY <3>1, <3>2, <2>0, <1>1
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, <1>c DEF PR, HV

LEMMA PRResolve ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW s0 \in Sigils, NEW b0 \in Nat \X Tids,
           ResolveContested(w0, s0, b0) \/ LoneSurvivor(w0, s0, b0)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
<1>c. t \in Tids /\ s \in Sigils /\ PR(t, s, v) BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ bnd[w0][s0] = Contested /\ b0 \in cand[w0][s0]
      /\ gen' = [gen EXCEPT ![w0][s0] = b0[1]]
      /\ bnd' = [bnd EXCEPT ![w0][s0] = b0[2]]
      /\ cand' = [cand EXCEPT ![w0][s0] = {}]
      /\ UNCHANGED <<votes, act, kv, adv, frz, lg, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF ResolveContested, LoneSurvivor
<1>2. \A w \in Honest : (act'[w] /\ kv'[w] >= v) =>
          /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
          /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
          /\ <<g, t>> \notin lg'[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], kv'[w] >= v
                 PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                        /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
                        /\ <<g, t>> \notin lg'[w][s]
        OBVIOUS
    <2>0. /\ ~(bnd[w][s] = t /\ gen[w][s] = g)
          /\ ~(bnd[w][s] = Contested /\ <<g, t>> \in cand[w][s])
          /\ <<g, t>> \notin lg[w][s]
        BY <1>1, <1>c DEF PR
    <2>1. CASE w = w0 /\ s = s0
        <3>1. bnd'[w][s] = b0[2] /\ gen'[w][s] = b0[1] /\ cand'[w][s] = {}
            BY <2>1, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. b0 # <<g, t>> BY <2>0, <2>1, <1>1
        <3>3. b0 = <<b0[1], b0[2]>> /\ b0[2] \in Tids BY <1>1
        <3>4. b0[2] # Contested BY <3>3, ContestedFresh
        <3>. QED BY <3>1, <3>2, <3>3, <3>4, <2>0, <1>1
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s] /\ gen'[w][s] = gen[w][s]
            BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>. QED BY <3>1, <2>0, <1>1
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, <1>c DEF PR, HV

LEMMA PRFreeze ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, Freeze(w0)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ PR(t, s, v) BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ act[w0]
      /\ fr' = [fr EXCEPT ![kv[w0]] = @ \cup {w0}]
      /\ sb' = [sb EXCEPT ![kv[w0]][w0] = lg[w0]]
      /\ UNCHANGED <<votes, act, kv, adv, gen, bnd, cand, lg, hev, mir, sa>>
    BY DEF Freeze
<1>k. kv[w0] \in Vers BY <1>0 DEF TypeOK
<1>2. \A x \in Vers : \A h \in fr'[x] : x >= v => <<g, t>> \notin sb'[x][h][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW h \in fr'[x], x >= v
                 PROVE  <<g, t>> \notin sb'[x][h][s]
        OBVIOUS
    <2>1. h \in Honest BY <1>0, <1>1, <1>k DEF TypeOK
    <2>2. CASE x = kv[w0] /\ h = w0
        <3>1. sb'[x][h][s] = lg[w0][s] BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>. QED BY <3>1, <2>2, <1>1, <1>c DEF PR
    <2>3. CASE ~(x = kv[w0] /\ h = w0)
        <3>1. h \in fr[x] BY <2>3, <1>1, <1>0, <1>k DEF TypeOK
        <3>2. sb'[x][h][s] = sb[x][h][s] BY <2>3, <1>1, <1>0, <2>1, <1>c DEF TypeOK
        <3>. QED BY <3>1, <3>2, <1>c DEF PR
    <2>. QED BY <2>2, <2>3
<1>3. \A x \in Vers : \A h \in fr[x] : x >= v => <<g, t>> \notin sb[x][h][s] BY <1>c DEF PR
<1>. QED BY <1>1, <1>2, <1>c DEF PR, HV

LEMMA PRAdoptCore ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW v1 \in Vers, NEW EB, NEW ED, NEW XS, NEW NG,
           EB \in [Sigils -> SUBSET (Nat \X Tids)],
           AdoptCore(w0, v1, EB, ED, XS, NG),
           v1 > v => <<GenOf(t, s), t>> \notin EB[s]
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
           NR(s2) == NewRec(EB[s2], ED[s2], XS[s2], Own(w0, s2), NG[s2])
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ RelOK(t, s, v) /\ PR(t, s, v) BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ w0 \in Members[v1]
      /\ act[w0] => kv[w0] < v1
      /\ gen'  = [gen  EXCEPT ![w0] = [s2 \in Sigils |-> NR(s2).g]]
      /\ bnd'  = [bnd  EXCEPT ![w0] = [s2 \in Sigils |-> NR(s2).t]]
      /\ cand' = [cand EXCEPT ![w0] = [s2 \in Sigils |-> NR(s2).c]]
      /\ lg'   = [lg   EXCEPT ![w0] = EB]
      /\ hev'  = [hev  EXCEPT ![v1][w0] = EB]
      /\ act'  = [act  EXCEPT ![w0] = TRUE]
      /\ kv'   = [kv   EXCEPT ![w0] = v1]
      /\ adv'  = [adv  EXCEPT ![w0] = @ \cup {v1}]
      /\ UNCHANGED <<votes, fr, sb, sd, mir, fz, sa>>
    BY DEF AdoptCore
<1>n. v1 \in Nat /\ v \in Nat /\ kv[w0] \in Nat BY VersType, <1>0, <1>c DEF TypeOK
<1>ne. v1 # v
    <2> SUFFICES ASSUME v1 = v PROVE FALSE OBVIOUS
    <2>1. w0 \in Members[v] \cap Honest BY <1>1
    <2>2. act[w0] /\ kv[w0] >= v BY <2>1, <1>c DEF RelOK
    <2>. QED BY <2>2, <1>1, <1>n
<1>p. v1 > v => /\ <<g, t>> \notin EB[s]
                /\ ~(NR(s).t = t /\ NR(s).g = g)
                /\ ~(NR(s).t = Contested /\ <<g, t>> \in NR(s).c)
    <2> SUFFICES ASSUME v1 > v
                 PROVE  /\ <<g, t>> \notin EB[s]
                        /\ ~(NR(s).t = t /\ NR(s).g = g)
                        /\ ~(NR(s).t = Contested /\ <<g, t>> \in NR(s).c)
        OBVIOUS
    <2>1. <<g, t>> \notin EB[s] OBVIOUS
    <2>2. NR(s).t \in Tids => <<NR(s).g, NR(s).t>> \in EB[s] BY <1>c, NewRecBind
    <2>3. NR(s).t = Contested => NR(s).c \subseteq EB[s] BY <1>c, NewRecBind
    <2>. QED BY <2>1, <2>2, <2>3, <1>c
<1>p0. \A w \in Members[v] \cap Honest : v \in adv'[w]
    <2> SUFFICES ASSUME NEW w \in Members[v] \cap Honest PROVE v \in adv'[w] OBVIOUS
    <2>1. v \in adv[w] BY <1>c DEF PR
    <2>. QED BY <2>1, <1>1, <1>0 DEF TypeOK
<1>p1. \A x \in Vers, w \in Honest : x >= v => ~HV(x, w, s, g, t)'
    BY <1>1, <1>c DEF PR, HV
<1>p2. \A w \in Honest : (act'[w] /\ kv'[w] >= v) =>
          /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
          /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
          /\ <<g, t>> \notin lg'[w][s]
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], kv'[w] >= v
                 PROVE  /\ ~(bnd'[w][s] = t /\ gen'[w][s] = g)
                        /\ ~(bnd'[w][s] = Contested /\ <<g, t>> \in cand'[w][s])
                        /\ <<g, t>> \notin lg'[w][s]
        OBVIOUS
    <2>1. CASE w = w0
        <3>1. kv'[w] = v1 /\ bnd'[w][s] = NR(s).t /\ gen'[w][s] = NR(s).g
              /\ cand'[w][s] = NR(s).c /\ lg'[w][s] = EB[s]
            BY <2>1, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. v1 > v BY <3>1, <1>ne, <1>n
        <3>. QED BY <3>1, <3>2, <1>p
    <2>2. CASE w # w0
        <3>1. act'[w] = act[w] /\ kv'[w] = kv[w] /\ bnd'[w] = bnd[w] /\ gen'[w] = gen[w]
              /\ cand'[w] = cand[w] /\ lg'[w] = lg[w]
            BY <2>2, <1>1, <1>0 DEF TypeOK
        <3>. QED BY <3>1, <1>c DEF PR
    <2>. QED BY <2>1, <2>2
<1>p3. \A x \in Vers, w \in Honest : (x >= v /\ x \in adv'[w]) => <<g, t>> \notin hev'[x][w][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW w \in Honest, x >= v, x \in adv'[w]
                 PROVE  <<g, t>> \notin hev'[x][w][s]
        OBVIOUS
    <2>1. CASE x = v1 /\ w = w0
        <3>1. hev'[x][w][s] = EB[s] BY <2>1, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. v1 > v BY <2>1, <1>ne, <1>n
        <3>. QED BY <3>1, <3>2
    <2>2. CASE ~(x = v1 /\ w = w0)
        <3>1. hev'[x][w][s] = hev[x][w][s] BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. x \in adv[w]
            <4>1. adv'[w] = IF w = w0 THEN adv[w] \cup {v1} ELSE adv[w] BY <1>1, <1>0 DEF TypeOK
            <4>. QED BY <4>1, <2>2
        <3>. QED BY <3>1, <3>2, <1>c DEF PR
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>p0, <1>p1, <1>p2, <1>p3, <1>1, <1>c DEF PR

LEMMA PureB ==
    ASSUME NEW x \in Vers, NEW F, NEW XB, NEW s, NEW b,
           b \notin XB[s], \A h \in F \cap Honest : b \notin sb[x][h][s]
    PROVE  b \notin EvB(x, F, XB, s)
<1> SUFFICES ASSUME b \in EvB(x, F, XB, s) PROVE FALSE OBVIOUS
<1>1. b \in UNION { sb[x][h][s] : h \in F \cap Honest } \/ b \in XB[s] BY DEF EvB
<1>2. CASE b \in UNION { sb[x][h][s] : h \in F \cap Honest }
    <2>1. PICK h \in F \cap Honest : b \in sb[x][h][s] BY <1>2
    <2>. QED BY <2>1
<1>. QED BY <1>1, <1>2

LEMMA PureM ==
    ASSUME NEW x \in Vers, NEW T, NEW XB, NEW s, NEW b,
           b \notin XB[s], \A m \in T \cap Honest : b \notin mir[x][m][s]
    PROVE  b \notin EvM(x, T, XB, s)
<1> SUFFICES ASSUME b \in EvM(x, T, XB, s) PROVE FALSE OBVIOUS
<1>1. b \in UNION { mir[x][m][s] : m \in T \cap Honest } \/ b \in XB[s] BY DEF EvM
<1>2. CASE b \in UNION { mir[x][m][s] : m \in T \cap Honest }
    <2>1. PICK m \in T \cap Honest : b \in mir[x][m][s] BY <1>2
    <2>. QED BY <2>1
<1>. QED BY <1>1, <1>2

LEMMA PRAdopt ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW v1 \in Vers, NEW F, NEW XB, NEW XD, NEW XS, NEW NG,
           v1 > v => <<GenOf(t, s), t>> \notin XB[s],
           Adopt(w0, v1, F, XB, XD, XS, NG)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
           EBf == [s2 \in Sigils |-> EvB(v1 - 1, F, XB, s2)]
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ PR(t, s, v) BY DEF Ctx
<1>1. /\ v1 - 1 \in Vers /\ v1 >= 1
      /\ F \subseteq Members[v1 - 1] /\ F \cap Honest \subseteq fr[v1 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ AdoptCore(w0, v1, EBf, [s2 \in Sigils |-> EvD(v1 - 1, F, XD, s2)], XS, NG)
    BY DEF Adopt
<1>2. EBf \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>1, EvBType
<1>n. v1 \in Nat /\ v \in Nat BY VersType, <1>c
<1>3. v1 > v => <<g, t>> \notin EBf[s]
    <2> SUFFICES ASSUME v1 > v PROVE <<g, t>> \notin EBf[s] OBVIOUS
    <2>1. \A h \in F \cap Honest : <<g, t>> \notin sb[v1 - 1][h][s]
        <3> SUFFICES ASSUME NEW h \in F \cap Honest PROVE <<g, t>> \notin sb[v1 - 1][h][s] OBVIOUS
        <3>1. h \in fr[v1 - 1] /\ v1 - 1 >= v BY <1>1, <1>n
        <3>. QED BY <3>1, <1>1, <1>c DEF PR
    <2>2. <<g, t>> \notin EvB(v1 - 1, F, XB, s) BY <2>1, <1>1, PureB
    <2>. QED BY <2>2, <1>c
<1>. QED BY <1>1, <1>2, <1>3, PRAdoptCore

LEMMA PRAdoptS ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW w0 \in Honest, NEW v1 \in Vers, NEW T, NEW XB, NEW XD, NEW XS, NEW NG,
           v1 > v => <<GenOf(t, s), t>> \notin XB[s],
           AdoptS(w0, v1, T, XB, XD, XS, NG)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
           EMf == [s2 \in Sigils |-> EvM(v1 - 1, T, XB, s2)]
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ PR(t, s, v) BY DEF Ctx
<1>1. /\ v1 - 1 \in Vers /\ v1 >= 1
      /\ T \subseteq Committee[v1 - 1] /\ T \cap Honest \subseteq fz[v1 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ AdoptCore(w0, v1, EMf, XD, XS, NG)
    BY DEF AdoptS
<1>2. EMf \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>1, EvMType
<1>n. v1 \in Nat /\ v \in Nat BY VersType, <1>c
<1>3. v1 > v => <<g, t>> \notin EMf[s]
    <2> SUFFICES ASSUME v1 > v PROVE <<g, t>> \notin EMf[s] OBVIOUS
    <2>1. \A m \in T \cap Honest : <<g, t>> \notin mir[v1 - 1][m][s]
        <3> SUFFICES ASSUME NEW m \in T \cap Honest PROVE <<g, t>> \notin mir[v1 - 1][m][s] OBVIOUS
        <3>1. m \in fz[v1 - 1] /\ v1 - 1 >= v BY <1>1, <1>n
        <3>2. m \in sa[v1 - 1] BY <3>1, <1>1 DEF Inv, FenceShape
        <3>. QED BY <3>1, <3>2, <1>1, <1>c DEF PR
    <2>2. <<g, t>> \notin EvM(v1 - 1, T, XB, s) BY <2>1, <1>1, PureM
    <2>. QED BY <2>2, <1>c
<1>. QED BY <1>1, <1>2, <1>3, PRAdoptCore

LEMMA PRMirror ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW m0 \in Honest, NEW v0 \in Vers, NEW s0 \in Sigils, NEW b0 \in Nat \X Tids,
           MirrorL2(m0, v0, s0, b0)
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ s \in SigilsOf(t) /\ t \notin live /\ PR(t, s, v)
    BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ m0 \in sa[v0]
      /\ \/ b0 \in mir[v0][m0][s0] \/ b0[2] \in live \/ SealedIn(v0, s0, b0[1], b0[2])
      /\ mir' = [mir EXCEPT ![v0][m0][s0] = @ \cup {b0}]
      /\ UNCHANGED <<votes, act, kv, adv, gen, bnd, cand, lg, fr, sb, hev, sa>>
    BY DEF MirrorL2, MirrorGate, MirrorL, MirrorAck
<1>2. \A x \in Vers : \A m \in sa'[x] : x >= v => <<g, t>> \notin mir'[x][m][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW m \in sa'[x], x >= v
                 PROVE  <<g, t>> \notin mir'[x][m][s]
        OBVIOUS
    <2>1. m \in Honest /\ m \in sa[x] BY <1>1, <1>0 DEF TypeOK
    <2>2. CASE x = v0 /\ m = m0 /\ s = s0
        <3>1. mir'[x][m][s] = mir[x][m][s] \cup {b0} BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. <<g, t>> \notin mir[x][m][s] BY <2>1, <1>c DEF PR
        <3>3. b0 # <<g, t>>
            <4> SUFFICES ASSUME b0 = <<g, t>> PROVE FALSE OBVIOUS
            <4>1. b0[2] = t /\ b0[1] = g OBVIOUS
            <4>2. ~SealedIn(v0, s0, g, t) BY <2>2, <1>c, NoSeal
            <4>. QED BY <1>1, <2>2, <3>2, <4>1, <4>2, <1>c
        <3>. QED BY <3>1, <3>2, <3>3
    <2>3. CASE ~(x = v0 /\ m = m0 /\ s = s0)
        <3>1. mir'[x][m][s] = mir[x][m][s] BY <2>3, <1>1, <1>0, <1>c, <2>1 DEF TypeOK
        <3>. QED BY <3>1, <2>1, <1>c DEF PR
    <2>. QED BY <2>2, <2>3
<1>. QED BY <1>1, <1>2, <1>c DEF PR, HV

LEMMA PRStandby ==
    ASSUME Inv, Aux, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW m0 \in Honest, NEW v0 \in Vers, NEW E,
           StandbyCore(m0, v0, E),
           E \in [Sigils -> SUBSET (Nat \X Tids)],
           v0 >= v => <<GenOf(t, s), t>> \notin E[s]
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ PR(t, s, v) BY DEF Ctx
<1>0. TypeOK BY DEF Inv
<1>1. /\ m0 \notin sa[v0]
      /\ mir' = [mir EXCEPT ![v0][m0] = [s2 \in Sigils |-> mir[v0][m0][s2] \cup E[s2]]]
      /\ sa'  = [sa  EXCEPT ![v0] = @ \cup {m0}]
      /\ UNCHANGED <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, fz>>
    BY DEF StandbyCore
<1>2. \A x \in Vers : \A m \in sa'[x] : x >= v => <<g, t>> \notin mir'[x][m][s]
    <2> SUFFICES ASSUME NEW x \in Vers, NEW m \in sa'[x], x >= v
                 PROVE  <<g, t>> \notin mir'[x][m][s]
        OBVIOUS
    <2>1. m \in Honest BY <1>1, <1>0 DEF TypeOK
    <2>2. CASE x = v0 /\ m = m0
        <3>1. mir'[x][m][s] = mir[x][m][s] \cup E[s] BY <2>2, <1>1, <1>0, <1>c DEF TypeOK
        <3>2. mir[x][m][s] = {} BY <2>2, <1>1, <1>c DEF Aux
        <3>. QED BY <3>1, <3>2, <2>2
    <2>3. CASE ~(x = v0 /\ m = m0)
        <3>1. mir'[x][m][s] = mir[x][m][s] BY <2>3, <1>1, <1>0, <1>c, <2>1 DEF TypeOK
        <3>2. m \in sa[x]
            <4>1. sa'[x] = IF x = v0 THEN sa[x] \cup {m0} ELSE sa[x] BY <1>1, <1>0 DEF TypeOK
            <4>. QED BY <4>1, <2>3
        <3>. QED BY <3>1, <3>2, <1>c DEF PR
    <2>. QED BY <2>2, <2>3
<1>. QED BY <1>1, <1>2, <1>c DEF PR, HV

LEMMA PRFence ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v), NEW m \in Honest, NEW x \in Vers, Fence(m, x)
    PROVE  PR(t, s, v)'
BY DEF Fence, PR, HV, Ctx

LEMMA PRByz ==
    ASSUME Inv, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW b \in Byz, NEW x \in Vers, NEW s0 \in Sigils, NEW g0 \in Nat, NEW t0 \in Tids,
           ByzVote(b, x, s0, g0, t0)
    PROVE  PR(t, s, v)'
<1>1. votes' = votes \cup {Vote(x, b, s0, g0, t0)}
      /\ UNCHANGED <<act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF ByzVote
<1>2. \A y \in Vers, w \in Honest : HV(y, w, s, GenOf(t, s), t)' => HV(y, w, s, GenOf(t, s), t)
    <2> SUFFICES ASSUME NEW y \in Vers, NEW w \in Honest, HV(y, w, s, GenOf(t, s), t)'
                 PROVE  HV(y, w, s, GenOf(t, s), t)
        OBVIOUS
    <2>1. w # b BY HonestByzDisjoint
    <2>2. Vote(y, w, s, GenOf(t, s), t) # Vote(x, b, s0, g0, t0) BY <2>1, VoteEq
    <2>. QED BY <1>1, <2>2 DEF HV
<1>. QED BY <1>1, <1>2 DEF PR, Ctx

LEMMA PRStandby0 ==
    ASSUME Inv, Aux, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW m0 \in Honest, NEW XB,
           0 >= v => <<GenOf(t, s), t>> \notin XB[s],
           Standby0(m0, XB)
    PROVE  PR(t, s, v)'
<1>1. 0 \in Vers /\ XB \in [Sigils -> SUBSET (Nat \X Tids)] /\ StandbyCore(m0, 0, XB)
    BY DEF Standby0
<1>. QED BY <1>1, PRStandby

LEMMA PRStandbyR ==
    ASSUME Inv, Aux, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW m0 \in Honest, NEW v0 \in Vers, NEW F, NEW XB,
           v0 > v => <<GenOf(t, s), t>> \notin XB[s],
           StandbyR(m0, v0, F, XB),
           EntryOK(v0, [s2 \in Sigils |-> EvB(v0 - 1, F, XB, s2)]),
           <<t, s, v>> \in released \ rd
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
           E == [s2 \in Sigils |-> EvB(v0 - 1, F, XB, s2)]
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ PR(t, s, v) BY DEF Ctx
<1>1. /\ v0 - 1 \in Vers /\ v0 >= 1
      /\ F \subseteq Members[v0 - 1] /\ F \cap Honest \subseteq fr[v0 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ StandbyCore(m0, v0, E)
    BY DEF StandbyR
<1>2. E \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>1, EvBType
<1>n. v0 \in Nat /\ v \in Nat BY VersType, <1>c
<1>3. v0 >= v => <<g, t>> \notin E[s]
    <2> SUFFICES ASSUME v0 >= v PROVE <<g, t>> \notin E[s] OBVIOUS
    <2>1. CASE v0 > v
        <3>1. \A h \in F \cap Honest : <<g, t>> \notin sb[v0 - 1][h][s]
            <4> SUFFICES ASSUME NEW h \in F \cap Honest PROVE <<g, t>> \notin sb[v0 - 1][h][s] OBVIOUS
            <4>1. h \in fr[v0 - 1] /\ v0 - 1 >= v BY <1>1, <1>n, <2>1
            <4>. QED BY <4>1, <1>1, <1>c DEF PR
        <3>2. <<g, t>> \notin EvB(v0 - 1, F, XB, s) BY <3>1, <1>1, <2>1, PureB
        <3>. QED BY <3>2, <1>c
    <2>2. CASE v0 = v
        <3>1. PICK w \in Members[v] : w \in Honest BY MembersHaveHonest, <1>c
        <3>2. v \in adv[w] BY <3>1, <1>c DEF PR
        <3>0. EvOK(v0, E)
            <4>1. <<t, s, v>>[3] = v0 BY <2>2
            <4>. QED BY <4>1 DEF EntryOK
        <3>3. PICK w2 \in Honest : v \in adv[w2] /\ \A s2 \in Sigils : E[s2] \subseteq hev[v][w2][s2]
            BY <2>2, <3>0, <3>1, <3>2 DEF EvOK
        <3>4. <<g, t>> \notin hev[v][w2][s] BY <3>3, <1>c, <1>n DEF PR
        <3>. QED BY <3>3, <3>4, <1>c
    <2>. QED BY <2>1, <2>2, <1>n
<1>. QED BY <1>1, <1>2, <1>3, PRStandby

LEMMA PRStandbyS ==
    ASSUME Inv, Aux, NEW t, NEW s, NEW v, Ctx(t, s, v),
           NEW m0 \in Honest, NEW v0 \in Vers, NEW T, NEW XB,
           v0 > v => <<GenOf(t, s), t>> \notin XB[s],
           StandbyS(m0, v0, T, XB),
           EntryOK(v0, [s2 \in Sigils |-> EvM(v0 - 1, T, XB, s2)]),
           <<t, s, v>> \in released \ rd
    PROVE  PR(t, s, v)'
<1> DEFINE g == GenOf(t, s)
           E == [s2 \in Sigils |-> EvM(v0 - 1, T, XB, s2)]
<1>c. t \in Tids /\ s \in Sigils /\ v \in Vers /\ PR(t, s, v) BY DEF Ctx
<1>1. /\ v0 - 1 \in Vers /\ v0 >= 1
      /\ T \subseteq Committee[v0 - 1] /\ T \cap Honest \subseteq fz[v0 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ StandbyCore(m0, v0, E)
    BY DEF StandbyS
<1>2. E \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>1, EvMType
<1>n. v0 \in Nat /\ v \in Nat BY VersType, <1>c
<1>3. v0 >= v => <<g, t>> \notin E[s]
    <2> SUFFICES ASSUME v0 >= v PROVE <<g, t>> \notin E[s] OBVIOUS
    <2>1. CASE v0 > v
        <3>1. \A m \in T \cap Honest : <<g, t>> \notin mir[v0 - 1][m][s]
            <4> SUFFICES ASSUME NEW m \in T \cap Honest PROVE <<g, t>> \notin mir[v0 - 1][m][s] OBVIOUS
            <4>1. m \in fz[v0 - 1] /\ v0 - 1 >= v BY <1>1, <1>n, <2>1
            <4>2. m \in sa[v0 - 1] BY <4>1, <1>1 DEF Inv, FenceShape
            <4>. QED BY <4>1, <4>2, <1>1, <1>c DEF PR
        <3>2. <<g, t>> \notin EvM(v0 - 1, T, XB, s) BY <3>1, <1>1, <2>1, PureM
        <3>. QED BY <3>2, <1>c
    <2>2. CASE v0 = v
        <3>1. PICK w \in Members[v] : w \in Honest BY MembersHaveHonest, <1>c
        <3>2. v \in adv[w] BY <3>1, <1>c DEF PR
        <3>0. EvOK(v0, E)
            <4>1. <<t, s, v>>[3] = v0 BY <2>2
            <4>. QED BY <4>1 DEF EntryOK
        <3>3. PICK w2 \in Honest : v \in adv[w2] /\ \A s2 \in Sigils : E[s2] \subseteq hev[v][w2][s2]
            BY <2>2, <3>0, <3>1, <3>2 DEF EvOK
        <3>4. <<g, t>> \notin hev[v][w2][s] BY <3>3, <1>c, <1>n DEF PR
        <3>. QED BY <3>3, <3>4, <1>c
    <2>. QED BY <2>1, <2>2, <1>n
<1>. QED BY <1>1, <1>2, <1>3, PRStandby

(* Votes only grow.                                                         *)
LEMMA VotesMono ==
    ASSUME Inv, [LNext2]_lvars2
    PROVE  votes \subseteq votes'
<1>0. CASE UNCHANGED lvars2 BY <1>0 DEF lvars2, lvars, vars
<1>1. CASE LNext2
    <2>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
        BY <2>1 DEF SpendL, LateSpend, Spend
    <2>2. CASE \E t \in Tids : Expire(t) BY <2>2 DEF Expire, vars
    <2>3. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <2>3 DEF Unpledge, vars
    <2>4. CASE Other2
        <3>1. CASE \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
            BY <3>1 DEF ByzVote
        <3>2. CASE HonestOther2
            <4>1. CASE \E w \in Honest, s \in Sigils : Release(w, s) BY <4>1 DEF Release
            <4>2. CASE \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
                BY <4>2 DEF ReleaseCand
            <4>3. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
                BY <4>3 DEF ResolveContested
            <4>4. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
                BY <4>4 DEF LoneSurvivor
            <4>5. CASE \E w \in Honest : Freeze(w) BY <4>5 DEF Freeze
            <4>6. CASE \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                          XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                            ForgeOK(v, XB) /\ Adopt(w, v, F, XB, XD, XS, NG)
                BY <4>6 DEF Adopt, AdoptCore
            <4>7. CASE \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                          XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                            ForgeOK(v, XB) /\ AdoptS(w, v, T, XB, XD, XS, NG)
                BY <4>7 DEF AdoptS, AdoptCore
            <4>8. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
                BY <4>8 DEF MirrorL2, MirrorL, MirrorAck
            <4>9. CASE \E m \in Honest, v \in Vers : Fence(m, v) BY <4>9 DEF Fence
            <4>10. CASE \E m \in Honest, XB \in ForgeBinds : ForgeOK(1, XB) /\ Standby0(m, XB)
                BY <4>10 DEF Standby0, StandbyCore
            <4>11. CASE \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                          ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
                                      /\ EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)])
                BY <4>11 DEF StandbyR, StandbyCore
            <4>12. CASE \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                          ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
                                      /\ EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)])
                BY <4>12 DEF StandbyS, StandbyCore
            <4>. QED BY <3>2, <4>1, <4>2, <4>3, <4>4, <4>5, <4>6, <4>7, <4>8, <4>9, <4>10, <4>11, <4>12
                     DEF HonestOther2
        <3>. QED BY <2>4, <3>1, <3>2 DEF Other2
    <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4 DEF LNext2
<1>. QED BY <1>0, <1>1

-----------------------------------------------------------------------------
LEMMA RI2Step ==
    ASSUME Inv, RI, Aux, RI2, [LNext2]_lvars2
    PROVE  RI2'
<1>0. CASE UNCHANGED lvars2
    <2>1. UNCHANGED <<vars, live, released, rd>> BY <1>0 DEF lvars2, lvars
    <2>2. \A r : DeathProof(r)' <=> DeathProof(r) BY <2>1 DEF vars, DeathProof, DeathProofV, SealedV, SealedInV, VotersV, AgainstV
    <2>3. \A a, b, c : PR(a, b, c)' <=> PR(a, b, c) BY <2>1 DEF vars, PR, HV
    <2>. QED BY <2>1, <2>2, <2>3 DEF RI2
<1>1. CASE LNext2
    <2>d. rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) } BY <1>1 DEF LNext2
    <2>m. votes \subseteq votes' BY <1>1, VotesMono
    <2>dm. \A tt : DeathProof(tt) => DeathProof(tt)'
        BY <2>m, DeathMonotone DEF DeathProof
    <2>a. \A r \in rd' : DeathProof(r[1])'
        <3> SUFFICES ASSUME NEW r \in rd' PROVE DeathProof(r[1])' OBVIOUS
        <3>1. CASE r \in rd BY <3>1, <2>dm DEF RI2
        <3>2. CASE r \in { r2 \in released' \ released : DeathProof(r2[1]) } BY <3>2, <2>dm
        <3>. QED BY <2>d, <3>1, <3>2
    <2>b. \A r \in released' \ rd' : PR(r[1], r[2], r[3])'
        <3>0. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
            <4>0. released' = released BY <3>0 DEF SpendL, LateSpend
            <4>r. rd' = rd BY <2>d, <4>0
            <4>. SUFFICES ASSUME NEW r \in released \ rd PROVE PR(r[1], r[2], r[3])' BY <4>0, <4>r
            <4>1. Ctx(r[1], r[2], r[3]) BY CtxOf
            <4>2. PICK w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t) BY <3>0
            <4>. QED BY <4>1, <4>2, PRSpend
        <3>1. CASE Other2
            <4>0. released' = released BY <3>1 DEF Other2, HonestOther2
            <4>1. rd' = rd BY <2>d, <4>0
            <4>. SUFFICES ASSUME NEW r \in released \ rd PROVE PR(r[1], r[2], r[3])' BY <4>0, <4>1
            <4>c. Ctx(r[1], r[2], r[3]) BY CtxOf
            <4>t. r[1] \in Tids /\ r[2] \in Sigils /\ r[3] \in Vers BY <4>c DEF Ctx
            <4>2. CASE \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
                BY <4>2, <4>c, PRByz
            <4>3. CASE HonestOther2
                <5>1. CASE \E w \in Honest, s \in Sigils : Release(w, s) BY <5>1, <4>c, PRRelease
                <5>2. CASE \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
                    BY <5>2, <4>c, PRReleaseCand
                <5>3. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids :
                              ResolveContested(w, s, b) \/ LoneSurvivor(w, s, b)
                    BY <5>3, <4>c, PRResolve
                <5>4. CASE \E w \in Honest : Freeze(w) BY <5>4, <4>c, PRFreeze
                <5>5. CASE \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                              XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                                ForgeOK(v, XB) /\ Adopt(w, v, F, XB, XD, XS, NG)
                    <6>1. PICK w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                              XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                                ForgeOK(v, XB) /\ Adopt(w, v, F, XB, XD, XS, NG) BY <5>5
                    <6>2. v > r[3] => <<GenOf(r[1], r[2]), r[1]>> \notin XB[r[2]]
                        BY <6>1, <4>t, VersType DEF ForgeOK
                    <6>. QED BY <6>1, <6>2, <4>c, PRAdopt
                <5>6. CASE \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                              XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                                ForgeOK(v, XB) /\ AdoptS(w, v, T, XB, XD, XS, NG)
                    <6>1. PICK w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                              XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                                ForgeOK(v, XB) /\ AdoptS(w, v, T, XB, XD, XS, NG) BY <5>6
                    <6>2. v > r[3] => <<GenOf(r[1], r[2]), r[1]>> \notin XB[r[2]]
                        BY <6>1, <4>t, VersType DEF ForgeOK
                    <6>. QED BY <6>1, <6>2, <4>c, PRAdoptS
                <5>7. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
                    BY <5>7, <4>c, PRMirror
                <5>8. CASE \E m \in Honest, v \in Vers : Fence(m, v) BY <5>8, <4>c, PRFence
                <5>9. CASE \E m \in Honest, XB \in ForgeBinds : ForgeOK(1, XB) /\ Standby0(m, XB)
                    <6>1. PICK m \in Honest, XB \in ForgeBinds : ForgeOK(1, XB) /\ Standby0(m, XB) BY <5>9
                    <6>2. 0 >= r[3] => <<GenOf(r[1], r[2]), r[1]>> \notin XB[r[2]]
                        BY <6>1, <4>t, VersType DEF ForgeOK
                    <6>. QED BY <6>1, <6>2, <4>c, PRStandby0
                <5>10. CASE \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                              ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
                                          /\ EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)])
                    <6>1. PICK m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                              ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
                                          /\ EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)]) BY <5>10
                    <6>2. v > r[3] => <<GenOf(r[1], r[2]), r[1]>> \notin XB[r[2]]
                        BY <6>1, <4>t, VersType DEF ForgeOK
                    <6>3. <<r[1], r[2], r[3]>> \in released \ rd
                        <7>1. r \in released /\ r \notin rd
                            BY <6>1 DEF StandbyR, StandbyS, StandbyCore
                        <7>2. r = <<r[1], r[2], r[3]>> BY <7>1 DEF RI
                        <7>. QED BY <7>1, <7>2
                    <6>. QED BY <6>1, <6>2, <6>3, <4>c, PRStandbyR
                <5>11. CASE \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                              ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
                                          /\ EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)])
                    <6>1. PICK m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                              ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
                                          /\ EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)]) BY <5>11
                    <6>2. v > r[3] => <<GenOf(r[1], r[2]), r[1]>> \notin XB[r[2]]
                        BY <6>1, <4>t, VersType DEF ForgeOK
                    <6>3. <<r[1], r[2], r[3]>> \in released \ rd
                        <7>1. r \in released /\ r \notin rd
                            BY <6>1 DEF StandbyR, StandbyS, StandbyCore
                        <7>2. r = <<r[1], r[2], r[3]>> BY <7>1 DEF RI
                        <7>. QED BY <7>1, <7>2
                    <6>. QED BY <6>1, <6>2, <6>3, <4>c, PRStandbyS
                <5>. QED BY <4>3, <5>1, <5>2, <5>3, <5>4, <5>5, <5>6, <5>7, <5>8, <5>9, <5>10, <5>11
                         DEF HonestOther2
            <4>. QED BY <3>1, <4>2, <4>3 DEF Other2
        <3>2. CASE \E t \in Tids : Expire(t)
            <4>1. UNCHANGED <<vars, released>> BY <3>2 DEF Expire
            <4>2. rd' = rd BY <2>d, <4>1
            <4>3. \A a, b, c : PR(a, b, c)' <=> PR(a, b, c) BY <4>1 DEF vars, PR, HV
            <4>. QED BY <4>1, <4>2, <4>3 DEF RI2
        <3>3. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
            <4>1. PICK t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <3>3
            <4>2. UNCHANGED vars /\ released' = released \cup {<<t, s, v>>} BY <4>1 DEF Unpledge
            <4>3. \A a, b, c : PR(a, b, c)' <=> PR(a, b, c) BY <4>2 DEF vars, PR, HV
            <4> SUFFICES ASSUME NEW r \in released' \ rd' PROVE PR(r[1], r[2], r[3])' OBVIOUS
            <4>4. r \notin rd BY <2>d
            <4>5. CASE r \in released
                <5>1. r \in released \ rd BY <4>5, <4>4
                <5>2. PR(r[1], r[2], r[3]) BY <5>1 DEF RI2
                <5>. QED BY <5>2, <4>3
            <4>6. CASE r \notin released
                <5>1. r = <<t, s, v>> BY <4>6, <4>2
                <5>2. ~DeathProof(t) BY <5>1, <4>6, <2>d
                <5>3. PR(t, s, v) BY <4>1, <5>2, ReleasePR
                <5>. QED BY <5>1, <5>3, <4>3
            <4>. QED BY <4>5, <4>6
        <3>. QED BY <1>1, <3>0, <3>1, <3>2, <3>3 DEF LNext2
    <2>. QED BY <2>a, <2>b DEF RI2
<1>. QED BY <1>0, <1>1

THEOREM Late2RI2 == LSpec2 => []RI2
<1>1. LInit2 => RI2 BY DEF LInit2, LInit, RI2
<1>2. Inv /\ RI /\ Aux /\ RI2 /\ [LNext2]_lvars2 => RI2' BY RI2Step
<1>. QED BY <1>1, <1>2, Late2Inv, Late2Aux, PTL DEF LSpec2

-----------------------------------------------------------------------------
(* THE RESULTS.                                                             *)

\* No honest key votes for a released transition in any version from the one that released it.
ReleasedNoHonestVote ==
    \A r \in released \ rd :
        \A x \in Vers, w \in Honest :
            x >= r[3] => ~HV(x, w, r[2], GenOf(r[1], r[2]), r[1])

\* No version seals it: not the releasing one, not an earlier one, not any later one.
ReleasedNeverSealed ==
    \A r \in released \ rd : ~Sealed(r[2], GenOf(r[1], r[2]), r[1])

\* A released transition never completes (an already dead one cannot).
ReleasedNeverComplete == \A r \in released : ~Complete(r[1])

THEOREM Late2NoHonestVote == LSpec2 => []ReleasedNoHonestVote
<1>1. RI2 => ReleasedNoHonestVote BY DEF RI2, PR, ReleasedNoHonestVote
<1>. QED BY <1>1, Late2RI2, PTL

LEMMA NeverSealedNow ==
    ASSUME Inv, RI, RI2
    PROVE  ReleasedNeverSealed
<1> SUFFICES ASSUME NEW r \in released \ rd PROVE ~Sealed(r[2], GenOf(r[1], r[2]), r[1])
    BY DEF ReleasedNeverSealed
<1>1. Ctx(r[1], r[2], r[3]) BY CtxOf
<1>2. \A u \in Vers : ~SealedIn(u, r[2], GenOf(r[1], r[2]), r[1])
    BY <1>1, NoSeal DEF Ctx
<1>. QED BY <1>2 DEF Sealed, SealedV, SealedIn

THEOREM Late2NeverSealed == LSpec2 => []ReleasedNeverSealed
<1>1. Inv /\ RI /\ RI2 => ReleasedNeverSealed BY NeverSealedNow
<1>. QED BY <1>1, Late2Inv, Late2RI2, PTL

THEOREM Late2NeverComplete == LSpec2 => []ReleasedNeverComplete
<1>1. Inv /\ RI /\ RI2 => ReleasedNeverComplete
    <2> SUFFICES ASSUME Inv, RI, RI2, NEW r \in released PROVE ~Complete(r[1]) BY DEF ReleasedNeverComplete
    <2>1. CASE r \in rd
        <3>1. DeathProof(r[1]) BY <2>1 DEF RI2
        <3>2. r[1] \in Tids BY DEF RI
        <3>. QED BY <3>1, <3>2, Inv_DeathProofsSound DEF DeathProofsSound
    <2>2. CASE r \notin rd
        <3>1. ReleasedNeverSealed BY <2>2, NeverSealedNow
        <3>2. r[1] \in Tids /\ r[2] \in SigilsOf(r[1]) BY DEF RI
        <3>3. <<r[2], GenOf(r[1], r[2])>> \in Header[r[1]] BY <3>2, GenOfSpec
        <3>4. ~Sealed(r[2], GenOf(r[1], r[2]), r[1]) BY <3>1, <2>2 DEF ReleasedNeverSealed
        <3>. QED BY <3>3, <3>4 DEF Complete, CompleteV, Sealed
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, Late2Inv, Late2RI2, PTL
-----------------------------------------------------------------------------
(* THE CODE'S MACHINE: any evidence at STANDBY; the release waits instead.  *)

Entered(v) == \A m \in Committee[v] \cap Honest : m \in sa[v]

\* STANDBY after a rotation or a succession with whatever a freezing or fenced quorum hands over.
StandbyAny ==
    /\ \/ \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
             ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
       \/ \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
             ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
    /\ UNCHANGED <<live, released>>

LNext3 ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
       \/ Other2
       \/ StandbyAny
       \/ \E t \in Tids : Expire(t)
       \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
    /\ \A r \in released' \ released : Entered(r[3])
    /\ rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) }

LSpec3 == LInit2 /\ [][LNext3]_lvars2

\* Every release so far was made with the committee of its version standing by.
EI == \A r \in released : r[3] \in Vers /\ Entered(r[3])

LEMMA CodeStep == EI /\ [LNext3]_lvars2 => [LNext2]_lvars2
<1> SUFFICES ASSUME EI, LNext3 PROVE LNext2 OBVIOUS
<1>r. rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) } BY DEF LNext3
<1>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
    BY <1>1, <1>r DEF LNext2
<1>2. CASE Other2 BY <1>2, <1>r DEF LNext2
<1>3. CASE \E t \in Tids : Expire(t) BY <1>3, <1>r DEF LNext2
<1>4. CASE \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v) BY <1>4, <1>r DEF LNext2
<1>5. CASE StandbyAny
    <2>u. UNCHANGED <<live, released>> BY <1>5 DEF StandbyAny
    <2> SUFFICES HonestOther2 BY <1>r DEF LNext2, Other2
    <2>e. ASSUME NEW m \in Honest, NEW v \in Vers, NEW E, StandbyCore(m, v, E), NEW F
          PROVE  EntryOK(v, F)
        <3>1. m \in Committee[v] /\ m \notin sa[v] BY <2>e DEF StandbyCore
        <3>2. \A r \in released : r[3] # v BY <3>1 DEF EI, Entered
        <3>. QED BY <3>2 DEF EntryOK
    <2>1. CASE \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                  ForgeOK(v, XB) /\ StandbyR(m, v, F, XB)
        <3>1. PICK m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                  ForgeOK(v, XB) /\ StandbyR(m, v, F, XB) BY <2>1
        <3>2. EntryOK(v, [s \in Sigils |-> EvB(v - 1, F, XB, s)]) BY <3>1, <2>e DEF StandbyR
        <3>. QED BY <3>1, <3>2, <2>u DEF HonestOther2
    <2>2. CASE \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                  ForgeOK(v, XB) /\ StandbyS(m, v, T, XB)
        <3>1. PICK m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                  ForgeOK(v, XB) /\ StandbyS(m, v, T, XB) BY <2>2
        <3>2. EntryOK(v, [s \in Sigils |-> EvM(v - 1, T, XB, s)]) BY <3>1, <2>e DEF StandbyS
        <3>. QED BY <3>1, <3>2, <2>u DEF HonestOther2
    <2>. QED BY <1>5, <2>1, <2>2 DEF StandbyAny
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF LNext3

LEMMA EIStep ==
    ASSUME Inv, EI, [LNext3]_lvars2
    PROVE  EI'
<1>0. TypeOK BY DEF Inv
<1>1. [LNext2]_lvars2 BY CodeStep
<1>2. \A x \in Vers : sa[x] \subseteq sa'[x]
    <2>cls. \/ UNCHANGED <<fr, sa, mir>>
            \/ \E w \in Honest : Freeze(w)
            \/ \E m \in Honest, v \in Vers : \E E : StandbyCore(m, v, E)
            \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
        BY <1>1, StepClass
    <2>1. CASE UNCHANGED sa BY <2>1
    <2>2. CASE \E w \in Honest : Freeze(w) BY <2>2 DEF Freeze
    <2>3. CASE \E m \in Honest, v \in Vers : \E E : StandbyCore(m, v, E)
        <3>1. PICK m \in Honest, v \in Vers : \E E : StandbyCore(m, v, E) BY <2>3
        <3>2. sa' = [sa EXCEPT ![v] = @ \cup {m}] BY <3>1 DEF StandbyCore
        <3>. QED BY <3>2, <1>0 DEF TypeOK
    <2>4. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
        BY <2>4 DEF MirrorL2, MirrorL, MirrorAck
    <2>. QED BY <2>cls, <2>1, <2>2, <2>3, <2>4
<1>3. ASSUME NEW r \in released' PROVE r[3] \in Vers /\ Entered(r[3])'
    <2>0. CASE UNCHANGED lvars2
        <3>1. r \in released BY <2>0 DEF lvars2, lvars
        <3>2. UNCHANGED sa BY <2>0 DEF lvars2, lvars, vars
        <3>. QED BY <3>1, <3>2 DEF EI, Entered
    <2>1. CASE LNext3
        <3>1. r[3] \in Vers /\ Entered(r[3])
            <4>1. CASE r \in released BY <4>1 DEF EI
            <4>2. CASE r \notin released
                <5>1. Entered(r[3]) BY <4>2, <2>1 DEF LNext3
                <5>2. r[3] \in Vers
                    <6>1. PICK t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
                        BY <4>2, <2>1 DEF LNext3, Other2, HonestOther2, ByzVote, StandbyAny, SpendL, LateSpend, Expire
                    <6>2. r = <<t, s, v>> BY <6>1, <4>2, <1>3 DEF Unpledge
                    <6>. QED BY <6>2
                <5>. QED BY <5>1, <5>2
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <3>1, <1>2 DEF Entered
    <2>. QED BY <2>0, <2>1
<1>. QED BY <1>3 DEF EI

THEOREM CodeRefines == LSpec3 => LSpec2
<1>1. LInit2 => EI /\ Inv
    <2> SUFFICES ASSUME LInit2 PROVE EI /\ Inv OBVIOUS
    <2>1. EI BY DEF LInit2, LInit, EI
    <2>2. Init BY DEF LInit2, LInit
    <2>. QED BY <2>1, <2>2, InitInv
<1>2. Inv /\ EI /\ [LNext3]_lvars2 => [LNext2]_lvars2 /\ EI' /\ Inv'
    <2> SUFFICES ASSUME Inv, EI, [LNext3]_lvars2 PROVE [LNext2]_lvars2 /\ EI' /\ Inv' OBVIOUS
    <2>1. [LNext2]_lvars2 BY CodeStep
    <2>2. EI' BY EIStep
    <2>3. [LNext]_lvars
        <3>1. LNext2 => LNext BY Next2Refines
        <3>2. UNCHANGED lvars2 => UNCHANGED lvars BY DEF lvars2
        <3>. QED BY <2>1, <3>1, <3>2
    <2>4. [Next]_vars
        <3>1. LNext => [Next]_vars BY NextRefines
        <3>2. UNCHANGED lvars => UNCHANGED vars BY DEF lvars
        <3>. QED BY <2>3, <3>1, <3>2
    <2>. QED BY <2>1, <2>2, <2>4, NextInv
<1>. QED BY <1>1, <1>2, PTL DEF LSpec3, LSpec2

THEOREM CodeNeverSealed == LSpec3 => []ReleasedNeverSealed
BY CodeRefines, Late2NeverSealed, PTL

THEOREM CodeNoHonestVote == LSpec3 => []ReleasedNoHonestVote
BY CodeRefines, Late2NoHonestVote, PTL

THEOREM CodeNeverComplete == LSpec3 => []ReleasedNeverComplete
BY CodeRefines, Late2NeverComplete, PTL

-----------------------------------------------------------------------------
(* RELEASE CERTIFICATES (SPEC 5.8): NoRevive ENFORCED, not assumed.          *)
(*                                                                         *)
(* At a release every honest member of v and of v's committee stores the     *)
(* certificate (tb, tbm; the code: EXPIRE at every member and standby       *)
(* member, wallet._certify).  Every handover carries it (the honest members'  *)
(* snapshots and mirror logs do), and an adopter or a standby member drops   *)
(* what the certificates it takes name from ALL the evidence, the Byzantine  *)
(* additions XB first of all (witness.classify_evidence).  The action below  *)
(* strips XB only: the honest part holds nothing to strip, which is P4 and   *)
(* P5 of PR.  No ForgeOK appears in LNext4.                                  *)
(*                                                                         *)
(* A certificate exists only for a member of released: it takes the          *)
(* statement of every member of the version, each made only while it holds   *)
(* nothing of the transition (witness.unheld), and the honest wallet asks    *)
(* for them after the release rule passed.                                   *)
VARIABLES tb, tbm   \* [Vers -> [Witnesses -> SUBSET released]]: the certificates a member holds

lvars4 == <<lvars2, tb, tbm>>

R3 == Tids \X Sigils \X Vers

Strip(XB, C) == [s \in Sigils |-> XB[s] \ { <<GenOf(c[1], c[2]), c[1]>> : c \in {c2 \in C : c2[2] = s} }]
TbB(x, F) == UNION { tb[x][h] : h \in F \cap Honest }
TbM(x, T) == UNION { tbm[x][m] : m \in T \cap Honest }

Plain4 ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
       \/ /\ \/ \E w \in Honest, s \in Sigils : Release(w, s)
             \/ \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
             \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
             \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
             \/ \E w \in Honest : Freeze(w)
             \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
             \/ \E m \in Honest, v \in Vers : Fence(m, v)
             \/ \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : ByzVote(b, v, s, g, t)
          /\ UNCHANGED <<live, released>>
       \/ \E t \in Tids : Expire(t)
    /\ UNCHANGED <<tb, tbm>>

Adopt4 ==
    \E w \in Honest, v \in Vers, F \in SUBSET Witnesses,
       XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
        /\ Adopt(w, v, F, Strip(XB, TbB(v - 1, F)), XD, XS, NG)
        /\ tb' = [tb EXCEPT ![v][w] = @ \cup TbB(v - 1, F)]
        /\ UNCHANGED <<live, released, tbm>>

AdoptS4 ==
    \E w \in Honest, v \in Vers, T \in SUBSET Witnesses,
       XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
        /\ AdoptS(w, v, T, Strip(XB, TbM(v - 1, T)), XD, XS, NG)
        /\ tb' = [tb EXCEPT ![v][w] = @ \cup TbM(v - 1, T)]
        /\ UNCHANGED <<live, released, tbm>>

Standby0_4 ==
    /\ \E m \in Honest, XB \in ForgeBinds : Standby0(m, XB)
    /\ UNCHANGED <<live, released, tb, tbm>>

StandbyR4 ==
    \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
        /\ StandbyR(m, v, F, Strip(XB, TbB(v - 1, F)))
        /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup TbB(v - 1, F)]
        /\ UNCHANGED <<live, released, tb>>

StandbyS4 ==
    \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
        /\ StandbyS(m, v, T, Strip(XB, TbM(v - 1, T)))
        /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup TbM(v - 1, T)]
        /\ UNCHANGED <<live, released, tb>>

Release4 ==
    \E t \in Tids, s \in Sigils, v \in Vers :
        /\ Unpledge(t, s, v)
        /\ tb' = [tb EXCEPT ![v] = [w \in Witnesses |->
                     IF w \in Members[v] THEN tb[v][w] \cup {<<t, s, v>>} ELSE tb[v][w]]]
        /\ tbm' = [tbm EXCEPT ![v] = [w \in Witnesses |->
                     IF w \in Committee[v] THEN tbm[v][w] \cup {<<t, s, v>>} ELSE tbm[v][w]]]

LNext4 ==
    /\ \/ Plain4 \/ Adopt4 \/ AdoptS4 \/ Standby0_4 \/ StandbyR4 \/ StandbyS4 \/ Release4
    /\ \A r \in released' \ released : Entered(r[3])
    /\ rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) }

NoCerts == [v \in Vers |-> [w \in Witnesses |-> {}]]
LInit4 == LInit2 /\ tb = NoCerts /\ tbm = NoCerts
LSpec4 == LInit4 /\ [][LNext4]_lvars4

\* Who holds the certificate of a release: the releasing version's honest members and committee, and
\* every honest key of every later version that took a handover.
CT == /\ tb \in [Vers -> [Witnesses -> SUBSET R3]]
      /\ tbm \in [Vers -> [Witnesses -> SUBSET R3]]
CI ==
    /\ \A r \in released :
          /\ \A h \in Members[r[3]] \cap Honest : r[3] \in adv[h] /\ r \in tb[r[3]][h]
          /\ \A m \in Committee[r[3]] \cap Honest : m \in sa[r[3]] /\ r \in tbm[r[3]][m]
    /\ \A r \in released : \A x \in Vers, w \in Honest : (x > r[3] /\ x \in adv[w]) => r \in tb[x][w]
    /\ \A r \in released : \A x \in Vers : \A m \in sa[x] : x > r[3] => r \in tbm[x][m]

LEMMA CertInit == LInit4 => CT /\ CI
<1> SUFFICES ASSUME LInit4 PROVE CT /\ CI OBVIOUS
<1>1. CT BY DEF LInit4, NoCerts, CT
<1>2. released = {} BY DEF LInit4, LInit2, LInit
<1>. QED BY <1>1, <1>2 DEF CI

\* What a freezing quorum of v - 1 hands over holds every certificate of a release below v.
LEMMA CarriedB ==
    ASSUME Inv, RI, Aux, CI, NEW v \in Vers, v >= 1, v - 1 \in Vers, NEW F,
           F \subseteq Members[v - 1], Cardinality(F) >= Quorum[v - 1], F \cap Honest \subseteq fr[v - 1],
           NEW r \in released, r[3] < v
    PROVE  r \in TbB(v - 1, F)
<1>1. PICK h \in F : h \in Honest BY QuorumHasHonest
<1>2. h \in F \cap Honest /\ h \in Members[v - 1] \cap Honest BY <1>1
<1>3. r[3] \in Vers BY DEF RI
<1>n. v \in Nat /\ r[3] \in Nat BY <1>3, VersType
<1>4. r \in tb[v - 1][h]
    <2>1. CASE r[3] = v - 1 BY <2>1, <1>2 DEF CI
    <2>2. CASE r[3] # v - 1
        <3>1. v - 1 > r[3] BY <2>2, <1>n
        <3>2. h \in fr[v - 1] BY <1>2
        <3>3. v - 1 \in adv[h] BY <3>2, <1>1 DEF Inv, FrozenAdv
        <3>. QED BY <3>1, <3>3, <1>1 DEF CI
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>2, <1>4 DEF TbB

LEMMA CarriedM ==
    ASSUME Inv, RI, Aux, CI, NEW v \in Vers, v >= 1, v - 1 \in Vers, NEW T, HasSucc(v - 1),
           T \subseteq Committee[v - 1], Cardinality(T) >= KQuorum[v - 1], T \cap Honest \subseteq fz[v - 1],
           NEW r \in released, r[3] < v
    PROVE  r \in TbM(v - 1, T)
<1>1. PICK m \in T : m \in Honest BY KQuorumHasHonest
<1>2. m \in T \cap Honest /\ m \in Committee[v - 1] \cap Honest BY <1>1
<1>3. r[3] \in Vers BY DEF RI
<1>n. v \in Nat /\ r[3] \in Nat BY <1>3, VersType
<1>4. r \in tbm[v - 1][m]
    <2>1. CASE r[3] = v - 1 BY <2>1, <1>2 DEF CI
    <2>2. CASE r[3] # v - 1
        <3>1. v - 1 > r[3] BY <2>2, <1>n
        <3>2. m \in fz[v - 1] BY <1>2
        <3>3. m \in sa[v - 1] BY <3>2 DEF Inv, FenceShape
        <3>. QED BY <3>1, <3>3 DEF CI
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>2, <1>4 DEF TbM

\* Stripped of them, the Byzantine additions are what ForgeOK allows.
LEMMA StripOK ==
    ASSUME NEW x, NEW XB \in ForgeBinds, NEW C,
           \A r \in released : r[3] < x => r \in C,
           RI
    PROVE  Strip(XB, C) \in ForgeBinds /\ ForgeOK(x, Strip(XB, C))
<1>1. Strip(XB, C) \in ForgeBinds BY DEF Strip, ForgeBinds
<1>2. ForgeOK(x, Strip(XB, C))
    <2> SUFFICES ASSUME NEW r \in released \ rd, r[3] < x
                 PROVE  <<GenOf(r[1], r[2]), r[1]>> \notin Strip(XB, C)[r[2]]
        BY DEF ForgeOK
    <2>1. r \in C OBVIOUS
    <2>2. r[2] \in Sigils BY DEF RI
    <2>3. r \in {c2 \in C : c2[2] = r[2]} BY <2>1
    <2>. QED BY <2>2, <2>3 DEF Strip
<1>. QED BY <1>1, <1>2

\* A step of the certificate machine is a step of the code's machine.
LEMMA CertStep ==
    ASSUME Inv, RI, Aux, CI, [LNext4]_lvars4
    PROVE  [LNext3]_lvars2
<1>0. CASE UNCHANGED lvars4 BY <1>0 DEF lvars4
<1>1. CASE LNext4
    <2>e. \A r \in released' \ released : Entered(r[3]) BY <1>1 DEF LNext4
    <2>r. rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) } BY <1>1 DEF LNext4
    <2>x. \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
          \/ Other2
          \/ StandbyAny
          \/ \E t \in Tids : Expire(t)
          \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
        <3>1. CASE Plain4
            BY <3>1 DEF Plain4, Other2, HonestOther2
        <3>2. CASE Adopt4
            <4>1. PICK w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                      XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                        /\ Adopt(w, v, F, Strip(XB, TbB(v - 1, F)), XD, XS, NG)
                        /\ UNCHANGED <<live, released>>
                BY <3>2 DEF Adopt4
            <4>2. /\ v >= 1 /\ v - 1 \in Vers /\ F \subseteq Members[v - 1]
                  /\ Cardinality(F) >= Quorum[v - 1] /\ F \cap Honest \subseteq fr[v - 1]
                BY <4>1 DEF Adopt
            <4>3. \A r \in released : r[3] < v => r \in TbB(v - 1, F) BY <4>2, CarriedB
            <4>4. Strip(XB, TbB(v - 1, F)) \in ForgeBinds /\ ForgeOK(v, Strip(XB, TbB(v - 1, F)))
                BY <4>3, StripOK
            <4>. QED BY <4>1, <4>4 DEF Other2, HonestOther2
        <3>3. CASE AdoptS4
            <4>1. PICK w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                      XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                        /\ AdoptS(w, v, T, Strip(XB, TbM(v - 1, T)), XD, XS, NG)
                        /\ UNCHANGED <<live, released>>
                BY <3>3 DEF AdoptS4
            <4>2. /\ v >= 1 /\ v - 1 \in Vers /\ HasSucc(v - 1) /\ T \subseteq Committee[v - 1]
                  /\ Cardinality(T) >= KQuorum[v - 1] /\ T \cap Honest \subseteq fz[v - 1]
                BY <4>1 DEF AdoptS
            <4>3. \A r \in released : r[3] < v => r \in TbM(v - 1, T) BY <4>2, CarriedM
            <4>4. Strip(XB, TbM(v - 1, T)) \in ForgeBinds /\ ForgeOK(v, Strip(XB, TbM(v - 1, T)))
                BY <4>3, StripOK
            <4>. QED BY <4>1, <4>4 DEF Other2, HonestOther2
        <3>4. CASE Standby0_4
            <4>1. PICK m \in Honest, XB \in ForgeBinds : Standby0(m, XB) BY <3>4 DEF Standby0_4
            <4>2. UNCHANGED <<live, released>> BY <3>4 DEF Standby0_4
            <4>3. ForgeOK(1, XB)
                <5> SUFFICES ASSUME NEW r \in released \ rd, r[3] < 1 PROVE FALSE BY DEF ForgeOK
                <5>1. r[3] \in Vers BY DEF RI
                <5>2. r[3] = 0 BY <5>1, VersType
                <5>3. m \in Committee[0] /\ m \notin sa[0] BY <4>1 DEF Standby0, StandbyCore
                <5>. QED BY <5>2, <5>3 DEF CI
            <4>. QED BY <4>1, <4>2, <4>3 DEF Other2, HonestOther2
        <3>5. CASE StandbyR4
            <4>1. PICK m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                      /\ StandbyR(m, v, F, Strip(XB, TbB(v - 1, F)))
                      /\ UNCHANGED <<live, released>>
                BY <3>5 DEF StandbyR4
            <4>2. /\ v >= 1 /\ v - 1 \in Vers /\ F \subseteq Members[v - 1]
                  /\ Cardinality(F) >= Quorum[v - 1] /\ F \cap Honest \subseteq fr[v - 1]
                BY <4>1 DEF StandbyR
            <4>3. \A r \in released : r[3] < v => r \in TbB(v - 1, F) BY <4>2, CarriedB
            <4>4. Strip(XB, TbB(v - 1, F)) \in ForgeBinds /\ ForgeOK(v, Strip(XB, TbB(v - 1, F)))
                BY <4>3, StripOK
            <4>. QED BY <4>1, <4>4 DEF StandbyAny
        <3>6. CASE StandbyS4
            <4>1. PICK m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                      /\ StandbyS(m, v, T, Strip(XB, TbM(v - 1, T)))
                      /\ UNCHANGED <<live, released>>
                BY <3>6 DEF StandbyS4
            <4>2. /\ v >= 1 /\ v - 1 \in Vers /\ HasSucc(v - 1) /\ T \subseteq Committee[v - 1]
                  /\ Cardinality(T) >= KQuorum[v - 1] /\ T \cap Honest \subseteq fz[v - 1]
                BY <4>1 DEF StandbyS
            <4>3. \A r \in released : r[3] < v => r \in TbM(v - 1, T) BY <4>2, CarriedM
            <4>4. Strip(XB, TbM(v - 1, T)) \in ForgeBinds /\ ForgeOK(v, Strip(XB, TbM(v - 1, T)))
                BY <4>3, StripOK
            <4>. QED BY <4>1, <4>4 DEF StandbyAny
        <3>7. CASE Release4
            BY <3>7 DEF Release4
        <3>. QED BY <1>1, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <3>7 DEF LNext4
    <2>. QED BY <2>e, <2>r, <2>x DEF LNext3
<1>. QED BY <1>0, <1>1

\* The certificates stay where CI says.
LEMMA CertInv ==
    ASSUME Inv, RI, Aux, CT, CI, Inv', [LNext4]_lvars4
    PROVE  CT' /\ CI'
<1>0. TypeOK BY DEF Inv
<1>u. CASE UNCHANGED lvars4
    BY <1>u DEF lvars4, lvars2, lvars, vars, CT, CI
<1>1. CASE LNext4
    <2>1. CASE Plain4
        <3>1. UNCHANGED <<released, adv, sa, tb, tbm>>
            BY <2>1 DEF Plain4, SpendL, LateSpend, Spend, Release, ReleaseCand, ResolveContested,
                        LoneSurvivor, Freeze, MirrorL2, MirrorL, MirrorAck, Fence, ByzVote, Expire, vars
        <3>. QED BY <3>1 DEF CT, CI
    <2>2. CASE Adopt4 \/ AdoptS4
        <3>1. PICK w \in Honest, v \in Vers, C \in SUBSET R3 :
                  /\ \A r \in released : r[3] < v => r \in C
                  /\ C \subseteq R3
                  /\ adv' = [adv EXCEPT ![w] = @ \cup {v}]
                  /\ tb' = [tb EXCEPT ![v][w] = @ \cup C]
                  /\ UNCHANGED <<released, sa, tbm>>
            <4>1. CASE Adopt4
                <5>1. PICK w \in Honest, v \in Vers, F \in SUBSET Witnesses,
                          XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                            /\ Adopt(w, v, F, Strip(XB, TbB(v - 1, F)), XD, XS, NG)
                            /\ tb' = [tb EXCEPT ![v][w] = @ \cup TbB(v - 1, F)]
                            /\ UNCHANGED <<live, released, tbm>>
                    BY <4>1 DEF Adopt4
                <5>2. /\ v >= 1 /\ v - 1 \in Vers /\ F \subseteq Members[v - 1]
                      /\ Cardinality(F) >= Quorum[v - 1] /\ F \cap Honest \subseteq fr[v - 1]
                    BY <5>1 DEF Adopt
                <5>3. \A r \in released : r[3] < v => r \in TbB(v - 1, F) BY <5>2, CarriedB
                <5>4. TbB(v - 1, F) \subseteq R3 BY <5>2 DEF TbB, CT, Witnesses
                <5>5. adv' = [adv EXCEPT ![w] = @ \cup {v}] /\ UNCHANGED sa BY <5>1 DEF Adopt, AdoptCore
                <5>. QED BY <5>1, <5>3, <5>4, <5>5
            <4>2. CASE AdoptS4
                <5>1. PICK w \in Honest, v \in Vers, T \in SUBSET Witnesses,
                          XB \in ForgeBinds, XD \in ForgeDead, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
                            /\ AdoptS(w, v, T, Strip(XB, TbM(v - 1, T)), XD, XS, NG)
                            /\ tb' = [tb EXCEPT ![v][w] = @ \cup TbM(v - 1, T)]
                            /\ UNCHANGED <<live, released, tbm>>
                    BY <4>2 DEF AdoptS4
                <5>2. /\ v >= 1 /\ v - 1 \in Vers /\ HasSucc(v - 1) /\ T \subseteq Committee[v - 1]
                      /\ Cardinality(T) >= KQuorum[v - 1] /\ T \cap Honest \subseteq fz[v - 1]
                    BY <5>1 DEF AdoptS
                <5>3. \A r \in released : r[3] < v => r \in TbM(v - 1, T) BY <5>2, CarriedM
                <5>4. TbM(v - 1, T) \subseteq R3 BY <5>2 DEF TbM, CT, Witnesses
                <5>5. adv' = [adv EXCEPT ![w] = @ \cup {v}] /\ UNCHANGED sa BY <5>1 DEF AdoptS, AdoptCore
                <5>. QED BY <5>1, <5>3, <5>4, <5>5
            <4>. QED BY <2>2, <4>1, <4>2
        <3>w. w \in Witnesses BY DEF Witnesses
        <3>2. \A y \in Vers, h \in Witnesses :
                  tb'[y][h] = IF y = v /\ h = w THEN tb[y][h] \cup C ELSE tb[y][h]
            BY <3>1, <3>w DEF CT
        <3>3. CT' BY <3>1, <3>w DEF CT
        <3>4. \A h \in Honest : adv'[h] = IF h = w THEN adv[h] \cup {v} ELSE adv[h]
            BY <3>1, <1>0 DEF TypeOK
        <3>5. \A r \in released : r[3] \in Vers BY DEF RI
        <3>6. CI'
            <4>1. ASSUME NEW r \in released, NEW h \in Members[r[3]] \cap Honest
                  PROVE  r[3] \in adv'[h] /\ r \in tb'[r[3]][h]
                <5>1. r[3] \in adv[h] /\ r \in tb[r[3]][h] BY DEF CI
                <5>2. h \in Witnesses BY DEF Witnesses
                <5>. QED BY <5>1, <5>2, <3>2, <3>4, <3>5
            <4>2. ASSUME NEW r \in released, NEW x \in Vers, NEW h \in Honest, x > r[3], x \in adv'[h]
                  PROVE  r \in tb'[x][h]
                <5>0. h \in Witnesses BY DEF Witnesses
                <5>1. CASE x = v /\ h = w
                    <6>1. r \in C BY <5>1, <3>1, <4>2
                    <6>. QED BY <6>1, <5>0, <5>1, <3>2
                <5>2. CASE ~(x = v /\ h = w)
                    <6>1. x \in adv[h] BY <5>2, <4>2, <3>4
                    <6>2. r \in tb[x][h] BY <6>1, <4>2 DEF CI
                    <6>. QED BY <6>2, <5>0, <3>2
                <5>. QED BY <5>1, <5>2
            <4>3. \A r \in released :
                      \A m \in Committee[r[3]] \cap Honest : m \in sa'[r[3]] /\ r \in tbm'[r[3]][m]
                BY <3>1 DEF CI
            <4>4. \A r \in released : \A x \in Vers : \A m \in sa'[x] : x > r[3] => r \in tbm'[x][m]
                BY <3>1 DEF CI
            <4>. QED BY <3>1, <4>1, <4>2, <4>3, <4>4 DEF CI
        <3>. QED BY <3>3, <3>6
    <2>3. CASE Standby0_4
        <3>1. PICK m \in Honest, XB \in ForgeBinds : Standby0(m, XB) BY <2>3 DEF Standby0_4
        <3>2. UNCHANGED <<released, tb, tbm>> BY <2>3 DEF Standby0_4
        <3>3. /\ m \in Committee[0] /\ sa' = [sa EXCEPT ![0] = @ \cup {m}] /\ UNCHANGED adv
            BY <3>1 DEF Standby0, StandbyCore
        <3>4. \A x \in Vers : sa'[x] = IF x = 0 THEN sa[x] \cup {m} ELSE sa[x]
            BY <3>3, <1>0 DEF TypeOK
        <3>5. \A r \in released : r[3] \in Vers /\ r[3] >= 0 BY VersType DEF RI
        <3>6. CI'
            <4>1. \A r \in released :
                      \A mm \in Committee[r[3]] \cap Honest : mm \in sa'[r[3]] /\ r \in tbm'[r[3]][mm]
                BY <3>2, <3>4, <3>5 DEF CI
            <4>2. ASSUME NEW r \in released, NEW x \in Vers, NEW mm \in sa'[x], x > r[3]
                  PROVE  r \in tbm'[x][mm]
                <5>1. x # 0 BY <4>2, <3>5, VersType
                <5>2. mm \in sa[x] BY <5>1, <3>4
                <5>. QED BY <5>2, <4>2, <3>2 DEF CI
            <4>. QED BY <3>2, <3>3, <4>1, <4>2 DEF CI
        <3>. QED BY <3>2, <3>6 DEF CT
    <2>4. CASE StandbyR4 \/ StandbyS4
        <3>1. PICK m \in Honest, v \in Vers, C \in SUBSET R3 :
                  /\ \A r \in released : r[3] < v => r \in C
                  /\ C \subseteq R3
                  /\ m \in Committee[v]
                  /\ sa' = [sa EXCEPT ![v] = @ \cup {m}]
                  /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup C]
                  /\ UNCHANGED <<released, adv, tb>>
            <4>1. CASE StandbyR4
                <5>1. PICK m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds :
                          /\ StandbyR(m, v, F, Strip(XB, TbB(v - 1, F)))
                          /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup TbB(v - 1, F)]
                          /\ UNCHANGED <<live, released, tb>>
                    BY <4>1 DEF StandbyR4
                <5>2. /\ v >= 1 /\ v - 1 \in Vers /\ F \subseteq Members[v - 1]
                      /\ Cardinality(F) >= Quorum[v - 1] /\ F \cap Honest \subseteq fr[v - 1]
                    BY <5>1 DEF StandbyR
                <5>3. \A r \in released : r[3] < v => r \in TbB(v - 1, F) BY <5>2, CarriedB
                <5>4. TbB(v - 1, F) \subseteq R3 BY <5>2 DEF TbB, CT, Witnesses
                <5>5. m \in Committee[v] /\ sa' = [sa EXCEPT ![v] = @ \cup {m}] /\ UNCHANGED adv
                    BY <5>1 DEF StandbyR, StandbyCore
                <5>. QED BY <5>1, <5>3, <5>4, <5>5
            <4>2. CASE StandbyS4
                <5>1. PICK m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds :
                          /\ StandbyS(m, v, T, Strip(XB, TbM(v - 1, T)))
                          /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup TbM(v - 1, T)]
                          /\ UNCHANGED <<live, released, tb>>
                    BY <4>2 DEF StandbyS4
                <5>2. /\ v >= 1 /\ v - 1 \in Vers /\ HasSucc(v - 1) /\ T \subseteq Committee[v - 1]
                      /\ Cardinality(T) >= KQuorum[v - 1] /\ T \cap Honest \subseteq fz[v - 1]
                    BY <5>1 DEF StandbyS
                <5>3. \A r \in released : r[3] < v => r \in TbM(v - 1, T) BY <5>2, CarriedM
                <5>4. TbM(v - 1, T) \subseteq R3 BY <5>2 DEF TbM, CT, Witnesses
                <5>5. m \in Committee[v] /\ sa' = [sa EXCEPT ![v] = @ \cup {m}] /\ UNCHANGED adv
                    BY <5>1 DEF StandbyS, StandbyCore
                <5>. QED BY <5>1, <5>3, <5>4, <5>5
            <4>. QED BY <2>4, <4>1, <4>2
        <3>w. m \in Witnesses BY DEF Witnesses
        <3>2. \A y \in Vers, h \in Witnesses :
                  tbm'[y][h] = IF y = v /\ h = m THEN tbm[y][h] \cup C ELSE tbm[y][h]
            BY <3>1, <3>w DEF CT
        <3>3. CT' BY <3>1, <3>w DEF CT
        <3>4. \A x \in Vers : sa'[x] = IF x = v THEN sa[x] \cup {m} ELSE sa[x]
            BY <3>1, <1>0 DEF TypeOK
        <3>5. \A r \in released : r[3] \in Vers BY DEF RI
        <3>s. \A x \in Vers : \A mm \in sa[x] : mm \in Witnesses BY <1>0 DEF TypeOK, Witnesses
        <3>6. CI'
            <4>1. ASSUME NEW r \in released, NEW mm \in Committee[r[3]] \cap Honest
                  PROVE  mm \in sa'[r[3]] /\ r \in tbm'[r[3]][mm]
                <5>1. mm \in sa[r[3]] /\ r \in tbm[r[3]][mm] BY DEF CI
                <5>2. mm \in Witnesses BY DEF Witnesses
                <5>. QED BY <5>1, <5>2, <3>2, <3>4, <3>5
            <4>2. ASSUME NEW r \in released, NEW x \in Vers, NEW mm \in sa'[x], x > r[3]
                  PROVE  r \in tbm'[x][mm]
                <5>1. CASE x = v /\ mm = m
                    <6>1. r \in C BY <5>1, <3>1, <4>2
                    <6>. QED BY <6>1, <3>w, <5>1, <3>2
                <5>2. CASE ~(x = v /\ mm = m)
                    <6>1. mm \in sa[x] BY <5>2, <4>2, <3>4
                    <6>2. r \in tbm[x][mm] BY <6>1, <4>2 DEF CI
                    <6>. QED BY <6>1, <6>2, <5>2, <3>s, <3>2
                <5>. QED BY <5>1, <5>2
            <4>3. \A r \in released :
                      \A h \in Members[r[3]] \cap Honest : r[3] \in adv'[h] /\ r \in tb'[r[3]][h]
                BY <3>1 DEF CI
            <4>4. \A r \in released : \A x \in Vers, w \in Honest : (x > r[3] /\ x \in adv'[w]) => r \in tb'[x][w]
                BY <3>1 DEF CI
            <4>. QED BY <3>1, <4>1, <4>2, <4>3, <4>4 DEF CI
        <3>. QED BY <3>3, <3>6
    <2>5. CASE Release4
        <3>1. PICK t \in Tids, s \in Sigils, v \in Vers :
                  /\ Unpledge(t, s, v)
                  /\ tb' = [tb EXCEPT ![v] = [w \in Witnesses |->
                               IF w \in Members[v] THEN tb[v][w] \cup {<<t, s, v>>} ELSE tb[v][w]]]
                  /\ tbm' = [tbm EXCEPT ![v] = [w \in Witnesses |->
                               IF w \in Committee[v] THEN tbm[v][w] \cup {<<t, s, v>>} ELSE tbm[v][w]]]
            BY <2>5 DEF Release4
        <3> DEFINE n == <<t, s, v>>
        <3>2. /\ released' = released \cup {n} /\ UNCHANGED <<adv, sa>>
            BY <3>1 DEF Unpledge, vars
        <3>n. n \in R3 /\ n[3] = v BY DEF R3
        <3>e. Entered(v)
            <4>1. CASE n \in released
                <5>1. \A m \in Committee[v] \cap Honest : m \in sa[v] BY <4>1, <3>n DEF CI
                <5>. QED BY <5>1 DEF Entered
            <4>2. CASE n \notin released
                <5>1. n \in released' \ released BY <4>2, <3>2
                <5>. QED BY <5>1, <1>1, <3>n DEF LNext4
            <4>. QED BY <4>1, <4>2
        <3>3. CT'
            BY <3>1, <3>n DEF CT
        <3>4. \A y \in Vers, h \in Witnesses :
                  /\ tb'[y][h] = IF y = v /\ h \in Members[v] THEN tb[y][h] \cup {n} ELSE tb[y][h]
                  /\ tbm'[y][h] = IF y = v /\ h \in Committee[v] THEN tbm[y][h] \cup {n} ELSE tbm[y][h]
            BY <3>1 DEF CT
        <3>g. /\ fz[v] = {}
              /\ \A w \in Members[v] \cap Honest : act[w] /\ kv[w] = v /\ ~frz[w]
            BY <3>1 DEF Unpledge
        <3>fr. fr[v] = {}
            <4> SUFFICES ASSUME NEW h \in fr[v] PROVE FALSE OBVIOUS
            <4>1. h \in Honest BY <1>0 DEF TypeOK
            <4>2. h \in Members[v] BY DEF Aux
            <4>3. act[h] /\ kv[h] = v /\ ~frz[h] BY <4>1, <4>2, <3>g
            <4>. QED BY <4>1, <4>3 DEF Inv, FrozenStays
        <3>5. \A h \in Members[v] \cap Honest : v \in adv[h]
            <4> SUFFICES ASSUME NEW h \in Members[v] \cap Honest PROVE v \in adv[h] OBVIOUS
            <4>1. act[h] /\ kv[h] = v BY <3>g
            <4>. QED BY <4>1 DEF Inv, AdvShape
        <3>6. \A w \in Honest : \A x \in adv[w] : ~(x > v)
            BY <3>fr, <3>g, NoAdvAbove
        <3>7. \A x \in Vers : \A m \in sa[x] : ~(x > v)
            BY <3>fr, <3>g, NoSaAbove
        <3>8. \A r \in released : r[3] \in Vers BY DEF RI
        <3>s. \A x \in Vers : \A mm \in sa[x] : mm \in Witnesses BY <1>0 DEF TypeOK, Witnesses
        <3>9. CI'
            <4>1. ASSUME NEW r \in released', NEW h \in Members[r[3]] \cap Honest
                  PROVE  r[3] \in adv'[h] /\ r \in tb'[r[3]][h]
                <5>0. h \in Witnesses BY DEF Witnesses
                <5>1. CASE r \in released
                    <6>1. r[3] \in adv[h] /\ r \in tb[r[3]][h] BY <5>1 DEF CI
                    <6>. QED BY <6>1, <5>0, <5>1, <3>2, <3>4, <3>8
                <5>2. CASE r = n
                    <6>1. h \in Members[v] \cap Honest BY <5>2, <3>n
                    <6>. QED BY <6>1, <5>0, <5>2, <3>n, <3>2, <3>4, <3>5
                <5>. QED BY <5>1, <5>2, <3>2
            <4>2. ASSUME NEW r \in released', NEW m \in Committee[r[3]] \cap Honest
                  PROVE  m \in sa'[r[3]] /\ r \in tbm'[r[3]][m]
                <5>0. m \in Witnesses BY DEF Witnesses
                <5>1. CASE r \in released
                    <6>1. m \in sa[r[3]] /\ r \in tbm[r[3]][m] BY <5>1 DEF CI
                    <6>. QED BY <6>1, <5>0, <5>1, <3>2, <3>4, <3>8
                <5>2. CASE r = n
                    <6>1. m \in Committee[v] \cap Honest BY <5>2, <3>n
                    <6>2. m \in sa[v] BY <6>1, <3>e DEF Entered
                    <6>. QED BY <6>1, <6>2, <5>0, <5>2, <3>n, <3>2, <3>4
                <5>. QED BY <5>1, <5>2, <3>2
            <4>3. ASSUME NEW r \in released', NEW x \in Vers, NEW w \in Honest, x > r[3], x \in adv'[w]
                  PROVE  r \in tb'[x][w]
                <5>0. w \in Witnesses BY DEF Witnesses
                <5>1. x \in adv[w] BY <4>3, <3>2
                <5>2. CASE r = n BY <5>2, <5>1, <4>3, <3>n, <3>6
                <5>3. CASE r \in released
                    <6>1. r \in tb[x][w] BY <5>1, <5>3, <4>3 DEF CI
                    <6>. QED BY <6>1, <5>0, <3>4
                <5>. QED BY <5>2, <5>3, <3>2
            <4>4. ASSUME NEW r \in released', NEW x \in Vers, NEW mm \in sa'[x], x > r[3]
                  PROVE  r \in tbm'[x][mm]
                <5>1. mm \in sa[x] BY <4>4, <3>2
                <5>2. CASE r = n BY <5>2, <5>1, <4>4, <3>n, <3>7
                <5>3. CASE r \in released
                    <6>1. r \in tbm[x][mm] BY <5>1, <5>3, <4>4 DEF CI
                    <6>. QED BY <6>1, <5>1, <3>s, <3>4
                <5>. QED BY <5>2, <5>3, <3>2
            <4>. QED BY <4>1, <4>2, <4>3, <4>4 DEF CI
        <3>. QED BY <3>3, <3>9
    <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4, <2>5 DEF LNext4
<1>. QED BY <1>u, <1>1

CInv == Inv /\ RI /\ Aux /\ EI /\ CT /\ CI

THEOREM CertRefines == LSpec4 => LSpec3
<1>1. LInit4 => CInv
    <2> SUFFICES ASSUME LInit4 PROVE CInv OBVIOUS
    <2>1. LInit2 BY DEF LInit4
    <2>2. EI /\ RI BY <2>1 DEF LInit2, LInit, EI, RI
    <2>3. Inv BY <2>1, InitInv DEF LInit2, LInit
    <2>4. Aux BY <2>1, AuxInit
    <2>. QED BY <2>2, <2>3, <2>4, CertInit DEF CInv
<1>2. CInv /\ [LNext4]_lvars4 => [LNext3]_lvars2 /\ CInv'
    <2> SUFFICES ASSUME CInv, [LNext4]_lvars4 PROVE [LNext3]_lvars2 /\ CInv' OBVIOUS
    <2>0. Inv /\ RI /\ Aux /\ EI /\ CT /\ CI BY DEF CInv
    <2>1. [LNext3]_lvars2 BY <2>0, CertStep
    <2>2. [LNext2]_lvars2 BY <2>0, <2>1, CodeStep
    <2>3. EI' BY <2>0, <2>1, EIStep
    <2>4. Aux' BY <2>0, <2>2, AuxStep
    <2>5. [LNext]_lvars
        <3>1. LNext2 => LNext BY Next2Refines
        <3>2. UNCHANGED lvars2 => UNCHANGED lvars BY DEF lvars2
        <3>. QED BY <2>2, <3>1, <3>2
    <2>6. RI' BY <2>0, <2>5, RIStep
    <2>7. [Next]_vars
        <3>1. LNext => [Next]_vars BY NextRefines
        <3>2. UNCHANGED lvars => UNCHANGED vars BY DEF lvars
        <3>. QED BY <2>5, <3>1, <3>2
    <2>8. Inv' BY <2>0, <2>7, NextInv
    <2>9. CT' /\ CI' BY <2>0, <2>8, CertInv
    <2>. QED BY <2>1, <2>3, <2>4, <2>6, <2>8, <2>9 DEF CInv
<1>3. LInit4 => LInit2 BY DEF LInit4
<1>. QED BY <1>1, <1>2, <1>3, PTL DEF LSpec4, LSpec3

THEOREM CertNeverSealed == LSpec4 => []ReleasedNeverSealed
BY CertRefines, CodeNeverSealed, PTL

THEOREM CertNoHonestVote == LSpec4 => []ReleasedNoHonestVote
BY CertRefines, CodeNoHonestVote, PTL

THEOREM CertNeverComplete == LSpec4 => []ReleasedNeverComplete
BY CertRefines, CodeNeverComplete, PTL
=============================================================================
