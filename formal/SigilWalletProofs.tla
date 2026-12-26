------------------------- MODULE SigilWalletProofs -------------------------
(***************************************************************************)
(* A machine-checked, UNBOUNDED proof of the safety of the wallet's guard  *)
(* (SPEC 4 rules 3, 3a and 3b: Wallet._bound_elsewhere), discharged by     *)
(* TLAPS, in the style of SigilProofs.tla.  formal/SigilWallet.tla checks  *)
(* the same guard with TLC on small instances; this module proves it for   *)
(* ARBITRARY numbers of honest and Byzantine members and transitions, with *)
(* n members, f = floor((n-1)/3), q = n - f and at most f Byzantine.       *)
(*                                                                         *)
(* One parcel, one generation g.  A transition u is held by the honest     *)
(* members that are bound to it or voted for it at g (hold[u], only ever   *)
(* growing, as votes are) and voted for by Byzantine members (bvote[u]).   *)
(* u is SEALED when q members voted for it.  The wallet signs u at some    *)
(* time (signed), the authorisation is live until it expires (live), and   *)
(* the wallet may RELEASE an expired one that no honest member held        *)
(* (released, SPEC 4 rule 3).                                              *)
(*                                                                         *)
(* THE GUARD.  To authorise t with no pledge the wallet asks every member  *)
(* for STATUS.  The adversary picks Silent (members that do not answer),   *)
(* what each member reports (Rep[m], tids other than t) and the evidence   *)
(* each report carries (Kind: "V" valid, "I" invalid, "U" none).  The      *)
(* wallet drops invalid reports (rule 3b) and signs only if every other    *)
(* report is of a released transition (rule 3a) or has no evidence (rule   *)
(* 3b, for a home whose charter declares evidence, SPEC 3.7), and the      *)
(* members that made such reports plus the silent ones number at most f.   *)
(*                                                                         *)
(* ASSUMPTIONS (everything the guard relies on, explicitly: Faithful):     *)
(*   F1  an honest member that answers reports every transition it holds; *)
(*   F2  an honest member's evidence is never invalid (it returns what it  *)
(*       verified when it bound);                                          *)
(*   F3  an honest member's report lacks evidence only for a SEALED        *)
(*       transition (a checkpointed record, SPEC 5.7; assumption (E) of    *)
(*       rule 3b: every honest member serves evidence), within the reply's  *)
(*       caps (SPEC 5.3: 64 distinct transitions read, 4 entries, the      *)
(*       member's own votes first), which only an owner that signed that    *)
(*       many transitions of the parcel, or a contested record, can fill;  *)
(*   F4  at most f members are silent (the premise of SPEC 4 rule 3a).     *)
(* Byzantine members report anything with any evidence.                    *)
(*                                                                         *)
(* PROVED (for all n, f):                                                  *)
(*   GuardSound   a passing guard means every other transition has at most *)
(*                f honest holders and is not sealed (TLC: GuardSound);    *)
(*   GuardNoLive  every honest member that answered and holds another     *)
(*                transition holds a RELEASED one (TLC: GuardNoLive);      *)
(*   UnpledgeSound  a released transition is never sealed, ever after,     *)
(*                (SpecUnpledgeSound; TLC: UnpledgeSound) in the machine   *)
(*                without ADOPT; and with ADOPT of a released binding       *)
(*                (a rotation or succession, SPEC 5.4: SpecRot) the two    *)
(*                guard theorems still hold, because they are properties   *)
(*                of the state and its count, not of the charter.          *)
(* NOT PROVED here, and why: that a seal never depends on the check        *)
(* (SigilProofs.tla Lemma 1 does), expiry arithmetic and clock skew        *)
(* (SigilExpiry.tla), and liveness of the second transition (rule 3a step  *)
(* 3: TLC only).                                                           *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, FiniteSetTheorems, TLAPS

CONSTANTS
    Honest,     \* honest members of the home
    Byz,        \* Byzantine members
    Tids        \* transitions that could consume the parcel at the generation

Members == Honest \cup Byz
N == Cardinality(Members)
F == (N - 1) \div 3          \* faults tolerated
Q == N - F                   \* quorum

ASSUME HonestByzDisjoint == Honest \cap Byz = {}
ASSUME HonestFinite == IsFiniteSet(Honest)
ASSUME ByzFinite    == IsFiniteSet(Byz)
ASSUME MembersNonempty == Members # {}
ASSUME FaultBound   == Cardinality(Byz) <= F

-----------------------------------------------------------------------------
LEMMA MembersFinite == IsFiniteSet(Members) /\ N \in Nat
BY HonestFinite, ByzFinite, FS_Union, FS_CardinalityType DEF Members, N

(* n >= 1 and f = floor((n-1)/3) give n >= 3f + 1, hence q = n - f >= 2f+1. *)
LEMMA Arith ==
    ASSUME NEW n \in Nat, n >= 1, NEW f \in Nat, f = (n - 1) \div 3
    PROVE  n >= 3 * f + 1
BY SMT

LEMMA FQ == F \in Nat /\ N >= 1 /\ N >= 3 * F + 1 /\ Q \in Nat /\ Q >= 2 * F + 1
<1>1. N \in Nat /\ N >= 1
    <2>1. IsFiniteSet(Members) /\ N \in Nat BY MembersFinite
    <2>2. N # 0 BY MembersNonempty, FS_EmptySet, MembersFinite DEF N
    <2>. QED BY <2>1, <2>2
<1>2. F \in Nat BY <1>1 DEF F
<1>3. N >= 3 * F + 1 BY <1>1, <1>2, Arith DEF F
<1>. QED BY <1>1, <1>2, <1>3 DEF Q

-----------------------------------------------------------------------------
VARIABLES
    hold,       \* hold[u] : honest members bound to u or having voted for u
    bvote,      \* bvote[u]: Byzantine members that voted for u
    live,       \* tids whose authorisation has not expired
    signed,     \* tids the wallet ever signed
    released    \* tids the wallet released (SPEC 4 rule 3)

vars == <<hold, bvote, live, signed, released>>

Sealed(u) == Cardinality(hold[u] \cup bvote[u]) >= Q

TypeOK ==
    /\ hold  \in [Tids -> SUBSET Honest]
    /\ bvote \in [Tids -> SUBSET Byz]
    /\ live \subseteq Tids /\ signed \subseteq Tids /\ released \subseteq Tids

(* Cardinality of a union of two finite sets is at most the sum.            *)
LEMMA UnionBound ==
    ASSUME NEW A, NEW B, IsFiniteSet(A), IsFiniteSet(B)
    PROVE  /\ IsFiniteSet(A \cup B)
           /\ Cardinality(A) \in Nat /\ Cardinality(B) \in Nat /\ Cardinality(A \cup B) \in Nat
           /\ Cardinality(A \cup B) <= Cardinality(A) + Cardinality(B)
<1>1. IsFiniteSet(A \cup B) /\ Cardinality(A \cup B) = Cardinality(A) + Cardinality(B) - Cardinality(A \cap B)
    BY FS_Union
<1>2. IsFiniteSet(A \cap B) /\ Cardinality(A \cap B) \in Nat BY FS_Intersection, FS_CardinalityType
<1>3. Cardinality(A) \in Nat /\ Cardinality(B) \in Nat /\ Cardinality(A \cup B) \in Nat
    BY <1>1, FS_CardinalityType
<1>. QED BY <1>1, <1>2, <1>3, SMT

(* A sealed transition has more than f honest holders.                     *)
LEMMA SealedHolders ==
    ASSUME TypeOK, NEW u \in Tids, Sealed(u)
    PROVE  Cardinality(hold[u]) >= F + 1
<1>1. IsFiniteSet(hold[u]) BY HonestFinite, FS_Subset DEF TypeOK
<1>2. IsFiniteSet(bvote[u]) BY ByzFinite, FS_Subset DEF TypeOK
<1>3. Cardinality(hold[u] \cup bvote[u]) <= Cardinality(hold[u]) + Cardinality(bvote[u])
    BY <1>1, <1>2, UnionBound
<1>4. Cardinality(bvote[u]) <= Cardinality(Byz) BY ByzFinite, FS_Subset DEF TypeOK
<1>5. Cardinality(hold[u]) \in Nat /\ Cardinality(bvote[u]) \in Nat /\ Cardinality(hold[u] \cup bvote[u]) \in Nat
    BY <1>1, <1>2, UnionBound
<1>6. Cardinality(Byz) \in Nat BY ByzFinite, FS_CardinalityType
<1>. QED BY <1>3, <1>4, <1>5, <1>6, FQ, FaultBound, SMT DEF Sealed

(* Fewer than q members can never seal: a transition with at most f honest *)
(* holders is not sealed.                                                  *)
LEMMA FewHoldersNotSealed ==
    ASSUME TypeOK, NEW u \in Tids, Cardinality(hold[u]) <= F
    PROVE  ~Sealed(u)
<1>1. IsFiniteSet(hold[u]) BY HonestFinite, FS_Subset DEF TypeOK
<1>2. IsFiniteSet(bvote[u]) BY ByzFinite, FS_Subset DEF TypeOK
<1>3. Cardinality(hold[u] \cup bvote[u]) <= Cardinality(hold[u]) + Cardinality(bvote[u])
    BY <1>1, <1>2, UnionBound
<1>4. Cardinality(bvote[u]) <= Cardinality(Byz) BY ByzFinite, FS_Subset DEF TypeOK
<1>5. Cardinality(hold[u]) \in Nat /\ Cardinality(bvote[u]) \in Nat /\ Cardinality(hold[u] \cup bvote[u]) \in Nat
    BY <1>1, <1>2, UnionBound
<1>6. Cardinality(Byz) \in Nat BY ByzFinite, FS_CardinalityType
<1>. QED BY <1>3, <1>4, <1>5, <1>6, FQ, FaultBound, SMT DEF Sealed

-----------------------------------------------------------------------------
(* The guard.  S: the silent members; Rep[m]: what m reports (tids other   *)
(* than t); Kind[<<m,u>>]: the evidence of m's report of u.                *)
Kinds == {"V", "I", "U"}
\* The (member, tid) pairs that carry a report, and what evidence each has.
PairsOf(Rep) == UNION {{<<m, u>> : u \in Rep[m]} : m \in Members}

Rp(S, Rep, Kind, m) == {u \in Rep[m] : Kind[<<m, u>>] # "I"}      \* reports not dropped
Reporters(S, Rep, Kind) == {m \in Members \ S : Rp(S, Rep, Kind, m) # {}}

Passes(S, Rep, Kind) ==
    \/ Reporters(S, Rep, Kind) = {}
    \/ /\ \A m \in Members \ S : \A u \in Rp(S, Rep, Kind, m) : Kind[<<m, u>>] = "U" \/ u \in released
       /\ Cardinality(Reporters(S, Rep, Kind)) + Cardinality(S) <= F

(* F1-F4 and the shape of the adversary's choice.                          *)
Faithful(t, S, Rep, Kind) ==
    /\ S \subseteq Members /\ Cardinality(S) <= F                              \* F4
    /\ Rep \in [Members -> SUBSET (Tids \ {t})]
    /\ Kind \in [PairsOf(Rep) -> Kinds]
    /\ \A w \in Honest \ S : \A u \in Tids \ {t} : w \in hold[u] => u \in Rep[w]   \* F1
    /\ \A w \in Honest : \A u \in Rep[w] :
          /\ Kind[<<w, u>>] # "I"                                              \* F2
          /\ Kind[<<w, u>>] = "U" => Sealed(u)                                 \* F3

THEOREM GuardSound ==
    ASSUME TypeOK, NEW t \in Tids, NEW S, NEW Rep, NEW Kind,
           Faithful(t, S, Rep, Kind), Passes(S, Rep, Kind)
    PROVE  \A u \in Tids \ {t} : Cardinality(hold[u]) <= F /\ ~Sealed(u)
<1> SUFFICES ASSUME NEW u \in Tids \ {t} PROVE Cardinality(hold[u]) <= F
    BY FewHoldersNotSealed
<1>0. IsFiniteSet(S) /\ Cardinality(S) \in Nat
    BY MembersFinite, FS_Subset, FS_CardinalityType DEF Faithful
<1>1. hold[u] \subseteq S \cup Reporters(S, Rep, Kind)
    <2> SUFFICES ASSUME NEW w \in hold[u] PROVE w \in S \cup Reporters(S, Rep, Kind) OBVIOUS
    <2>1. w \in Honest BY DEF TypeOK
    <2>2. CASE w \in S BY <2>2
    <2>3. CASE w \notin S
        <3>1. u \in Rep[w] BY <2>1, <2>3 DEF Faithful
        <3>2. Kind[<<w, u>>] # "I" BY <2>1, <3>1 DEF Faithful
        <3>3. u \in Rp(S, Rep, Kind, w) BY <3>1, <3>2 DEF Rp
        <3>4. w \in Members BY <2>1 DEF Members
        <3>. QED BY <3>3, <3>4, <2>3 DEF Reporters
    <2>. QED BY <2>2, <2>3
<1>2. IsFiniteSet(Reporters(S, Rep, Kind)) /\ Cardinality(Reporters(S, Rep, Kind)) \in Nat
    BY MembersFinite, FS_Subset, FS_CardinalityType DEF Reporters
<1>3. Cardinality(S \cup Reporters(S, Rep, Kind)) <= F
    <2>1. CASE Reporters(S, Rep, Kind) = {}
        BY <2>1 DEF Faithful
    <2>2. CASE Reporters(S, Rep, Kind) # {}
        <3>1. Cardinality(Reporters(S, Rep, Kind)) + Cardinality(S) <= F BY <2>2 DEF Passes
        <3>2. Cardinality(S \cup Reporters(S, Rep, Kind)) <= Cardinality(S) + Cardinality(Reporters(S, Rep, Kind))
            BY <1>0, <1>2, UnionBound
        <3>3. Cardinality(S \cup Reporters(S, Rep, Kind)) \in Nat
            BY <1>0, <1>2, UnionBound
        <3>. QED BY <3>1, <3>2, <3>3, <1>0, <1>2, FQ, SMT
    <2>. QED BY <2>1, <2>2
<1>4. IsFiniteSet(S \cup Reporters(S, Rep, Kind)) BY <1>0, <1>2, UnionBound
<1>5. IsFiniteSet(hold[u]) BY HonestFinite, FS_Subset DEF TypeOK
<1>6. Cardinality(hold[u]) <= Cardinality(S \cup Reporters(S, Rep, Kind)) BY <1>1, <1>4, FS_Subset
<1>7. Cardinality(hold[u]) \in Nat /\ Cardinality(S \cup Reporters(S, Rep, Kind)) \in Nat
    BY <1>4, <1>5, FS_CardinalityType
<1>. QED BY <1>3, <1>6, <1>7, FQ, SMT

(* SPEC 4 rule 3a/3b, GuardNoLive: with the record of releases kept, an    *)
(* honest member that answered and still holds another transition holds a   *)
(* released one.                                                           *)
THEOREM GuardNoLive ==
    ASSUME TypeOK, NEW t \in Tids, NEW S, NEW Rep, NEW Kind,
           Faithful(t, S, Rep, Kind), Passes(S, Rep, Kind)
    PROVE  \A u \in Tids \ {t} : \A w \in hold[u] \ S : u \in released
<1> SUFFICES ASSUME NEW u \in Tids \ {t}, NEW w \in hold[u] \ S PROVE u \in released OBVIOUS
<1>1. w \in Honest BY DEF TypeOK
<1>2. u \in Rep[w] BY <1>1 DEF Faithful
<1>3. Kind[<<w, u>>] # "I" BY <1>1, <1>2 DEF Faithful
<1>4. u \in Rp(S, Rep, Kind, w) BY <1>2, <1>3 DEF Rp
<1>5. w \in Members BY <1>1 DEF Members
<1>6. w \in Reporters(S, Rep, Kind) BY <1>4, <1>5 DEF Reporters
<1>7. Reporters(S, Rep, Kind) # {} BY <1>6
<1>8. Kind[<<w, u>>] = "U" \/ u \in released
    BY <1>4, <1>5, <1>7 DEF Passes
<1>9. ~Sealed(u) BY GuardSound
<1>. QED BY <1>1, <1>2, <1>3, <1>8, <1>9 DEF Faithful

-----------------------------------------------------------------------------
(* The machine: members bind, vote and are released; authorisations expire; *)
(* the wallet signs and releases.  Rot adds ADOPT (SPEC 5.4), which may     *)
(* hand honest members a released binding.                                  *)
Init ==
    /\ hold  = [u \in Tids |-> {}]
    /\ bvote = [u \in Tids |-> {}]
    /\ live = {} /\ signed = {} /\ released = {}

\* SPEC 5.1 step 4: an honest member binds an unexpired authorisation, one transition per generation.
Bind(w, u) ==
    /\ w \in Honest /\ u \in live
    /\ \A v \in Tids : v # u => w \notin hold[v]
    /\ hold' = [hold EXCEPT ![u] = @ \cup {w}]
    /\ UNCHANGED <<bvote, live, signed, released>>

\* SPEC 5.1 step 4a, the evidence of a late bind: a seal of u (q members voted for it).  LateOK is its own
\* operator so that the mutants (MC_walletp_late_*_mutant.cfg) can weaken it.
LateOK(u) == Sealed(u)

\* SPEC 5.1 step 4a: an honest member that holds nothing at this generation binds an EXPIRED authorisation
\* of u when the request carries a seal of u.  (Not live: a live one binds by Bind.)
LateBind(w, u) ==
    /\ w \in Honest /\ u \in Tids /\ u \notin live
    /\ \A v \in Tids : v # u => w \notin hold[v]
    /\ LateOK(u)
    /\ hold' = [hold EXCEPT ![u] = @ \cup {w}]
    /\ UNCHANGED <<bvote, live, signed, released>>

ByzVote(b, u) ==
    /\ b \in Byz /\ u \in Tids
    /\ bvote' = [bvote EXCEPT ![u] = @ \cup {b}]
    /\ UNCHANGED <<hold, live, signed, released>>

Expire(u) ==
    /\ u \in live
    /\ live' = live \ {u}
    /\ UNCHANGED <<hold, bvote, signed, released>>

\* Wallet.authorise: signing (again) makes the transition live and no longer released.
Sign(t) ==
    /\ t \in Tids
    /\ signed' = signed \cup {t} /\ live' = live \cup {t} /\ released' = released \ {t}
    /\ UNCHANGED <<hold, bvote>>

\* Wallet.unpledge_if_unbound: past expiry and no honest member holds it (every member answered).
Release(u) ==
    /\ u \in signed /\ u \notin live /\ hold[u] = {}
    /\ released' = released \cup {u}
    /\ UNCHANGED <<hold, bvote, live, signed>>

\* The guarded signing: Sign(t) when the guard passes for some choice of the adversary.
GuardedSign(t) ==
    /\ \E S \in SUBSET Members : \E Rep \in [Members -> SUBSET (Tids \ {t})] : \E Kind \in [PairsOf(Rep) -> Kinds] :
          Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind)
    /\ Sign(t)

\* SPEC 5.4 ADOPT of a released binding from the evidence of a faulty member: any honest members.
Inherit(S, u) ==
    /\ u \in released /\ S \subseteq Honest
    /\ hold' = [hold EXCEPT ![u] = @ \cup S]
    /\ UNCHANGED <<bvote, live, signed, released>>

Next ==
    \/ \E w \in Honest, u \in Tids : Bind(w, u) \/ LateBind(w, u)
    \/ \E b \in Byz, u \in Tids : ByzVote(b, u)
    \/ \E u \in Tids : Expire(u) \/ Release(u)
    \/ \E t \in Tids : GuardedSign(t)
NextRot == Next \/ \E S \in SUBSET Honest, u \in Tids : Inherit(S, u)

Spec    == Init /\ [][Next]_vars
SpecRot == Init /\ [][NextRot]_vars

(* A released transition has no honest holder and is not live.             *)
Inv ==
    /\ TypeOK
    /\ released \cap live = {}
    /\ \A u \in released : hold[u] = {}

LEMMA InitInv == Init => Inv
BY DEF Init, Inv, TypeOK

LEMMA NextInv == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
<1>1. CASE UNCHANGED vars BY <1>1 DEF Inv, TypeOK, vars
<1>2. CASE \E w \in Honest, u \in Tids : Bind(w, u)
    <2> SUFFICES ASSUME NEW w \in Honest, NEW u \in Tids, Bind(w, u) PROVE Inv' BY <1>2
    <2>1. TypeOK' BY DEF Inv, TypeOK, Bind
    <2>2. released' \cap live' = {} BY DEF Inv, Bind
    <2>3. \A v \in released' : hold'[v] = {}
        <3> SUFFICES ASSUME NEW v \in released' PROVE hold'[v] = {} OBVIOUS
        <3>1. v \in released BY DEF Bind
        <3>2. v # u BY <3>1 DEF Inv, Bind
        <3>3. hold'[v] = hold[v] BY <3>2 DEF Bind, Inv, TypeOK
        <3>. QED BY <3>1, <3>3 DEF Inv
    <2>. QED BY <2>1, <2>2, <2>3 DEF Inv
<1>2b. CASE \E w \in Honest, u \in Tids : LateBind(w, u)
    <2> SUFFICES ASSUME NEW w \in Honest, NEW u \in Tids, LateBind(w, u) PROVE Inv' BY <1>2b
    <2>1. TypeOK' BY DEF Inv, TypeOK, LateBind
    <2>2. released' \cap live' = {} BY DEF Inv, LateBind
    \* The seal in the evidence has more than f honest holders, so u was never released (a released one has none).
    <2>3. u \notin released
        <3> SUFFICES ASSUME u \in released PROVE FALSE OBVIOUS
        <3>1. hold[u] = {} BY DEF Inv
        <3>2. Cardinality(hold[u]) = 0 BY <3>1, FS_EmptySet
        <3>3. ~Sealed(u) BY <3>2, FewHoldersNotSealed, FQ DEF Inv
        <3>. QED BY <3>3 DEF LateBind, LateOK
    <2>4. \A v \in released' : hold'[v] = {}
        <3> SUFFICES ASSUME NEW v \in released' PROVE hold'[v] = {} OBVIOUS
        <3>1. v \in released BY DEF LateBind
        <3>2. v # u BY <3>1, <2>3
        <3>3. hold'[v] = hold[v] BY <3>2 DEF LateBind, Inv, TypeOK
        <3>. QED BY <3>1, <3>3 DEF Inv
    <2>. QED BY <2>1, <2>2, <2>4 DEF Inv
<1>3. CASE \E b \in Byz, u \in Tids : ByzVote(b, u)
    <2> SUFFICES ASSUME NEW b \in Byz, NEW u \in Tids, ByzVote(b, u) PROVE Inv' BY <1>3
    <2>1. TypeOK' BY DEF Inv, TypeOK, ByzVote
    <2>. QED BY <2>1 DEF Inv, ByzVote
<1>4. CASE \E u \in Tids : Expire(u)
    <2> SUFFICES ASSUME NEW u \in Tids, Expire(u) PROVE Inv' BY <1>4
    <2>1. TypeOK' BY DEF Inv, TypeOK, Expire
    <2>. QED BY <2>1 DEF Inv, Expire
<1>5. CASE \E u \in Tids : Release(u)
    <2> SUFFICES ASSUME NEW u \in Tids, Release(u) PROVE Inv' BY <1>5
    <2>1. TypeOK' BY DEF Inv, TypeOK, Release
    <2>. QED BY <2>1 DEF Inv, Release
<1>6. CASE \E t \in Tids : GuardedSign(t)
    <2> SUFFICES ASSUME NEW t \in Tids, GuardedSign(t) PROVE Inv' BY <1>6
    <2>1. Sign(t) BY DEF GuardedSign
    <2>2. TypeOK' BY <2>1 DEF Inv, TypeOK, Sign
    <2>3. released' \cap live' = {} BY <2>1 DEF Inv, Sign
    <2>4. \A v \in released' : hold'[v] = {} BY <2>1 DEF Inv, Sign
    <2>. QED BY <2>2, <2>3, <2>4 DEF Inv
<1>. QED BY <1>1, <1>2, <1>2b, <1>3, <1>4, <1>5, <1>6 DEF Next

THEOREM SpecInv == Spec => []Inv
<1>1. Init => Inv BY InitInv
<1>2. Inv /\ [Next]_vars => Inv' BY NextInv
<1>. QED BY <1>1, <1>2, PTL DEF Spec

(* SPEC 4 rule 3, UnpledgeSound: a pledge released on expiry is never sealed, ever after. *)
THEOREM Inv_UnpledgeSound == Inv => \A u \in released : ~Sealed(u)
<1> SUFFICES ASSUME Inv, NEW u \in released PROVE ~Sealed(u) OBVIOUS
<1>1. u \in Tids BY DEF Inv, TypeOK
<1>2. hold[u] = {} BY DEF Inv
<1>3. Cardinality(hold[u]) = 0 BY <1>2, FS_EmptySet
<1>. QED BY <1>1, <1>3, FewHoldersNotSealed, FQ DEF Inv

THEOREM SpecUnpledgeSound == Spec => [](\A u \in released : ~Sealed(u))
<1>1. Inv => \A u \in released : ~Sealed(u) BY Inv_UnpledgeSound
<1>. QED BY <1>1, SpecInv, PTL

(* With ADOPT the guard theorems still hold in every reachable state: they *)
(* need only the type invariant, which ADOPT keeps.                         *)
LEMMA NextRotTypeOK == TypeOK /\ [NextRot]_vars => TypeOK'
<1> SUFFICES ASSUME TypeOK, [NextRot]_vars PROVE TypeOK' OBVIOUS
<1>1. CASE UNCHANGED vars BY <1>1 DEF TypeOK, vars
<1>2. CASE Next
    <2>1. CASE \E w \in Honest, u \in Tids : Bind(w, u) \/ LateBind(w, u) BY <2>1 DEF TypeOK, Bind, LateBind
    <2>2. CASE \E b \in Byz, u \in Tids : ByzVote(b, u) BY <2>2 DEF TypeOK, ByzVote
    <2>3. CASE \E u \in Tids : Expire(u) BY <2>3 DEF TypeOK, Expire
    <2>4. CASE \E u \in Tids : Release(u) BY <2>4 DEF TypeOK, Release
    <2>5. CASE \E t \in Tids : GuardedSign(t) BY <2>5 DEF TypeOK, GuardedSign, Sign
    <2>. QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1>3. CASE \E S \in SUBSET Honest, u \in Tids : Inherit(S, u) BY <1>3 DEF TypeOK, Inherit
<1>. QED BY <1>1, <1>2, <1>3 DEF NextRot

THEOREM SpecRotTypeOK == SpecRot => []TypeOK
<1>1. Init => TypeOK BY DEF Init, TypeOK
<1>. QED BY <1>1, NextRotTypeOK, PTL DEF SpecRot

THEOREM SpecRotGuardSound ==
    SpecRot => [](\A t \in Tids : \A S, Rep, Kind :
                    (Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind))
                       => \A u \in Tids \ {t} : Cardinality(hold[u]) <= F /\ ~Sealed(u))
<1>1. TypeOK => \A t \in Tids : \A S, Rep, Kind :
                    (Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind))
                       => \A u \in Tids \ {t} : Cardinality(hold[u]) <= F /\ ~Sealed(u)
    BY GuardSound
<1>. QED BY <1>1, SpecRotTypeOK, PTL

THEOREM SpecRotGuardNoLive ==
    SpecRot => [](\A t \in Tids : \A S, Rep, Kind :
                    (Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind))
                       => \A u \in Tids \ {t} : \A w \in hold[u] \ S : u \in released)
<1>1. TypeOK => \A t \in Tids : \A S, Rep, Kind :
                    (Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind))
                       => \A u \in Tids \ {t} : \A w \in hold[u] \ S : u \in released
    BY GuardNoLive
<1>. QED BY <1>1, SpecRotTypeOK, PTL
=============================================================================
