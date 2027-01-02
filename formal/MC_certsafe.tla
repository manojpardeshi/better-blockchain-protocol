----------------------------- MODULE MC_certsafe -----------------------------
(* TLC instances of SigilCertSafety.tla, the spec the TLAPS proof of one    *)
(* seal per sigil with release certificates is about (the configs named     *)
(* MC_certsafe...).  TLC explores the PROVED spec: every action below is an *)
(* action of CNext with its quantifiers narrowed, so every behaviour is a   *)
(* behaviour of CSpec.  It re-checks the inductive invariant CInv and the   *)
(* theorems on reachable states, shows the spec reaches final certificates  *)
(* that drop bindings (the witness configs), and that each of the three     *)
(* rules of SPEC 5.8 is needed (the mutant configs override one definition):*)
(*   HistoryOK  <- AnyHistory   a member signs a receipt for a binding its  *)
(*                              log holds (no history rule)                 *)
(*   UnfrozenOK <- AnyFrozen    a frozen member signs one                   *)
(*   Older      <- AnyVersion   a certificate drops whatever its version    *)
(*                                                                         *)
(* NARROWED: ADOPT, STANDBY and the contested re-read drop either nothing   *)
(* or every Void entry; a handover carries exactly the honest snapshots'    *)
(* names; no bare certificate is stored on its own (Store only adds         *)
(* vetoes); forged evidence is empty; Byzantine votes only in MCByzVotes.   *)
EXTENDS SigilCertSafety, TLC

CONSTANTS MaxGen, NVers, M0, M1, M2, K0, K1, K2,
          h1, h2, h3, r1, r2, ta, tb, tc, u1, u2, tt, a, b, c, z, d, m, p

MCVers      == 0..(NVers - 1)
MCMembers   == [v \in MCVers |-> IF v = 0 THEN M0 ELSE IF v = 1 THEN M1 ELSE M2]
MCCommittee == [v \in MCVers |-> IF v = 0 THEN K0 ELSE IF v = 1 THEN K1 ELSE K2]
Q(S)        == Cardinality(S) - (Cardinality(S) - 1) \div 3
MCQuorum    == [v \in MCVers |-> Q(MCMembers[v])]
MCKQuorum   == [v \in MCVers |-> IF MCCommittee[v] = {} THEN 0 ELSE Q(MCCommittee[v])]
MaxQ == LET S == {MCQuorum[v] : v \in MCVers} IN CHOOSE x \in S : \A y \in S : y <= x
\* Nat is read as G: generations, quorum sizes and version numbers
Hi   == IF MaxGen + 1 > MaxQ THEN MaxGen + 1 ELSE MaxQ
G    == 0..(IF NVers > Hi THEN NVers ELSE Hi)

MCNoTid     == "none"
MCContested == "!contested"
MCGenOf(t, s) == CHOOSE g \in G : <<s, g>> \in Header[t]
Max(S) == IF S = {} THEN 0 ELSE CHOOSE x \in S : \A k \in S : k <= x
\* the generations sigil/witness.py picks, as in MC_succ.tla
AdoptGen(EB, ED, O) ==
    Max({ IF x[2] \in ED THEN x[1] + 1 ELSE x[1] : x \in EB }
        \cup (IF Alive(EB, ED) = {} THEN { o[1] + 1 : o \in O } ELSE {}))
MCGenOK(EB, ED, O, ng) == ng = AdoptGen(EB, ED, O)
MCCandGenOK(g0, cd, rest, O, ng) ==
    ng = Max({g0, cd[1] + 1} \cup (IF rest = {} THEN { o[1] + 1 : o \in O } ELSE {}))

(* ---- the instances' transitions ---------------------------------------- *)
\* ta spends both coins, tb the second, tc the first
PairSigils == {"s", "r"}
PairTids   == {ta, tb, tc}
PairHeader == [x \in PairTids |->
    IF x = ta THEN {<<"s", 0>>, <<"r", 0>>} ELSE IF x = tb THEN {<<"r", 0>>} ELSE {<<"s", 0>>}]
\* two transitions of one coin
OneSigil   == {"s"}
TwoTids    == {ta, tc}
TwoHeader  == [x \in TwoTids |-> {<<"s", 0>>}]
SplitTids  == {u1, u2, tt}
SplitHeader == [x \in SplitTids |-> {<<"s", 0>>}]

(* ---- the mutations ------------------------------------------------------ *)
AnyHistory(w, s, x) == TRUE
AnyFrozen(w)        == TRUE
AnyVersion(cv, v)   == TRUE

(* ---- the machine -------------------------------------------------------- *)
Binds    == (0..MaxGen) \X Tids
NoD      == [s \in Sigils |-> {}]
MaxD(v)  == [s \in Sigils |-> { x \in Binds : Void(v, s, x) }]
Drops(v) == {NoD, MaxD(v)}
Quorumed(v)  == { F \in SUBSET Members[v]   : Cardinality(F) >= Quorum[v] }
KQuorumed(v) == { T \in SUBSET Committee[v] : Cardinality(T) >= KQuorum[v] }
CarryF(v, F) == UNION { nsb[v][h] : h \in F \cap Honest }
CarryT(v, T) == UNION { nfm[v][x] : x \in T \cap Honest }

\* a quorum with a faulty member in it may show one binding that nobody held
Forged(F) == {NoD} \cup (IF F \cap Byz # {}
                         THEN { [s \in Sigils |-> {<<0, x>>}] : x \in Tids } ELSE {})
MCAdopt(w, v) ==
    \/ \E F \in Quorumed(v - 1), D \in Drops(v), NG \in [Sigils -> G] : \E XB \in Forged(F) :
           CAdopt(w, v, F, XB, [s \in Sigils |-> {}], NoD, NG, D, CarryF(v - 1, F))
    \/ \E T \in KQuorumed(v - 1), D \in Drops(v), NG \in [Sigils -> G] :
           CAdoptS(w, v, T, NoD, [s \in Sigils |-> {}], NoD, NG, D, CarryT(v - 1, T))
MCStandby(x, v) ==
    \/ \E F \in Quorumed(v - 1), D \in Drops(v) : \E XB \in Forged(F) :
           CStandbyR(x, v, F, XB, D, CarryF(v - 1, F))
    \/ \E T \in KQuorumed(v - 1), D \in Drops(v) : CStandbyS(x, v, T, NoD, D, CarryT(v - 1, T))

MCRecords ==
    \/ \E w \in Honest, s \in Sigils :
           \/ CRelease(w, s)
           \/ \E x \in cand[w][s], ng \in G : CReleaseCand(w, s, x, ng)
           \/ \E x \in cand[w][s] : CResolveContested(w, s, x)
           \/ \E x \in cand[w][s], D \in Drops(kv[w]) : CLoneSurvivor(w, s, x, D)
MCHonest ==
    \/ \E w \in Honest, s \in Sigils, x \in Tids : CSpend(w, s, x)
    \/ MCRecords
    \/ \E w \in Honest : CFreeze(w)
    \/ \E v \in Vers \ {0} : \E w \in Members[v] \cap Honest : MCAdopt(w, v)
    \/ \E x \in Honest, v \in Vers, s \in Sigils, y \in Binds : CMirrorAck(x, v, s, y)
    \/ \E x \in Honest, v \in Vers : CFence(x, v)
    \/ \E x \in Honest : CStandby0(x, NoD)
    \/ \E v \in Vers \ {0} : \E x \in Committee[v] \cap Honest : MCStandby(x, v)
    \/ \E w \in Honest, s \in Sigils, y \in Binds : Receipt(w, s, y)
    \/ \E v \in Vers : \E x \in Committee[v] \cap Honest, s \in Sigils, y \in Binds :
           ReceiptS(x, v, s, y)
MCByzVotes ==
    \E bk \in Byz, v \in Vers, s \in Sigils, x \in Tids : bk \in Members[v] /\ CByzVote(bk, v, s, 0, x)

MCNext == MCHonest \/ MCByzVotes
MCSpec == CInit /\ [][MCNext]_cvars

(* ---- the guided machine: an adopter of a superseded version ------------- *)
(* v0 = {a,b,c,z} (z Byzantine) -> v1 = {d}, committee {m} -> v2 = {p}; u1, *)
(* u2 and tt spend one coin.  a votes u1, b votes u2, z votes u1 (tt has a  *)
(* death proof); m enters standby from b and c, mirrors tt and fences; p    *)
(* adopts from m's mirror log, which never held u1, and receipts it; only   *)
(* then does d adopt.  The steps are CNext's, in any order.                 *)
GAdopt(w, v, F) ==
    \E D \in Drops(v), NG \in [Sigils -> G] :
        CAdopt(w, v, F, NoD, [s \in Sigils |-> {}], NoD, NG, D, CarryF(v - 1, F))
GNext ==
    \/ CSpend(a, "s", u1) \/ CSpend(b, "s", u2)
    \/ CByzVote(z, 0, "s", 0, u1)
    \/ \E w \in {a, b, c} : CFreeze(w)
    \/ \E D \in Drops(1) : CStandbyR(m, 1, {b, c, z}, NoD, D, CarryF(0, {b, c, z}))
    \/ CMirrorAck(m, 1, "s", <<0, tt>>)
    \/ CFence(m, 1)
    \/ \E D \in Drops(2), NG \in [Sigils -> G] :
           CAdoptS(p, 2, {m}, NoD, [s \in Sigils |-> {}], NoD, NG, D, CarryT(1, {m}))
    \/ Receipt(p, "s", <<0, u1>>)
    \/ GAdopt(d, 1, {a, c, z})
    \/ CSpend(d, "s", tt)
GSpec == CInit /\ [][GNext]_cvars

(* ---- probes: each must be VIOLATED (the situation is reached) ----------- *)
\* an adopter drops, under a final certificate, a binding its evidence holds
DropStep ==
    \E v \in Vers \ {0} : \E w \in Members[v] \cap Honest : \E F \in Quorumed(v - 1), NG \in [Sigils -> G] :
        \E XB \in Forged(F) :
            /\ CAdopt(w, v, F, XB, [s \in Sigils |-> {}], NoD, NG, MaxD(v), CarryF(v - 1, F))
            /\ \E s \in Sigils : \E y \in XB[s] : y \in MaxD(v)[s] /\ y \notin hev'[v][w][s]
NoDrop == [][~DropStep]_cvars
\* ... and the coin then moves: sealed in the later version to another transition
NoSealAfterDrop == ~\E v \in Vers, cv \in Vers, s \in Sigils, x \in Tids, y \in Tids :
              cv < v /\ x # y /\ Final(cv, <<s, <<0, x>>>>) /\ SealedIn(v, s, 0, y)
                  /\ \E bk \in Byz : HV(cv, bk, s, 0, x)
=====
