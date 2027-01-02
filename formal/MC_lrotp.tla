------------------------------ MODULE MC_lrotp -------------------------------
(* TLC instances of SigilLateRotAll.tla (configs MC_lrotp*.cfg): the machine *)
(* the TLAPS proof of "a released pledge is never sealed, by any version"    *)
(* is about, THREE versions, on the proved spec itself.                      *)
(*                                                                         *)
(*   v0 = {h1,h2,h3,z} (q = 3, z Byzantine with eager votes)  no committee  *)
(*   v1 = {h4}                                      committee K1 = {k1}     *)
(*   v2 = {k1}                                      no committee            *)
(* h3 may vote a transition while it is live and then freeze with the others;*)
(* v1's member h4 may adopt from a freezing quorum that leaves h3 out; the   *)
(* committee {k1} may enter standby late, with a quorum that has h3 in it    *)
(* (the leak SigilLateRotAll.tla's header describes), or mirror before it    *)
(* entered standby.  v1 is then succeeded by v2 = {k1}.                      *)
(*                                                                         *)
(* Only computability overrides, in the .cfg files (as in MC_succ.tla):      *)
(*   Nat <- G; NoTid, Contested, GenOf; GenOK / CandGenOK <- the exact       *)
(*   generation sigil/witness.py picks; ForgeBinds / ForgeDead / ForgeSeals   *)
(*   <- small sets of Byzantine evidence.                                    *)
(* Byzantine votes are eager (MCInit), a sound over-approximation, so        *)
(* ByzVote is left out of MCNext.                                           *)
(*                                                                         *)
(* THE CODE'S MACHINE (MCSpec3, MC_lrotp_code*.cfg): a standby member takes  *)
(* any freezing quorum's snapshots; the release waits (Entered).             *)
(*                                                                         *)
(* Mutations, by overriding one guard of the restricted machine:             *)
(*   EvOK        <- EvAny      a standby member takes any freezing quorum's  *)
(*                             snapshots after the release                   *)
(*   MirrorGate  <- GateAny    a member mirrors before it entered standby    *)
(*   ForgeOK     <- ForgeAny   a Byzantine signer adds the released binding  *)
(*                             to ADOPT evidence (with ForgeBinds <- ForgeT)  *)
(*   Entered     <- EnteredAny (MCSpec3) the release does not wait for the   *)
(*                             committee to stand by                         *)
(***************************************************************************)
EXTENDS SigilLateRotAll, TLC

CONSTANTS MaxGen, M0, M1, M2, K0, K1, K2

MCVers      == {0, 1, 2}
MCMembers   == [v \in MCVers |-> CASE v = 0 -> M0 [] v = 1 -> M1 [] v = 2 -> M2]
MCCommittee == [v \in MCVers |-> CASE v = 0 -> K0 [] v = 1 -> K1 [] v = 2 -> K2]
Q(S)        == Cardinality(S) - (Cardinality(S) - 1) \div 3
MCQuorum    == [v \in MCVers |-> Q(MCMembers[v])]
MCKQuorum   == [v \in MCVers |-> IF MCCommittee[v] = {} THEN 0 ELSE Q(MCCommittee[v])]
MaxQ == Q(M0)
G    == 0..(IF MaxGen + 1 > MaxQ THEN MaxGen + 1 ELSE MaxQ)

MCNoTid     == "none"
MCContested == "!contested"
MCGenOf(t, s) == CHOOSE g \in G : <<s, g>> \in Header[t]

Max(S) == IF S = {} THEN 0 ELSE CHOOSE m \in S : \A k \in S : k <= m

\* The generations sigil/witness.py picks (as in MC_succ.tla).
AdoptGen(EB, ED, O) ==
    Max({ IF b[2] \in ED THEN b[1] + 1 ELSE b[1] : b \in EB }
        \cup (IF Alive(EB, ED) = {} THEN { o[1] + 1 : o \in O } ELSE {}))
MCGenOK(EB, ED, O, ng) == ng = AdoptGen(EB, ED, O)
MCCandGenOK(g0, c, rest, O, ng) ==
    ng = Max({g0, c[1] + 1} \cup (IF rest = {} THEN { o[1] + 1 : o \in O } ELSE {}))

\* ---- Mutations (each must be caught) ----
EvAny(x, E)       == TRUE
GateAny(m, x)     == TRUE
ForgeAny(x, XB)   == TRUE
EnteredAny(v)     == TRUE

\* ---- Byzantine evidence ----
NoForgeB == { [s \in Sigils |-> {}] }
NoForgeD == { [s \in Sigils |-> {}] }
\* a Byzantine signer may add the binding <<0, Ta>> (the owner signed it)
ForgeT   == { [s \in Sigils |-> {}] } \cup { [s \in Sigils |-> {<<0, t>>}] : t \in Tids }
NoOrAllSeals == { [s \in Sigils |-> {}],
                  [s \in Sigils |-> { b \in G \X Tids : Sealed(s, b[1], b[2]) }] }

ByzVotes == { Vote(v, b, s, g, t) : v \in Vers, b \in Byz, s \in Sigils, g \in 0..MaxGen, t \in Tids }
MCInit == votes = ByzVotes /\ InitRecords /\ live = Tids /\ released = {} /\ rd = {}
          /\ tb = NoCerts /\ tbm = NoCerts     \* only MCSpec4 ever changes them

MCNext ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
       \/ HonestOther2
       \/ \E t \in Tids : Expire(t)
       \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
    /\ rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) }
    /\ UNCHANGED <<tb, tbm>>
MCSpec == MCInit /\ [][MCNext]_lvars2

MCNext3 ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
       \/ HonestOther2
       \/ StandbyAny
       \/ \E t \in Tids : Expire(t)
       \/ \E t \in Tids, s \in Sigils, v \in Vers : Unpledge(t, s, v)
    /\ \A r \in released' \ released : Entered(r[3])
    /\ rd' = rd \cup { r \in released' \ released : DeathProof(r[1]) }
    /\ UNCHANGED <<tb, tbm>>
MCSpec3 == MCInit /\ [][MCNext3]_lvars2

(* THE CERTIFICATE MACHINE (MCSpec4, MC_lrotp_cert*.cfg): LSpec4, no guard on what a Byzantine    *)
(* signer adds; the release certificates strip it.  Mutants: NoStrip (an adopter keeps what a     *)
(* certificate names) and NoCarry (a handover does not carry the certificates).                   *)
NoStrip(XB, C) == XB
NoCarry(x, F)  == {}
MCSpec4 == MCInit /\ [][LNext4]_lvars4
MCVers2     == {0, 1}       \* the CI instances: one handover
MCMembers2  == [v \in MCVers2 |-> IF v = 0 THEN M0 ELSE M1]
MCCommittee2 == [v \in MCVers2 |-> IF v = 0 THEN K0 ELSE K1]
MCQuorum2   == [v \in MCVers2 |-> Q(MCMembers2[v])]
MCKQuorum2  == [v \in MCVers2 |-> IF MCCommittee2[v] = {} THEN 0 ELSE Q(MCCommittee2[v])]

(* Instance E: one sigil s; one transition Ta (the pledge), or Ta and Tb.   *)
SigilsE == {"s"}
TidsE1  == {"Ta"}
HdrE1   == [t \in TidsE1 |-> {<<"s", 0>>}]
TidsE2  == {"Ta", "Tb"}
HdrE2   == [t \in TidsE2 |-> {<<"s", 0>>}]

\* v0's members that nobody else needs to tell apart.
MCSymmetry == Permutations({h \in M0 : h \in Honest} \ (M1 \cup M2 \cup K0 \cup K1 \cup K2))
=============================================================================
