------------------------------ MODULE MC_lrotm -------------------------------
(* RELEASE CERTIFICATES AND A DEAD TRANSITION WITH TWO INPUTS (SPEC 5.8),   *)
(* configs MC_lrotm*.cfg.                                                   *)
(*                                                                         *)
(* Ta spends s and s2; Tu spends s2 and Tr spends s.  Ta can be SEALED on  *)
(* s and still die (a seal of Tu on s2).  Members that then release s hold  *)
(* nothing of (s, 0, Ta).  A later handover drops the bind of (s, 0, Ta)    *)
(* under a final certificate unless its evidence holds a seal of it or A    *)
(* DEATH PROOF THE ADOPTER VERIFIES (witness.classify_evidence).  An        *)
(* adopter or standby member that does not know the charter the proof cites *)
(* (here s2's home) cannot verify it.  Blind: the members that cannot.      *)
(*                                                                         *)
(* THE RULE (NeverLogged): a member signs no certificate statement for a    *)
(* binding its own log has ever held, so no certificate names a transition  *)
(* that any version sealed, and nothing an adopter can or cannot verify     *)
(* matters.  Under THE RULE BEFORE (HistoryOK <- AnyHistory: a member signs *)
(* when it merely holds nothing now) the releasing members certify Ta, the  *)
(* certificate drops the SEALED bind at a blind member, Tr is bound at the  *)
(* generation Ta was sealed at, and the seal of Ta is then a valid death    *)
(* proof of the sealed Tr: Lemma 2 (DeathProofsSound) is lost, and with it  *)
(* an input of Tr can be spent twice (MC_lrotm_anyhistory*_mutant.cfg).     *)
(* Without certificates the same blind members keep Ta bound, which is safe *)
(* (MC_lrotm_nocert.cfg).                                                   *)
(* Standby members' mirror logs do carry release entries (succession.py     *)
(* enter); MC_lrotc's standby actions take none, so this module has its own *)
(* (md[v][m]: the deaths standby member m holds for v).                     *)
(*                                                                         *)
(*   v0 = {a,b,c,z} (z Byzantine, f = 1) -> v1 = {h} -> v2 = {k}, committee  *)
(*   {m} -> (succession) v3 = {p}                                           *)
(*                                                                         *)
(* MC_lrotm_old.cfg: v1 = {h, e}, h on a build of THE RULE BEFORE.  A       *)
(* certificate takes every member, so one upgraded member is enough.        *)
(*                                                                         *)
(* Narrowed to the order of the handovers; inside it every vote, release,   *)
(* quorum, certificate and store order.                                     *)
(***************************************************************************)
EXTENDS MC_lrotc

CONSTANTS a, b, c, e, h, k, m, p, z, ta, tu, tr, Blind

VARIABLE md
mvars == <<cvars, md>>

MTids == {ta, tu, tr}
MHdr  == [t \in MTids |-> CASE t = ta -> {<<"s", 0>>, <<"s2", 0>>}
                            [] t = tu -> {<<"s2", 0>>}
                            [] t = tr -> {<<"s", 0>>}]
MSigils == {"s", "s2"}
MVers4      == {0, 1, 2, 3}
MM0 == {a, b, c, z}
MMembers4   == [v \in MVers4 |-> CASE v = 0 -> MM0 [] v = 1 -> {h} [] v = 2 -> {k} [] v = 3 -> {p}]
MCommittee4 == [v \in MVers4 |-> IF v = 2 THEN {m} ELSE {}]
MQuorum4    == [v \in MVers4 |-> Q(MMembers4[v])]
MKQuorum4   == [v \in MVers4 |-> IF v = 2 THEN 1 ELSE 0]
\* v1 with a second member (MC_lrotm_old)
MMembers4two == [v \in MVers4 |-> IF v = 1 THEN {h, e} ELSE MMembers4[v]]
MQuorum4two  == [v \in MVers4 |-> Q(MMembers4two[v])]
\* MC_lrotm_old: h runs a build of THE RULE BEFORE, everyone else NeverLogged
OldH(w, s, bd) == w = h \/ NeverLogged(w, s, bd)
MNoCommittee4 == [v \in MVers4 |-> {}]        \* the rotation-only instance (MC_lrotm_blind, _anyhistory_mutant)
MNoKQuorum4   == [v \in MVers4 |-> 0]
MG == 0..3

NoMd == [v \in Vers |-> [w \in Witnesses |-> [s \in Sigils |-> {}]]]
MInit == CInit /\ md = NoMd

Deaths(v, F) == [s \in Sigils |-> UNION { sd[v][x][s] : x \in F \cap Honest }]
MDeaths(v, T) == [s \in Sigils |-> UNION { md[v][x][s] : x \in T \cap Honest }]
\* the deaths w verifies of those it is handed
Seen(w, ED) == IF w \in Blind THEN [s \in Sigils |-> {}] ELSE ED
NeverFinal(x) == FALSE                        \* no certificate is ever final (MC_lrotm_nocert)
NoSeals == [s \in Sigils |-> {}]

\* ADOPT after a rotation (w), from a quorum F of v - 1, showing any final certificates K.
MAdopt(w, v, F) ==
    /\ v \notin adv[w] /\ Cardinality(F) >= Quorum[v - 1] /\ F \cap Honest \subseteq fr[v - 1]
    /\ \E K \in Shown(F), NG \in [Sigils -> MG] :
         CAdoptWith(w, v, [s \in Sigils |-> EvB(v - 1, F, NoSeals, s)], Seen(w, Deaths(v - 1, F)),
                    NoSeals, NG, TbB(v - 1, F), K)
    /\ UNCHANGED md

\* ADOPT after a succession of v - 1: from the mirror logs of T, with the deaths they hold.
MAdoptS(w, v, T) ==
    /\ v \notin adv[w] /\ HasSucc(v - 1) /\ Cardinality(T) >= KQuorum[v - 1] /\ T \cap Honest \subseteq fz[v - 1]
    /\ \E K \in Shown(T), NG \in [Sigils -> MG] :
         CAdoptWith(w, v, [s \in Sigils |-> EvM(v - 1, T, NoSeals, s)], Seen(w, MDeaths(v - 1, T)),
                    NoSeals, NG, TbM(v - 1, T), K)
    /\ UNCHANGED md

\* STANDBY of x in v after a rotation: evidence and deaths of a freezing quorum.
MStandby(x, v, F) ==
    LET E == [s \in Sigils |-> EvB(v - 1, F, NoSeals, s)]
        ED == Seen(x, Deaths(v - 1, F))
    IN /\ Cardinality(F) >= Quorum[v - 1] /\ F \cap Honest \subseteq fr[v - 1]
       /\ \E K \in Shown(F) :
            /\ StandbyCore(x, v, Void(E, DropSet(TbB(v - 1, F), K), NoSeals, ED))
            /\ tbm' = [tbm EXCEPT ![v][x] = @ \cup CarrySet(TbB(v - 1, F) \cup Trip(K))]
            /\ voided' = voided \cup Voids(E, DropSet(TbB(v - 1, F), K), NoSeals, ED)
       /\ md' = [md EXCEPT ![v][x] = ED]
       /\ UNCHANGED <<live, released, rd, tb, certs>>

Plain(X) == X /\ UNCHANGED <<rd, tb, tbm, certs, voided, md>>
F0 == { F \in SUBSET MM0 : Cardinality(F) >= Quorum[0] }

MNext ==
    \/ Plain(\E w \in {a, b, c}, s \in Sigils, t \in {ta, tu} : SpendL(w, s, t))
    \/ Plain(\E w \in {a, b, c} : Release(w, "s") /\ UNCHANGED <<live, released>>)
    \/ Plain(Expire(ta))
    \/ Plain(\E w \in {a, b, c} : Freeze(w) /\ UNCHANGED <<live, released>>)
    \/ \E w \in Members[1], F \in F0 : MAdopt(w, 1, F)
    \/ /\ Certify(ta, "s", 1, Members[1], {}) /\ UNCHANGED md
    \/ /\ \E x \in certs, w \in Members[1] : StoreM(x, w)
       /\ UNCHANGED md
    \/ Plain(\E w \in Members[1] : Freeze(w) /\ UNCHANGED <<live, released>>)
    \/ MAdopt(k, 2, Members[1])
    \/ MStandby(m, 2, Members[1])
    \/ Plain(Fence(m, 2) /\ UNCHANGED <<live, released>>)
    \/ MAdoptS(p, 3, {m})
    \/ Plain(\E x \in {k, p} : SpendL(x, "s", tr))
MSpec == MInit /\ [][MNext]_mvars

\* what NeverLogged gives, and THE RULE BEFORE does not
NoDeadSealedCert == ~(Sealed("s", 0, ta) /\ \E x \in certs : Final(x))

\* probes of MSpec: each must be VIOLATED
NoFinalCert == ~\E x \in certs : Final(x)
NoSpentLate == ~(\E x \in votes : x.wit = p /\ x.trn = tr)
MSymmetry == Permutations({a, b, c})
=============================================================================
