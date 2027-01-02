------------------------------ MODULE MC_lroth -------------------------------
(* RELEASE CERTIFICATES AND AN ADOPTER OF A SUPERSEDED VERSION (SPEC 5.8),  *)
(* configs MC_lroth*.cfg, TLC only.                                        *)
(*                                                                         *)
(*   v0 = {a,b,c,z} (z Byzantine, f = 1) -> v1 = M1, committee K1 -> v2 = M2 *)
(*   one coin; u1, u2 and t spend it at generation 0.                       *)
(*                                                                         *)
(* THE DEFECT.  a votes u1, b votes u2, z votes u1: a valid death proof of *)
(* t.  A member of v1 that adopts holding u1 never votes t.  But v1 may be *)
(* succeeded before it adopts: v2 holds u2 and t only, so its members      *)
(* truthfully certify u1 ("nobody in this version or a later one held      *)
(* it"), and a late adopter of v1 that applies that certificate drops u1,  *)
(* is unbound, and votes t on mirror acks the committee signed before it   *)
(* was fenced.  t is sealed although it has a death proof.                 *)
(*                                                                         *)
(* THE RULE (EarlierOnly): a certificate drops a binding only for an       *)
(* adopter, or a standby member entering, of a version STRICTLY LATER than *)
(* the certificate's own.  Every certificate is still carried, and still   *)
(* vetoes, whatever its version.  Under THE RULE BEFORE (Applies <-        *)
(* AnyVersion) MC_lroth_anyversion_mutant.cfg refutes DeathProofsSound.    *)
(* The MC_lrot* instances before these did not reach this trace.           *)
(*                                                                         *)
(* FREE MACHINE (MSpec): from the split vote of a and b (t may still be   *)
(* voted while it is live), any votes, freezes, mirrors, fences, releases,    *)
(* certificates of any version and any of the three transitions (each      *)
(* stored by all its signers at once); any adopting or standby quorum, by rotation or     *)
(* succession, showing or withholding any final certificate.               *)
(* GUIDED MACHINE (GSpec): the steps of the defect's trace in any order,   *)
(* for a v1 of four members, of which Old run the rule before (InGNext     *)
(* checks each step is a step of the free machine's kind).                 *)
(***************************************************************************)
EXTENDS MC_lrotc

CONSTANTS a, b, c, d, e, g, m, p, z, u1, u2, t, Old

HTids == {u1, u2, t}
HHdr  == [x \in HTids |-> {<<"s", 0>>}]

(* ---- the rule: may a certificate of version cv drop in version v? ------ *)
EarlierOnly(cv, v) == cv < v
AtMost(cv, v)      == cv <= v           \* own version too: no such certificate exists for an honest adopter
AnyVersion(cv, v)  == TRUE              \* THE RULE BEFORE
Never(cv, v)       == FALSE             \* nothing drops: the stopgap
Applies(cv, v) == EarlierOnly(cv, v)
\* members in Old run a build from before this rule
May(w, cv, v) == IF w \in Old THEN TRUE ELSE Applies(cv, v)

(* ADOPT and STANDBY.  C: the certificates the evidence carries; K: the final ones shown.  A key that *)
(* served an earlier version also keeps the certificates it stored there (witness.adopt, prior).     *)
NoSealsH == [s \in Sigils |-> {}]
Applied(w, v, K) == {x \in K : May(w, x[3], v)}
Prior(w) == UNION { tb[u][w] : u \in Vers }

HAdoptWith(w, v, E, ED, K, C) ==
    \E NG \in [Sigils -> G] :
        /\ AdoptCore(w, v, Void(E, Applied(w, v, K), NoSealsH, ED), ED, NoSealsH, NG)
        /\ tb' = [tb EXCEPT ![v][w] = @ \cup C \cup Trip(K) \cup Prior(w)]
        /\ voided' = voided \cup Voids(E, Applied(w, v, K), NoSealsH, ED)
        /\ UNCHANGED <<live, released, rd, tbm, certs>>

HStandbyWith(x, v, E, K, C) ==
    LET ED == [s \in Sigils |-> {}] IN
    /\ StandbyCore(x, v, Void(E, Applied(x, v, K), NoSealsH, ED))
    /\ tbm' = [tbm EXCEPT ![v][x] = @ \cup C \cup Trip(K)]
    /\ voided' = voided \cup Voids(E, Applied(x, v, K), NoSealsH, ED)
    /\ UNCHANGED <<live, released, rd, tb, certs>>

(* a quorum with the faulty member in it may add one binding of the sigil *)
AddOne(F) == {[s \in Sigils |-> {}]}
             \cup (IF z \in F THEN {[s \in Sigils |-> {<<0, x>>}] : x \in Tids} ELSE {})
Quorumed(v) == {F \in SUBSET Members[v] : Cardinality(F) >= Quorum[v]}
KQuorumed(v) == {F \in SUBSET Committee[v] : Cardinality(F) >= KQuorum[v]}
Dead_(F, v) == [s \in Sigils |-> UNION { sd[v][h][s] : h \in F \cap Honest }]

HAdoptR(w, v, F) ==                                   \* after a rotation of v - 1
    /\ v \notin adv[w] /\ F \cap Honest \subseteq fr[v - 1]
    /\ \E XB \in AddOne(F), K \in Shown(F) :
         HAdoptWith(w, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)], Dead_(F, v - 1), K, TbB(v - 1, F))

HAdoptS(w, v, F) ==                                   \* after a succession of v - 1
    /\ v \notin adv[w] /\ HasSucc(v - 1) /\ F \cap Honest \subseteq fz[v - 1]
    /\ \E XB \in AddOne(F), K \in Shown(F) :
         HAdoptWith(w, v, [s \in Sigils |-> EvM(v - 1, F, XB, s)], [s \in Sigils |-> {}], K, TbM(v - 1, F))

HStandby(x, v, F) ==                                  \* STANDBY of v >= 1 from a freezing quorum of v - 1
    /\ F \cap Honest \subseteq fr[v - 1]
    /\ \E XB \in AddOne(F), K \in Shown(F) :
         HStandbyWith(x, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)], K, TbB(v - 1, F))

HKeep == UNCHANGED <<rd, tb, tbm, certs, voided>>

(* a certificate signed and stored by every signer in one step: partial, late and missing stores are *)
(* MC_lrotc.tla's and MC_lrotd.tla's                                                                  *)
CertifyStored(x, v) ==
    /\ Expired(x)
    /\ \A c1 \in certs : <<c1[1], c1[2], c1[3]>> # <<x, "s", v>>
    /\ \A w \in Members[v] \cap Honest : SignerOK(w, v, "s", x)
    /\ \A y \in Committee[v] \cap Honest : StandbySignerOK(y, v, "s", x)
    /\ certs' = certs \cup {<<x, "s", v, Committee[v]>>}
    /\ tb' = [tb EXCEPT ![v] = [w \in Honest |->
                  IF w \in Members[v] THEN @[w] \cup {<<x, "s", v>>} ELSE @[w]]]
    /\ tbm' = [tbm EXCEPT ![v] = [y \in Honest |->
                  IF y \in Committee[v] THEN @[y] \cup {<<x, "s", v>>} ELSE @[y]]]
    /\ UNCHANGED <<lvars2, voided>>

MNext ==
    \/ CPlain
    \/ \E v \in Vers \ {0} : \E w \in Members[v] \cap Honest :
           \/ \E F \in Quorumed(v - 1) : HAdoptR(w, v, F)
           \/ \E F \in KQuorumed(v - 1) : HAdoptS(w, v, F)
    \/ /\ \E x \in Honest : Standby0(x, [s \in Sigils |-> {}])
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ \E v \in Vers \ {0} : \E x \in Committee[v] \cap Honest : \E F \in Quorumed(v - 1) : HStandby(x, v, F)
    \/ \E x \in Tids, v \in Vers : CertifyStored(x, v)
(* From the split vote: a votes u1, b votes u2, both authorisations expire; then everything. *)
SplitStep ==
    /\ IF lg[a]["s"] = {} THEN SpendL(a, "s", u1)
       ELSE IF lg[b]["s"] = {} THEN SpendL(b, "s", u2)
       ELSE IF u1 \in live THEN Expire(u1)
       ELSE Expire(u2)
    /\ HKeep
Split == lg[a]["s"] # {} /\ lg[b]["s"] # {} /\ u1 \notin live /\ u2 \notin live
FNext == IF Split THEN MNext ELSE SplitStep
MSpec == CInit /\ [][FNext]_cvars

(* ---- the defect's steps, in any order ----------------------------------- *)
Adopters1 == M1 \cap Honest
Gv2 == CHOOSE w \in M2 : TRUE
GAdopt1(w) ==
    /\ 1 \notin adv[w] /\ {a, c} \subseteq fr[0]
    /\ \E K \in Shown({a, c, z}) :
         HAdoptWith(w, 1, [s \in Sigils |-> EvB(0, {a, c, z}, NoSealsH, s)],
                    [s \in Sigils |-> {}], K, TbB(0, {a, c, z}))
GNext ==
    \/ /\ \/ SpendL(a, "s", u1) \/ SpendL(b, "s", u2)
       /\ HKeep
    \/ /\ \E x \in {u1, u2} : Expire(x)
       /\ HKeep
    \/ /\ lg[a]["s"] # {} /\ lg[b]["s"] # {}
       /\ \E w \in {a, b, c} : Freeze(w)
       /\ UNCHANGED <<live, released>> /\ HKeep
    \/ HStandby(m, 1, {b, c, z})
    \/ /\ MirrorL2(m, 1, "s", <<0, t>>) /\ UNCHANGED <<live, released>> /\ HKeep
    \/ /\ Fence(m, 1) /\ UNCHANGED <<live, released>> /\ HKeep
    \/ HAdoptS(Gv2, 2, {m})
    \/ CertifyStored(u1, 2)
    \/ \E w \in Adopters1 : GAdopt1(w)
    \/ /\ \E w \in Adopters1 : ~Vetoed(tb[1][w], "s", t) /\ SpendL(w, "s", t)
       /\ HKeep
GSpec == CInit /\ [][GNext]_cvars
InGNext == [][MNext]_cvars

(* The deeper rule in its strongest form (cfg: SpendL <- DeeperSpendL): no vote in a version once a *)
(* later one exists. Not a rule a member could follow: it knows every version there is.            *)
DeeperSpendL(w, s, x) ==
    /\ ~\E y \in Vers, h \in Honest : y > kv[w] /\ y \in adv[h]
    /\ bnd[w][s] = x \/ x \in live
    /\ Spend(w, s, x)
    /\ UNCHANGED <<live, released>>

HSymmetry == Permutations({a, b, c}) \cup Permutations({u1, u2})

(* ---- probes: each must be VIOLATED (the situation is reached) ----------- *)
\* a late adopter of v1, after v2 exists, is shown a certificate of v2 and keeps u1
NoKeptUnderLaterCert ==
    ~\E w \in Adopters1 :
        /\ 1 \in adv[w] /\ <<0, u1>> \in hev[1][w]["s"]
        /\ <<u1, "s", 2>> \in tb[1][w]
\* a certificate of an earlier version still drops: a release moves the coin on
NoEarlierDrop == ~\E x \in voided : x[3] = t /\ \E w \in Members[2] \cap Honest : 2 \in adv[w]
\* t is sealed: liveness of the machine itself (v1 can seal)
NotSealedT == ~Sealed("s", 0, t)
=============================================================================
