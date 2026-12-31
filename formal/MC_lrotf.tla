------------------------------ MODULE MC_lrotf -------------------------------
(* RELEASE CERTIFICATES AND MEMBERS ON OLD DAEMONS (SPEC 5.8), configs      *)
(* MC_lrotf*.cfg: how many old members a version may have.                  *)
(*                                                                         *)
(* Three versions of four, one faulty key z in each (f = 1):                 *)
(*   v0 = {a,b,c,z} -> v1 = {d,e,g,z} -> v2 = {k,l,m,z}                      *)
(* Ta has expired and no honest key bound it (as FSpec of MC_lrotd.tla);     *)
(* Tb spends the same coin and is live.  An old member is honest and        *)
(* follows the rule its build had:                                          *)
(*   Old     the first certificate build (no RECEIPT): it signs UNHELD and  *)
(*           stores certificates, drops a bind on ANY certificate it is     *)
(*           handed (bare too), carries them, and has no veto;              *)
(*   OldPre  before certificates: it signs no UNHELD, drops no bind, keeps  *)
(*           no certificate and has no veto.                                *)
(* No certificate is final in a version that has an old member (a receipt   *)
(* is missing).  The wallet's rule is not modelled: any certificate the     *)
(* members allow may be made and shown.                                     *)
(*   P1 = OneSealAcrossVersions;  P2 = StoredNeverSealed (a certificate     *)
(*   every honest member of its version stored is never followed by a seal) *)
(***************************************************************************)
EXTENDS MC_lrotc

CONSTANTS a, b, c, d, e, g, k, l, m, z, ta, tb_, Old, OldPre

OTids == {ta, tb_}
OHdr  == [t \in OTids |-> {<<"s", 0>>}]
Added_(t) == [s \in Sigils |-> {<<0, t>>}]
Nothing   == [s \in Sigils |-> {}]
AddedOf(F) == IF z \in F THEN {Nothing, Added_(ta)} ELSE {Nothing}

OldFinal(x) == /\ Members[x[3]] \cap (Old \cup OldPre) = {}
               /\ \A w \in Members[x[3]] \cap Honest : <<x[1], x[2], x[3]>> \in tb[x[3]][w]
OldSignerOK(w, v, s, t) ==
    /\ w \notin OldPre
    /\ act[w] /\ kv[w] = v /\ ~frz[w]
    /\ ~Holds(w, s, GenOf(t, s), t)
OVetoed(w, s, t) == w \notin Old \cup OldPre /\ Vetoed(tb[kv[w]][w], s, t)

OInit == /\ votes = ByzVotes /\ InitRecords /\ live = {tb_} /\ released = {} /\ rd = {}
         /\ tb = NoCerts /\ tbm = NoCerts /\ certs = {} /\ voided = {}

OAdopt(w, v) ==
    \E F \in {Qu \in SUBSET Members[v - 1] : Cardinality(Qu) >= Quorum[v - 1]} :
    \E XB \in AddedOf(F) :
    \E K \in Shown(F) :
        LET E == [s \in Sigils |-> EvB(v - 1, F, XB, s)]
            C == TbB(v - 1, F)
            D == IF w \in Old THEN C \cup Trip(K) ELSE IF w \in OldPre THEN {} ELSE Trip(K)
        IN /\ v \notin adv[w] /\ F \cap Honest \subseteq fr[v - 1]
           /\ AdoptCore(w, v, Void(E, D, Nothing, Nothing), Nothing, Nothing, [s \in Sigils |-> 0])
           /\ tb' = IF w \in OldPre THEN tb ELSE [tb EXCEPT ![v][w] = @ \cup C \cup Trip(K)]
           /\ voided' = voided \cup Voids(E, D, Nothing, Nothing)
           /\ UNCHANGED <<live, released, rd, tbm, certs>>

M1h == {d, e, g}
M2h == {k, l, m}
ONext ==
    \/ Certify(ta, "s", 0, M0, {})
    \/ \E w \in M0 \cap Honest : <<ta, "s", 0>> \notin tb[0][w] /\ \E x \in certs : StoreM(x, w)
    \/ /\ \E w \in (M0 \cup M1) \cap Honest : Freeze(w)
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ \E w \in M1h : OAdopt(w, 1)
    \/ \E w \in M2h : OAdopt(w, 2)
    \/ /\ \E w \in M1h \cup M2h, t \in OTids : ~OVetoed(w, "s", t) /\ SpendL(w, "s", t)
       /\ UNCHANGED <<rd, tb, tbm, certs, voided>>
OSpec == OInit /\ [][ONext]_cvars

\* ---- probes: each must be VIOLATED ----
\* an old member of v2 carries no binding of Ta while v1 sealed it
NoSealThenOld == ~(\E w \in (Old \cup OldPre) \cap M2h : Sealed("s", 0, ta) /\ kv[w] = 2)
Olds == Old \cup OldPre
OSymmetry == Permutations({a, b, c}) \cup Permutations(M1h \ Olds) \cup Permutations(M2h \ Olds) \cup Permutations(M2h \cap Olds)
=============================================================================
