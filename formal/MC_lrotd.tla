------------------------------ MODULE MC_lrotd -------------------------------
(* RELEASE CERTIFICATES WITH A LATE ADOPTER, THREE VERSIONS AND A STORE    *)
(* THAT REACHES ONE MEMBER (SPEC 5.8), configs MC_lrotd*.cfg.              *)
(*                                                                         *)
(*   v0 = {a,b,c,z} -> v1 = {d,e,g,z} -> v2 = {k}; z Byzantine (f = 1), no  *)
(*   committees; Ta and Tb spend the same coin.                            *)
(*                                                                         *)
(* GSpec is MC_lrotc.tla narrowed to the steps of one double-seal trace (the *)
(* property InCNext checks that each is a step of CNext):                   *)
(*   1. Ta expires, never bound by an honest key.  a, b, c sign UNHELD.    *)
(*   2. d and e adopt v1 from the snapshots of {a,b,z}; z adds Ta.  They   *)
(*      hold Ta, vote it, and v1 SEALS it.                                 *)
(*   3. The certificate is stored at c only (LateStore: only after the     *)
(*      seal; otherwise at any time).                                      *)
(*   4. g adopts v1 from {a,c,z} and carries the certificate.              *)
(*   5. k adopts v2 from {d,g,z}: under the rule before, g's certificate   *)
(*      dropped Ta from d's log too.                                       *)
(*   6. k binds and seals Tb, which is still live.                         *)
(* Under the current rule the certificate is not final, so k inherits Ta.   *)
(* CSpec on the same members is the unguided machine (MC_lrotd.cfg).        *)
(***************************************************************************)
EXTENDS MC_lrotc

CONSTANTS a, b, c, d, e, g, k, z, ta, tb_, LateStore

DTids == {ta, tb_}
DHdr  == [t \in DTids |-> {<<"s", 0>>}]

Cert == <<ta, "s", 0, {}>>

GAdopt(w, v, F, XB) ==
    /\ w \in Honest /\ v \notin adv[w]
    /\ Cardinality(F) >= Quorum[v - 1]
    /\ F \cap Honest \subseteq fr[v - 1]
    /\ CAdoptWith(w, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)],
                  [s \in Sigils |-> UNION { sd[v - 1][h][s] : h \in F \cap Honest }],
                  [s \in Sigils |-> {}], [s \in Sigils |-> 0], TbB(v - 1, F), {})

Added_(t) == [s \in Sigils |-> {<<0, t>>}]
Nothing   == [s \in Sigils |-> {}]

GNext ==
    \/ /\ Expire(ta) /\ UNCHANGED <<rd, tb, tbm, certs, voided>>
    \/ Certify(ta, "s", 0, M0, {})
    \/ /\ LateStore => Sealed("s", 0, ta)
       /\ Cert \in certs /\ <<ta, "s", 0>> \notin tb[0][c]
       /\ StoreM(Cert, c)
    \/ /\ \E w \in {a, b, c} : (w = c => <<ta, "s", 0>> \in tb[0][c]) /\ Freeze(w)
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ GAdopt(d, 1, {a, b, z}, Added_(ta))
    \/ GAdopt(e, 1, {a, b, z}, Added_(ta))
    \/ GAdopt(g, 1, {a, c, z}, Added_(ta))
    \/ /\ \E w \in {d, e} : ~Vetoed(tb[1][w], "s", ta) /\ SpendL(w, "s", ta)
       /\ UNCHANGED <<rd, tb, tbm, certs, voided>>
    \/ /\ \E w \in {d, g} : Freeze(w)
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ GAdopt(k, 2, {d, g, z}, Nothing)
    \/ /\ SpendL(k, "s", tb_) /\ UNCHANGED <<rd, tb, tbm, certs, voided>>

DSymmetry == Permutations({a, b, c}) \cup Permutations({d, e, g})

(* THE FOCUSED MACHINE (FSpec, MC_lrotd.cfg): no scenario.  Ta has expired and no honest key bound it; *)
(* anything after that: any freeze order, any adopting quorum of v1 and v2, with or without z's        *)
(* addition, any final certificate shown or withheld, the certificate stored at any members in any    *)
(* order, or never.  Narrowed only in that the certificate is v0's, and Tb is bound in v2 (k).        *)
FInit == /\ votes = ByzVotes /\ InitRecords /\ live = {tb_} /\ released = {} /\ rd = {}
         /\ tb = NoCerts /\ tbm = NoCerts /\ certs = {} /\ voided = {}
AddedOf(F) == IF z \in F THEN {Nothing, Added_(ta)} ELSE {Nothing}
FAdopt(w, v) ==
    \E F \in {Qu \in SUBSET Members[v - 1] : Cardinality(Qu) >= Quorum[v - 1]} :
    \E XB \in AddedOf(F) :
    \E K \in Shown(F) :
        /\ v \notin adv[w] /\ F \cap Honest \subseteq fr[v - 1]
        /\ CAdoptWith(w, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)],
                      [s \in Sigils |-> {}], [s \in Sigils |-> {}], [s \in Sigils |-> 0], TbB(v - 1, F), K)
FNext ==
    \/ Certify(ta, "s", 0, M0, {})
    \/ \E w \in M0 \cap Honest : <<ta, "s", 0>> \notin tb[0][w] /\ \E x \in certs : StoreM(x, w)
    \/ /\ \E w \in (M0 \cup M1) \cap Honest : Freeze(w)
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ \E w \in {d, e, g} : FAdopt(w, 1)
    \/ /\ \E w \in {d, e, g} : ~Vetoed(tb[1][w], "s", ta) /\ SpendL(w, "s", ta)
       /\ UNCHANGED <<rd, tb, tbm, certs, voided>>
    \/ FAdopt(k, 2)
    \/ /\ \/ ~Vetoed(tb[2][k], "s", ta) /\ SpendL(k, "s", ta)
          \/ SpendL(k, "s", tb_)
       /\ UNCHANGED <<rd, tb, tbm, certs, voided>>
FSpec == FInit /\ [][FNext]_cvars

\* ---- probes of FSpec: each must be VIOLATED (the situation is reached) ----
\* v1 sealed Ta, a v1 member carries the certificate, and k serves v2: the double-seal shape.
NoAttackShape == ~(Sealed("s", 0, ta) /\ kv[k] = 2 /\ \E w \in {d, e, g} : <<ta, "s", 0>> \in tb[1][w])
\* A final certificate removed z's addition and Tb was then sealed: the released coin is spendable.
NoSpentAfterRelease == ~(voided # {} /\ Sealed("s", 0, tb_))

GSpec == CInit /\ [][GNext]_cvars
InCNext == [][CNext]_cvars
=============================================================================
