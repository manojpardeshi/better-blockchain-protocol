------------------------------ MODULE MC_lrotd -------------------------------
(* AN OPEN HOLE IN RELEASE CERTIFICATES (SPEC 5.8): a certificate stored at  *)
(* only one member can later strip a binding an honest key VOTED, and two    *)
(* rival transitions of one coin are then sealed.  Configs MC_lrotd*.cfg,    *)
(* each EXPECTED to violate OneSealAcrossVersions.                           *)
(*                                                                         *)
(* This is MC_lrotc.tla (the holder follows no release rule) with its steps *)
(* narrowed to one scenario, so that TLC finds it in seconds; the property  *)
(* InCNext checks that every step taken here is a step of CNext.            *)
(*                                                                         *)
(*   v0 = {a,b,c,z} -> v1 = {d,e,g,z} -> v2 = {k}; z Byzantine (f = 1), no  *)
(*   committees; Ta and Tb spend the same coin.                            *)
(*   1. Ta expires, never bound by an honest key.  a, b, c sign UNHELD.    *)
(*   2. d and e adopt v1 from the snapshots of {a,b,z}; z adds Ta.  They   *)
(*      hold Ta, vote it, and v1 SEALS it.                                 *)
(*   3. The certificate is stored at c only (LateStore: only after the     *)
(*      seal; otherwise at any time).                                      *)
(*   4. g adopts v1 from {a,c,z}: the certificate voids z's addition, g    *)
(*      holds nothing, and g's log keeps the certificate.                  *)
(*   5. k adopts v2 from {d,g,z}: g's certificate drops Ta from the whole  *)
(*      union, d's voted binding included (the request shows no seal).     *)
(*   6. k binds and seals Tb, which is still live.                         *)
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
                  [s \in Sigils |-> {}], [s \in Sigils |-> 0], TbB(v - 1, F))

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
    \/ /\ \E w \in {d, e} : SpendL(w, "s", ta)
       /\ UNCHANGED <<rd, tb, tbm, certs, voided>>
    \/ /\ \E w \in {d, g} : Freeze(w)
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ GAdopt(k, 2, {d, g, z}, Nothing)
    \/ /\ SpendL(k, "s", tb_) /\ UNCHANGED <<rd, tb, tbm, certs, voided>>

GSpec == CInit /\ [][GNext]_cvars
InCNext == [][CNext]_cvars
=============================================================================
