------------------------------ MODULE MC_lrote -------------------------------
(* RELEASE CERTIFICATES: A MULTI-MEMBER MIDDLE VERSION WITH LATE ADOPTERS   *)
(* AND A SUCCESSOR COMMITTEE (SPEC 5.8), configs MC_lrote*.cfg.             *)
(* MC_lrotd.tla's members, and version 1 has the committee K1 = {w1, w2,    *)
(* w3, z}: standby members enter late, one at a time, from any freezing     *)
(* quorum of version 0; a version-1 vote needs their mirror acks; version 2 *)
(* = {k} is formed by a rotation OR by a succession.  Ta has expired and no *)
(* honest key bound it (as FSpec of MC_lrotd.tla); any adopting quorums,    *)
(* store orders, standby entries, mirrors and fences.                       *)
(***************************************************************************)
EXTENDS MC_lrotd

CONSTANTS w1, w2, w3

W == K1 \ Byz
ENow(F) == [s \in Sigils |-> EvB(0, F, Added_(ta), s)]
EAdded(F) == IF z \in F THEN {Nothing, Added_(ta)} ELSE {Nothing}
NoSeal_ == [s \in Sigils |-> {}]

EStandby(m) ==
    \E F \in {Qu \in SUBSET M0 : Cardinality(Qu) >= Quorum[0]} :
    \E XB \in EAdded(F) :
    \E K \in Shown(F) :
        /\ F \cap Honest \subseteq fr[0]
        /\ CStandbyWith(m, 1, [s \in Sigils |-> EvB(0, F, XB, s)], NoSeal_, TbB(0, F), K)

EAdoptS ==
    \E T \in {Qu \in SUBSET K1 : Cardinality(Qu) >= KQuorum[1]} :
    \E XB \in EAdded(T) :
    \E K \in Shown(T) :
        /\ 2 \notin adv[k] /\ T \cap Honest \subseteq fz[1]
        /\ CAdoptWith(k, 2, [s \in Sigils |-> EvM(1, T, XB, s)], NoSeal_, NoSeal_,
                      [s \in Sigils |-> 0], TbM(1, T), K)

EPlain(X) == X /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>

ENext ==
    \/ FNext
    \/ \E m \in W : EStandby(m)
    \/ EPlain(\E m \in W : MirrorL2(m, 1, "s", <<0, ta>>))
    \/ EPlain(\E m \in W : Fence(m, 1))
    \/ EAdoptS
ESpec == FInit /\ [][ENext]_cvars

\* ---- probes of ESpec: each must be VIOLATED ----
\* v1 sealed Ta (with its committee) and k took v2 over from the committee, not from the members.
NoSuccessionAfterSeal == ~(Sealed("s", 0, ta) /\ kv[k] = 2 /\ fz[1] # {} /\ fr[1] = {})
ESymmetry == Permutations({a, b, c}) \cup Permutations({d, e, g}) \cup Permutations(K1 \ Byz)
InENext == [][ENext]_cvars
=============================================================================
