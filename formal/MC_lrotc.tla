------------------------------ MODULE MC_lrotc -------------------------------
(* RELEASE CERTIFICATES AND A HOLDER THAT DOES NOT FOLLOW THE RELEASE RULE  *)
(* (SPEC 5.8), TLC only (configs MC_lrotc*.cfg).                            *)
(*                                                                         *)
(* In SigilLateRotAll.tla (LSpec4) a certificate exists only for a release  *)
(* the honest wallet's rule allowed (Unpledge and Entered).  Here there is  *)
(* no wallet rule at all.  Anyone who can sign a request collects UNHELD    *)
(* statements at any time (Certify), stores the certificate at whichever    *)
(* members will take it, or at none (StoreM, StoreS), and never does the    *)
(* STATUS sweep, never waits for the committee to stand by.  What is left   *)
(* is what the members themselves enforce:                                  *)
(*   - an honest member signs only while it serves that version, unfrozen,  *)
(*     holds nothing of (gen, tid), and the authorisation has expired;      *)
(*   - an honest standby member signs only while it stands by, unfenced,    *)
(*     and mirrors nothing of (gen, tid);                                   *)
(*   - the certificate takes EVERY member and EVERY committee member;       *)
(*   - EXPIRE is refused by a frozen member and a fenced standby member;    *)
(*   - ADOPT and STANDBY drop what the certificates in the evidence name,   *)
(*     from ALL of the evidence (honest logs and faulty additions alike),   *)
(*     except a binding with a seal in the evidence.                        *)
(* The last point is classify_evidence as written; SigilLateRotAll.tla      *)
(* strips the faulty additions only (PR: its honest part holds nothing).    *)
(* Faulty evidence comes only through a quorum with a faulty member in it.  *)
(*                                                                         *)
(* RESULT: no certificate names what an honest member or standby member of  *)
(* its version holds (CertNoMemberHolds, CertNoStandbyHolds), and it is     *)
(* worth something once it is STORED (Stored:                               *)
(* every honest member of the version and every honest standby member that  *)
(* signed).  Then nothing it names is ever sealed or voted for by an honest *)
(* key from that version on (StoredNeverSealed, StoredNoHonestVote), with   *)
(* no other holder rule.  Merely signed, it protects nothing                *)
(* (MC_lrotc_unstored_mutant), nor stored at some members, nor at the       *)
(* members alone under succession.  Over one handover it never voids a      *)
(* binding an honest key voted (VoidedNeverVoted).  If only a QUORUM of the *)
(* committee had to sign, a certificate could name a binding that only an   *)
(* honest standby member left out holds, and the successor would drop it    *)
(* (MC_lrotc_standbyquorum_mutant); the honest wallet's rule alone excluded *)
(* that (MC_lrotc_honest), a careless or hostile holder did not.            *)
(*                                                                         *)
(* OPEN HOLE: a partly stored certificate is NOT harmless. It can drop a     *)
(* binding honest members voted and two rivals are sealed (MC_lrotd.tla);   *)
(* the instances here are too small to show it.                             *)
(*                                                                         *)
(* Mutants override one of the definitions below.                           *)
(***************************************************************************)
EXTENDS MC_lrotp

VARIABLES
    certs,      \* <<t, s, v, A>>: a certificate that was signed; A: the standby members that signed
    voided      \* <<s, g, t, sealed>>: a binding a certificate removed from a handover's evidence

cvars == <<lvars2, tb, tbm, certs, voided>>

(* ---- what the members enforce (each overridden by one mutant) ----------- *)
Expired(t) == t \notin live
MemberSigners(v) == { Members[v] }           \* who must sign among the members
StandbySigners(v) == { Committee[v] }        \* ... and among the successor committee
NoCertExtra(Qx) == {}                         \* certificates faulty members can make up
SealWins(b, XSs) == b \in XSs
\* A certificate that is kept where protection needs it.
Stored(c) ==
    /\ \A w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]
    /\ \A m \in c[4] \cap Honest : <<c[1], c[2], c[3]>> \in tbm[c[3]][m]

(* ---- mutations ---------------------------------------------------------- *)
StoredAlways(c) == TRUE
StoredSomewhere(c) == \E w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]
StoredMembersOnly(c) == \A w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]
NeverExpired(t) == TRUE                      \* signers do not look at the expiry
QuorumSigners(v) == { S \in SUBSET Members[v] : Cardinality(S) >= Quorum[v] }
StandbyQuorum(v) == { A \in SUBSET Committee[v] : Cardinality(A) = KQuorum[v] }   \* more only strengthens Stored
AnyCert(Qx) == IF Qx \cap Byz = {} THEN {} ELSE R3    \* adopters take unverified certificates
NoSealWins(b, XSs) == FALSE

(* ---- the holder: no rule at all ----------------------------------------- *)
SignerOK(w, v, s, t) ==
    /\ act[w] /\ kv[w] = v /\ ~frz[w]
    /\ ~Holds(w, s, GenOf(t, s), t)

StandbySignerOK(m, v, s, t) ==
    /\ m \in sa[v] /\ m \notin fz[v]
    /\ <<GenOf(t, s), t>> \notin mir[v][m][s]

Certify(t, s, v, S, A) ==
    /\ s \in SigilsOf(t) /\ Expired(t)
    /\ \A c \in certs : <<c[1], c[2], c[3]>> # <<t, s, v>>      \* what is stored does not name the signers
    /\ S \in MemberSigners(v)
    /\ \A w \in S \cap Honest : SignerOK(w, v, s, t)
    /\ IF HasSucc(v)
       THEN /\ A \in StandbySigners(v)
            /\ \A m \in A \cap Honest : StandbySignerOK(m, v, s, t)
       ELSE A = {}
    /\ certs' = certs \cup {<<t, s, v, A>>}
    /\ UNCHANGED <<lvars2, tb, tbm, voided>>

StoreM(c, w) ==
    /\ w \in Members[c[3]] /\ act[w] /\ kv[w] = c[3] /\ ~frz[w]
    /\ tb' = [tb EXCEPT ![c[3]][w] = @ \cup {<<c[1], c[2], c[3]>>}]
    /\ UNCHANGED <<lvars2, tbm, certs, voided>>

StoreS(c, m) ==
    /\ m \in Committee[c[3]] /\ m \in sa[c[3]] /\ m \notin fz[c[3]]
    /\ tbm' = [tbm EXCEPT ![c[3]][m] = @ \cup {<<c[1], c[2], c[3]>>}]
    /\ UNCHANGED <<lvars2, tb, certs, voided>>

(* ---- handovers: classify_evidence on the whole union -------------------- *)
Named(s, b, C) == \E c \in C : c[2] = s /\ c[1] = b[2] /\ GenOf(b[2], s) = b[1]
Void(E, C, XS) == [s \in Sigils |-> { b \in E[s] : ~Named(s, b, C) \/ SealWins(b, XS[s]) }]
Voids(E, C, XS) ==
    UNION { { <<s, b[1], b[2], b \in XS[s]>> : b \in E[s] \ Void(E, C, XS)[s] } : s \in Sigils }
Added(Qx) == IF Qx \cap Byz = {} THEN NoForgeB ELSE ForgeBinds

CAdoptWith(w, v, E, ED, XS, NG, C) ==
    /\ AdoptCore(w, v, Void(E, C, XS), ED, XS, NG)
    /\ tb' = [tb EXCEPT ![v][w] = @ \cup C]
    /\ voided' = voided \cup Voids(E, C, XS)
    /\ UNCHANGED <<live, released, rd, tbm, certs>>

CAdopt ==
    \E w \in Honest, v \in Vers \ {0}, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
    \E F \in SUBSET Members[v - 1] :
    \E XB \in Added(F) :
        /\ Cardinality(F) >= Quorum[v - 1]
        /\ F \cap Honest \subseteq fr[v - 1]
        /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
        /\ CAdoptWith(w, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)],
                      [s \in Sigils |-> UNION { sd[v - 1][h][s] : h \in F \cap Honest }],
                      XS, NG, TbB(v - 1, F) \cup NoCertExtra(F))

CAdoptS ==
    \E w \in Honest, v \in Vers \ {0}, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
    \E T \in SUBSET Committee[v - 1] :
    \E XB \in Added(T) :
        /\ HasSucc(v - 1)
        /\ Cardinality(T) >= KQuorum[v - 1]
        /\ T \cap Honest \subseteq fz[v - 1]
        /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
        /\ CAdoptWith(w, v, [s \in Sigils |-> EvM(v - 1, T, XB, s)],
                      [s \in Sigils |-> {}], XS, NG, TbM(v - 1, T) \cup NoCertExtra(T))

CStandbyWith(m, v, E, XS, C) ==
    /\ StandbyCore(m, v, Void(E, C, XS))
    /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup C]
    /\ voided' = voided \cup Voids(E, C, XS)
    /\ UNCHANGED <<live, released, rd, tb, certs>>

CStandby ==
    \/ /\ \E m \in Honest : Standby0(m, [s \in Sigils |-> {}])
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided>>
    \/ \E m \in Honest, v \in Vers \ {0}, XS \in ForgeSeals :
       \E F \in SUBSET Members[v - 1] :
       \E XB \in Added(F) :
          /\ Cardinality(F) >= Quorum[v - 1]
          /\ F \cap Honest \subseteq fr[v - 1]
          /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
          /\ CStandbyWith(m, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)], XS, TbB(v - 1, F) \cup NoCertExtra(F))
    \/ \E m \in Honest, v \in Vers \ {0}, XS \in ForgeSeals :
       \E T \in SUBSET Committee[v - 1] :
       \E XB \in Added(T) :
          /\ HasSucc(v - 1)
          /\ Cardinality(T) >= KQuorum[v - 1]
          /\ T \cap Honest \subseteq fz[v - 1]
          /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
          /\ CStandbyWith(m, v, [s \in Sigils |-> EvM(v - 1, T, XB, s)], XS, TbM(v - 1, T) \cup NoCertExtra(T))

CPlain ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids : SpendL(w, s, t) \/ LateSpend(w, s, t)
       \/ /\ \/ \E w \in Honest, s \in Sigils : Release(w, s)
             \/ \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : ReleaseCand(w, s, c, ng)
             \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : ResolveContested(w, s, b)
             \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : LoneSurvivor(w, s, b)
             \/ \E w \in Honest : Freeze(w)
             \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : MirrorL2(m, v, s, b)
             \/ \E m \in Honest, v \in Vers : Fence(m, v)
          /\ UNCHANGED <<live, released>>
       \/ \E t \in Tids : Expire(t)
    /\ UNCHANGED <<rd, tb, tbm, certs, voided>>

CNext ==
    \/ CPlain \/ CAdopt \/ CAdoptS \/ CStandby
    \/ \E t \in Tids, s \in Sigils, v \in Vers :
       \E S \in SUBSET Members[v], A \in SUBSET Committee[v] : Certify(t, s, v, S, A)
    \/ \E c \in certs : \E w \in Honest : StoreM(c, w) \/ StoreS(c, w)

CInit == MCInit /\ certs = {} /\ voided = {}
CSpec == CInit /\ [][CNext]_cvars

(* The same machine with the honest wallet's committee rule added at Certify: *)
(* every committee member stands by and none mirrors the binding (SPEC 4     *)
(* rule 3).                                                                  *)
HonestCertify(t, s, v, S, A) ==
    /\ Certify(t, s, v, S, A)
    /\ \A m \in Committee[v] \cap Honest : m \in sa[v] /\ <<GenOf(t, s), t>> \notin mir[v][m][s]
HNext ==
    \/ CPlain \/ CAdopt \/ CAdoptS \/ CStandby
    \/ \E t \in Tids, s \in Sigils, v \in Vers :
       \E S \in SUBSET Members[v], A \in SUBSET Committee[v] : HonestCertify(t, s, v, S, A)
    \/ \E c \in certs : \E w \in Honest : StoreM(c, w) \/ StoreS(c, w)
HSpec == CInit /\ [][HNext]_cvars

(* ---- what must hold ----------------------------------------------------- *)
StoredNeverSealed ==
    \A c \in certs : Stored(c) => ~Sealed(c[2], GenOf(c[1], c[2]), c[1])

StoredNoHonestVote ==
    \A c \in certs : Stored(c) =>
        \A x \in Vers, w \in Honest : x >= c[3] => ~HV(x, w, c[2], GenOf(c[1], c[2]), c[1])

\* A certificate never exists while an honest member of its version holds what it names.
CertNoMemberHolds ==
    \A c \in certs : \A w \in Members[c[3]] \cap Honest :
        kv[w] = c[3] => ~Holds(w, c[2], GenOf(c[1], c[2]), c[1])

\* ... nor an honest standby member of its committee (false if a quorum of them could sign).
CertNoStandbyHolds ==
    \A c \in certs : \A m \in Committee[c[3]] \cap Honest :
        <<GenOf(c[1], c[2]), c[1]>> \notin mir[c[3]][m][c[2]]

\* No certificate ever removes a binding that an honest key voted for.
VoidedNeverVoted ==
    \A x \in voided : \A v \in Vers, w \in Honest : ~HV(v, w, x[1], x[2], x[3])

\* A verified seal in the evidence outranks a certificate.
VoidedNeverWithSeal == \A x \in voided : ~x[4]

\* ---- probes: each must be VIOLATED (the situation is reached) ----
NothingVoided == voided = {}
NothingStored == \A c \in certs : ~Stored(c)

(* Instance S: v0 = {h1} with committee {k1, k2, k3, z} (quorum 3), taken over  *)
(* or rotated into v1 = {h4}.                                                *)
G4 == 0..4
CSymmetry == Permutations((K0 \cap Honest) \cup ((M0 \cap Honest) \ M1))
=============================================================================
