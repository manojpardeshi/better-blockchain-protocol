------------------------------ MODULE MC_lrotc -------------------------------
(* RELEASE CERTIFICATES AND A HOLDER THAT DOES NOT FOLLOW THE RELEASE RULE  *)
(* (SPEC 5.8), TLC only (configs MC_lrotc*.cfg, MC_lrotd*.cfg).             *)
(*                                                                         *)
(* In SigilLateRotAll.tla (LSpec4) a certificate exists only for a release  *)
(* the honest wallet's rule allowed, and it reaches every participant in    *)
(* one step.  Here there is no wallet rule at all.  Anyone who can sign a   *)
(* request collects UNHELD statements at any time (Certify), stores the     *)
(* certificate at whichever members will take it, one at a time, or at none *)
(* (StoreM, StoreS), and never does the STATUS sweep, never waits for the   *)
(* committee to stand by.  What is left is what the members enforce:         *)
(*   - an honest member signs UNHELD only while it serves that version,     *)
(*     unfrozen, holds nothing of (gen, tid), NEVER LOGGED A BIND OF IT     *)
(*     (HistoryOK), and the authorisation has expired; an honest standby    *)
(*     member only while it stands by, unfenced, and mirrors nothing of     *)
(*     (gen, tid);                                                          *)
(*   - the certificate takes EVERY member and EVERY committee member;       *)
(*   - it is stored (EXPIRE) only by an unfrozen member, an unfenced        *)
(*     standby member;                                                      *)
(*   - ADOPT and STANDBY carry the certificates of the evidence into the    *)
(*     new log;                                                             *)
(*   - THE VETO: a member that holds a certificate of (s, t), in any form,  *)
(*     never casts a new vote for it (a valid seal overrides);              *)
(*   - THE DROP: only a FINAL certificate (every honest signer stored it    *)
(*     while it could still hand it over, which in the code its signed      *)
(*     storage receipt says) removes a bind from the evidence of a later    *)
(*     handover, from honest logs and faulty additions alike, never one     *)
(*     with a seal or a death proof in the evidence.  Whoever asks chooses  *)
(*     which final certificates to show (K).                               *)
(* Faulty evidence comes only through a quorum with a faulty member in it.  *)
(*                                                                         *)
(* WHY: a final certificate is held by every honest participant of its      *)
(* version and, carried, of every later one; the veto then stops every      *)
(* honest vote, so what it names is never sealed (StoredNeverSealed,        *)
(* StoredNoHonestVote; for all sizes: SigilCertVeto.tla), and dropping it   *)
(* drops nothing any seal can rest on (OneSealAcrossVersions).              *)
(*                                                                         *)
(* THE RULE BEFORE (drop on any certificate, no veto: DropAny, NoVeto)     *)
(* let a certificate stored at one member remove a bind honest members had  *)
(* voted and sealed, and a rival was sealed (MC_lrotd_oldrule_*_mutant).    *)
(* Dropping nothing (DropNone, NoVeto) revives released transitions         *)
(* (MC_lrotd_stopgap_mutant).                                               *)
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
\* The certificates that may DROP a bind: the storage receipts of every signer exist.
Final(c) ==
    /\ \A w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]
    /\ \A m \in c[4] \cap Honest : <<c[1], c[2], c[3]>> \in tbm[c[3]][m]
\* C: the certificates the evidence carries; K: the final ones the request shows (and made-up ones).
DropSet(C, K) == K
CarrySet(C) == C
Vetoed(held, s, t) == \E c \in held : c[1] = t /\ c[2] = s

(* ---- mutations ---------------------------------------------------------- *)
StoredAlways(c) == TRUE
StoredSomewhere(c) == \E w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]
StoredMembersOnly(c) == \A w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]
NeverExpired(t) == TRUE                      \* signers do not look at the expiry
QuorumSigners(v) == { S \in SUBSET Members[v] : Cardinality(S) >= Quorum[v] }
StandbyQuorum(v) == { A \in SUBSET Committee[v] : Cardinality(A) = KQuorum[v] }   \* more only strengthens Stored
AnyCert(Qx) == IF Qx \cap Byz = {} THEN {} ELSE R3    \* adopters take unverified certificates
NoSealWins(b, XSs) == FALSE
DropAny(C, K) == C \cup K                      \* THE RULE BEFORE: any certificate drops
DropNone(C, K) == {}                           \* THE STOPGAP: nothing drops
NoVeto(held, s, t) == FALSE
NoCarrySet(C) == {}                            \* handovers drop the certificates
FinalSomewhere(c) == \E w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \in tb[c[3]][w]

(* ---- what a signer's own log must not hold ------------------------------ *)
\* (witness.receipt refuses on the same test. That only withholds a final certificate, a refusal more, so it is
\* not modelled: it matters for statements an older build signed.)
\* No bind of (gen, tid), held or since released by a death proof: a seal from an earlier version is
\* carried by that entry, whether or not a later adopter can verify the release (SPEC 5.8).
NeverLogged(w, s, bd) == bd \notin lg[w][s]
AnyHistory(w, s, bd) == TRUE                   \* MUTATION: THE RULE BEFORE (only what w holds now)
HistoryOK(w, s, bd) == NeverLogged(w, s, bd)

(* ---- the holder: no rule at all ----------------------------------------- *)
SignerOK(w, v, s, t) ==
    /\ act[w] /\ kv[w] = v /\ ~frz[w]
    /\ ~Holds(w, s, GenOf(t, s), t)
    /\ HistoryOK(w, s, <<GenOf(t, s), t>>)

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
Void(E, D, XS, ED) == [s \in Sigils |-> { b \in E[s] : ~Named(s, b, D) \/ SealWins(b, XS[s]) \/ b[2] \in ED[s] }]
Voids(E, D, XS, ED) ==
    UNION { { <<s, b[1], b[2], b \in XS[s]>> : b \in E[s] \ Void(E, D, XS, ED)[s] } : s \in Sigils }
Shown(Qx) == SUBSET ({c \in certs : Final(c)} \cup NoCertExtra(Qx))
Trip(K) == { <<c[1], c[2], c[3]>> : c \in K }
Added(Qx) == IF Qx \cap Byz = {} THEN NoForgeB ELSE ForgeBinds

CAdoptWith(w, v, E, ED, XS, NG, C, K) ==
    /\ AdoptCore(w, v, Void(E, DropSet(C, K), XS, ED), ED, XS, NG)
    /\ tb' = [tb EXCEPT ![v][w] = @ \cup CarrySet(C \cup Trip(K))]
    /\ voided' = voided \cup Voids(E, DropSet(C, K), XS, ED)
    /\ UNCHANGED <<live, released, rd, tbm, certs>>

CAdopt ==
    \E w \in Honest, v \in Vers \ {0}, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
    \E F \in SUBSET Members[v - 1] :
    \E XB \in Added(F) :
        /\ Cardinality(F) >= Quorum[v - 1]
        /\ F \cap Honest \subseteq fr[v - 1]
        /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
        /\ \E K \in Shown(F) :
             CAdoptWith(w, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)],
                        [s \in Sigils |-> UNION { sd[v - 1][h][s] : h \in F \cap Honest }],
                        XS, NG, TbB(v - 1, F) \cup NoCertExtra(F), K)

CAdoptS ==
    \E w \in Honest, v \in Vers \ {0}, XS \in ForgeSeals, NG \in [Sigils -> Nat] :
    \E T \in SUBSET Committee[v - 1] :
    \E XB \in Added(T) :
        /\ HasSucc(v - 1)
        /\ Cardinality(T) >= KQuorum[v - 1]
        /\ T \cap Honest \subseteq fz[v - 1]
        /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
        /\ \E K \in Shown(T) :
             CAdoptWith(w, v, [s \in Sigils |-> EvM(v - 1, T, XB, s)],
                        [s \in Sigils |-> {}], XS, NG, TbM(v - 1, T) \cup NoCertExtra(T), K)

CStandbyWith(m, v, E, XS, C, K) ==
    LET ED == [s \in Sigils |-> {}] IN
    /\ StandbyCore(m, v, Void(E, DropSet(C, K), XS, ED))
    /\ tbm' = [tbm EXCEPT ![v][m] = @ \cup CarrySet(C \cup Trip(K))]
    /\ voided' = voided \cup Voids(E, DropSet(C, K), XS, ED)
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
          /\ \E K \in Shown(F) :
               CStandbyWith(m, v, [s \in Sigils |-> EvB(v - 1, F, XB, s)], XS, TbB(v - 1, F) \cup NoCertExtra(F), K)
    \/ \E m \in Honest, v \in Vers \ {0}, XS \in ForgeSeals :
       \E T \in SUBSET Committee[v - 1] :
       \E XB \in Added(T) :
          /\ HasSucc(v - 1)
          /\ Cardinality(T) >= KQuorum[v - 1]
          /\ T \cap Honest \subseteq fz[v - 1]
          /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
          /\ \E K \in Shown(T) :
               CStandbyWith(m, v, [s \in Sigils |-> EvM(v - 1, T, XB, s)], XS, TbM(v - 1, T) \cup NoCertExtra(T), K)

CPlain ==
    /\ \/ \E w \in Honest, s \in Sigils, t \in Tids :
             \/ ~Vetoed(tb[kv[w]][w], s, t) /\ SpendL(w, s, t)
             \/ LateSpend(w, s, t)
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

\* Nothing a certificate ever removed from evidence is sealed, by any version (shown or not).
VoidedNeverSealed == \A x \in voided : ~Sealed(x[1], x[2], x[3])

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
