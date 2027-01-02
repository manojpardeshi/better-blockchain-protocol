------------------------------ MODULE SigilCertSafety ------------------------------
(***************************************************************************)
(* ONE SEAL PER SIGIL WITH RELEASE CERTIFICATES (SPEC 5.8), unbounded      *)
(* (TLAPS): any number of charter versions, members (n >= 3f+1), standby   *)
(* members, sigils, transitions and generations.                           *)
(*                                                                         *)
(* It is the machine of SigilSuccProofs.tla (votes, seals, death proofs,   *)
(* SPEND, RELEASE, contested records, FREEZE, ADOPT after a rotation or a  *)
(* succession, MIRROR, STANDBY, FENCE) with release certificates added to  *)
(* it.  What the certificates add is not a refusal only: a FINAL           *)
(* certificate lets a later reading of a log DROP bind entries, whoever    *)
(* handed them over, honest members included.  The drop breaks the base    *)
(* proof's Lineage, so the base invariant is restated here (the base       *)
(* module is not changed; its definitions and static lemmas are used).     *)
(*                                                                         *)
(* THE THREE RULES, each one definition, so that a TLC instance can        *)
(* remove it (MC_certsafe*.cfg):                                           *)
(*   HistoryOK / SHistoryOK   no storage receipt for a binding the         *)
(*       signer's log (mirror log) holds (certificate-history).            *)
(*   UnfrozenOK / UnfencedOK  no storage receipt from a frozen member or a *)
(*       fenced standby member (frozen-statements: their statements are    *)
(*       never a receipt, so such a certificate is never final).           *)
(*   Older   a final certificate of version c drops a binding only from a  *)
(*       reading for a version x > c (certificate-versions).               *)
(*                                                                         *)
(* WHAT IS ADDED.  Certificates are names <<sigil, <<gen, tid>>>>.         *)
(*   nlog, nmlog   the names a member's log, a standby member's mirror log *)
(*                 holds (bare or final: both veto);                       *)
(*   nsb, nfm      the names in the snapshot handed over at FREEZE, and at *)
(*                 FENCE;                                                  *)
(*   rc, rs        the storage receipts <<c, key, name>> honest members    *)
(*                 and standby members signed in version c.  A certificate *)
(*                 is Final when every honest member and standby member of *)
(*                 its version has signed one (faulty ones sign anything). *)
(* Store (any name, by any unfrozen member: a bare certificate, which can  *)
(* only veto), Receipt and ReceiptS (EXPIRE then RECEIPT), a veto on SPEND *)
(* and MIRROR (no vote or ack for a name in the log, except on a seal),    *)
(* handovers that carry the names and may drop any set of Void bindings    *)
(* (ADOPT, AdoptS, STANDBY), and the same drop in a contested record's     *)
(* re-read (LoneSurvivor).  Dropping is "may": every choice is covered.    *)
(*                                                                         *)
(* PROVED, by this module and the three that extend it in a chain (split   *)
(* only so that tlapm fits in memory): SigilCertSafetyVotes,               *)
(* SigilCertSafetyHandover, SigilCertSafetyProofs.  The last states        *)
(* CSpecSafety (no sigil is consumed by two complete transitions),         *)
(* CSpecOneSealAcrossVersions, CSpecDeathProofsSound (no transition has    *)
(* both a death proof and all its seals), CSpecHonestNoEquiv, and          *)
(* CSpecFinalNeverSealed (no version ever seals what a final certificate   *)
(* names).  This module holds the machine, the invariant CInv and the      *)
(* static lemmas.                                                          *)
(*                                                                         *)
(* NOT MODELLED (docs/VERIFICATION.md 1f): an authorisation's expiry, and  *)
(* so signing the same transition AGAIN after a certificate of it (the     *)
(* code votes the later authorisation; here the veto lasts for ever, as in *)
(* SigilCertHistory.tla); the UNHELD statements and the holder's own       *)
(* conditions (anyone gets a certificate here, whatever the holder did);   *)
(* certificate and log size limits; checkpoints and SETTLE; builds that    *)
(* predate a rule; the late bind's clock.                                  *)
(***************************************************************************)
EXTENDS SigilSuccProofs, NaturalsInduction

VARIABLES
    rc,     \* <<c, h, n>> : honest member h of version c signed a storage receipt for the name n
    rs,     \* <<c, m, n>> : honest standby member m of c's committee did
    nlog,   \* nlog[v][w]  : certificate names in w's log as a member of v
    nmlog,  \* nmlog[v][m] : ... in m's mirror log as a standby member of v
    nsb,    \* nsb[v][w]   : ... in the snapshot w handed over when it froze in v
    nfm     \* nfm[v][m]   : ... in the mirror log m handed over when it fenced in v

cx    == <<rc, rs, nlog, nmlog, nsb, nfm>>
cvars == <<vars, cx>>

Names == Sigils \X (Nat \X Tids)
Receipts == Vers \X Honest \X Names

(* ---- the three rules --------------------------------------------------- *)
Older(c, x)        == c < x
HistoryOK(w, s, b) == b \notin lg[w][s]
SHistoryOK(m, v, s, b) == b \notin mir[v][m][s]
UnfrozenOK(w)      == ~frz[w]
UnfencedOK(m, v)   == m \notin fz[v]

(* ---- final certificates ------------------------------------------------ *)
FinalR(R, S, c, n) ==
    /\ \A h \in Members[c] \cap Honest : <<c, h, n>> \in R
    /\ \A m \in Committee[c] \cap Honest : <<c, m, n>> \in S
Final(c, n) == FinalR(rc, rs, c, n)
\* a binding a reading for version x may drop
VoidR(R, S, x, s, b) == \E c \in Vers : Older(c, x) /\ FinalR(R, S, c, <<s, b>>)
Void(x, s, b) == VoidR(rc, rs, x, s, b)

(* ---- a normal vote: the base one, or the evidence bind is Void --------- *)
NormalVoteC(V, Hv, R, S, v, w, s, g, t) ==
    \A b \in Hv[v][w][s] : \/ b[1] = g /\ b[2] = t
                           \/ b[1] < g /\ DeathProofV(V, b[2])
                           \/ VoidR(R, S, v, s, b)
NormalQuorumC(V, Hv, R, S, v, Q, s, g, t) ==
    /\ Q \subseteq Members[v]
    /\ Cardinality(Q) >= Quorum[v]
    /\ \A x \in Q : /\ Vote(v, x, s, g, t) \in V
                    /\ x \in Honest => NormalVoteC(V, Hv, R, S, v, x, s, g, t)
NSealedC(V, Hv, R, S, s, g, t) ==
    \E v \in Vers : \E Q \in SUBSET Members[v] : NormalQuorumC(V, Hv, R, S, v, Q, s, g, t)
NormalVoteS(v, w, s, g, t)   == NormalVoteC(votes, hev, rc, rs, v, w, s, g, t)
NormalQuorumS(v, Q, s, g, t) == NormalQuorumC(votes, hev, rc, rs, v, Q, s, g, t)
NSealedS(s, g, t)            == NSealedC(votes, hev, rc, rs, s, g, t)

-----------------------------------------------------------------------------
(* ====================  THE MACHINE  ===================================== *)
CInit ==
    /\ Init
    /\ rc = {} /\ rs = {}
    /\ nlog = [v \in Vers |-> [w \in Honest |-> {}]]
    /\ nmlog = [v \in Vers |-> [w \in Honest |-> {}]]
    /\ nsb = [v \in Vers |-> [w \in Honest |-> {}]]
    /\ nfm = [v \in Vers |-> [w \in Honest |-> {}]]

\* The veto: a new vote or mirror ack for a name in the log only on a seal (SPEC 5.1 step 4a).
CSpend(w, s, t) ==
    /\ Spend(w, s, t)
    /\ \/ <<s, <<GenOf(t, s), t>>>> \notin nlog[kv[w]][w]
       \/ Sealed(s, GenOf(t, s), t)
    /\ UNCHANGED cx

CMirrorAck(m, v, s, b) ==
    /\ MirrorAck(m, v, s, b)
    /\ <<s, b>> \notin nmlog[v][m] \/ Sealed(s, b[1], b[2])
    /\ UNCHANGED cx

CRelease(w, s)                == Release(w, s) /\ UNCHANGED cx
CReleaseCand(w, s, c, ng)     == ReleaseCand(w, s, c, ng) /\ UNCHANGED cx
CResolveContested(w, s, b)    == ResolveContested(w, s, b) /\ UNCHANGED cx
CByzVote(b, v, s, g, t)       == ByzVote(b, v, s, g, t) /\ UNCHANGED cx

\* The contested record's re-read (SPEC 5.2, 5.8): LoneSurvivor on the log without a set D of entries that
\* certificates of earlier versions void.
DropOK(x, D) ==
    /\ D \in [Sigils -> SUBSET (Nat \X Tids)]
    /\ \A s \in Sigils : \A b \in D[s] : Void(x, s, b)

CLoneSurvivor(w, s, b, D) ==
    /\ act[w] /\ ~frz[w]
    /\ bnd[w][s] = Contested
    /\ cand[w][s] = {b}
    /\ DropOK(kv[w], D)
    /\ Alive(lg[w][s] \ D[s], ld[w][s]) = {b}
    /\ \A b2 \in lg[w][s] \ D[s] : b2 # b => (b2[1] < b[1] \/ (Sealed(s, b[1], b[2]) /\ b2[1] = b[1]))
    /\ \A o \in Own(w, s) : o[1] <= b[1]
    /\ gen'  = [gen  EXCEPT ![w][s] = b[1]]
    /\ bnd'  = [bnd  EXCEPT ![w][s] = b[2]]
    /\ cand' = [cand EXCEPT ![w][s] = {}]
    /\ abst' = [abst EXCEPT ![w][s] = \E o \in Own(w, s) : o[1] = b[1] /\ o[2] # b[2]]
    /\ UNCHANGED <<votes, act, kv, adv, frz, lg, ld, fr, sb, sd, hev, mir, fz, sa>>
    /\ UNCHANGED cx

CFreeze(w) ==
    /\ Freeze(w)
    /\ nsb' = [nsb EXCEPT ![kv[w]][w] = nlog[kv[w]][w]]
    /\ UNCHANGED <<rc, rs, nlog, nmlog, nfm>>

CFence(m, v) ==
    /\ Fence(m, v)
    /\ nfm' = [nfm EXCEPT ![v][m] = nmlog[v][m]]
    /\ UNCHANGED <<rc, rs, nlog, nmlog, nsb>>

\* ADOPT after a rotation: the base preconditions; the evidence without a void set D; the names of the
\* honest snapshots are carried (E: those, and any other, which only veto).
CAdopt(w, v, F, XB, XD, XS, NG, D, E) ==
    /\ v \in Vers /\ v >= 1 /\ v - 1 \in Vers
    /\ F \subseteq Members[v - 1]
    /\ Cardinality(F) >= Quorum[v - 1]
    /\ F \cap Honest \subseteq fr[v - 1]
    /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
    /\ XD \in [Sigils -> SUBSET Tids]
    /\ \A s \in Sigils : \A t \in XD[s] : DeathProof(t)
    /\ DropOK(v, D)
    /\ AdoptCore(w, v, [s \in Sigils |-> EvB(v - 1, F, XB, s) \ D[s]],
                       [s \in Sigils |-> EvD(v - 1, F, XD, s)], XS, NG)
    /\ E \subseteq Names
    /\ \A h \in F \cap Honest : nsb[v - 1][h] \subseteq E
    /\ nlog' = [nlog EXCEPT ![v][w] = E]
    /\ UNCHANGED <<rc, rs, nmlog, nsb, nfm>>

\* ... after a succession, from the mirror logs of a fenced committee quorum.
CAdoptS(w, v, T, XB, XD, XS, NG, D, E) ==
    /\ v \in Vers /\ v >= 1 /\ v - 1 \in Vers
    /\ HasSucc(v - 1)
    /\ T \subseteq Committee[v - 1]
    /\ Cardinality(T) >= KQuorum[v - 1]
    /\ T \cap Honest \subseteq fz[v - 1]
    /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
    /\ XD \in [Sigils -> SUBSET Tids]
    /\ \A s \in Sigils : \A t \in XD[s] : DeathProof(t)
    /\ DropOK(v, D)
    /\ AdoptCore(w, v, [s \in Sigils |-> EvM(v - 1, T, XB, s) \ D[s]], XD, XS, NG)
    /\ E \subseteq Names
    /\ \A m \in T \cap Honest : nfm[v - 1][m] \subseteq E
    /\ nlog' = [nlog EXCEPT ![v][w] = E]
    /\ UNCHANGED <<rc, rs, nmlog, nsb, nfm>>

\* STANDBY: the mirror log gains the evidence, without a void set, and the names.
CStandby0(m, XB) ==
    /\ Standby0(m, XB)
    /\ UNCHANGED cx

CStandbyR(m, v, F, XB, D, E) ==
    /\ v \in Vers /\ v >= 1 /\ v - 1 \in Vers
    /\ F \subseteq Members[v - 1]
    /\ Cardinality(F) >= Quorum[v - 1]
    /\ F \cap Honest \subseteq fr[v - 1]
    /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
    /\ DropOK(v, D)
    /\ StandbyCore(m, v, [s \in Sigils |-> EvB(v - 1, F, XB, s) \ D[s]])
    /\ E \subseteq Names
    /\ \A h \in F \cap Honest : nsb[v - 1][h] \subseteq E
    /\ nmlog' = [nmlog EXCEPT ![v][m] = @ \cup E]
    /\ UNCHANGED <<rc, rs, nlog, nsb, nfm>>

CStandbyS(m, v, T, XB, D, E) ==
    /\ v \in Vers /\ v >= 1 /\ v - 1 \in Vers
    /\ HasSucc(v - 1)
    /\ T \subseteq Committee[v - 1]
    /\ Cardinality(T) >= KQuorum[v - 1]
    /\ T \cap Honest \subseteq fz[v - 1]
    /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
    /\ DropOK(v, D)
    /\ StandbyCore(m, v, [s \in Sigils |-> EvM(v - 1, T, XB, s) \ D[s]])
    /\ E \subseteq Names
    /\ \A h \in T \cap Honest : nfm[v - 1][h] \subseteq E
    /\ nmlog' = [nmlog EXCEPT ![v][m] = @ \cup E]
    /\ UNCHANGED <<rc, rs, nlog, nsb, nfm>>

\* EXPIRE of a bare certificate: anyone brings it, an unfrozen member keeps it.
Store(w, n) ==
    /\ act[w] /\ ~frz[w]
    /\ nlog' = [nlog EXCEPT ![kv[w]][w] = @ \cup {n}]
    /\ UNCHANGED <<vars, rc, rs, nmlog, nsb, nfm>>
StoreS(m, v, n) ==
    /\ m \in Committee[v] /\ m \in sa[v] /\ m \notin fz[v]
    /\ nmlog' = [nmlog EXCEPT ![v][m] = @ \cup {n}]
    /\ UNCHANGED <<vars, rc, rs, nlog, nsb, nfm>>

\* RECEIPT: the member stores the certificate and signs that it did (rules: HistoryOK, UnfrozenOK).
Receipt(w, s, b) ==
    /\ act[w] /\ UnfrozenOK(w)
    /\ HistoryOK(w, s, b)
    /\ rc' = rc \cup {<<kv[w], w, <<s, b>>>>}
    /\ nlog' = [nlog EXCEPT ![kv[w]][w] = @ \cup {<<s, b>>}]
    /\ UNCHANGED <<vars, rs, nmlog, nsb, nfm>>
ReceiptS(m, v, s, b) ==
    /\ m \in Committee[v] /\ m \in sa[v] /\ UnfencedOK(m, v)
    /\ SHistoryOK(m, v, s, b)
    /\ rs' = rs \cup {<<v, m, <<s, b>>>>}
    /\ nmlog' = [nmlog EXCEPT ![v][m] = @ \cup {<<s, b>>}]
    /\ UNCHANGED <<vars, rc, nlog, nsb, nfm>>

CNext ==
    \/ \E w \in Honest, s \in Sigils, t \in Tids : CSpend(w, s, t)
    \/ \E w \in Honest, s \in Sigils : CRelease(w, s)
    \/ \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : CReleaseCand(w, s, c, ng)
    \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : CResolveContested(w, s, b)
    \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids, D \in [Sigils -> SUBSET (Nat \X Tids)] :
            CLoneSurvivor(w, s, b, D)
    \/ \E w \in Honest : CFreeze(w)
    \/ \E w \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds, XD \in ForgeDead,
          XS \in ForgeSeals, NG \in [Sigils -> Nat], D \in [Sigils -> SUBSET (Nat \X Tids)],
          E \in SUBSET Names : CAdopt(w, v, F, XB, XD, XS, NG, D, E)
    \/ \E w \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds, XD \in ForgeDead,
          XS \in ForgeSeals, NG \in [Sigils -> Nat], D \in [Sigils -> SUBSET (Nat \X Tids)],
          E \in SUBSET Names : CAdoptS(w, v, T, XB, XD, XS, NG, D, E)
    \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : CMirrorAck(m, v, s, b)
    \/ \E m \in Honest, v \in Vers : CFence(m, v)
    \/ \E m \in Honest, XB \in ForgeBinds : CStandby0(m, XB)
    \/ \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds,
          D \in [Sigils -> SUBSET (Nat \X Tids)], E \in SUBSET Names : CStandbyR(m, v, F, XB, D, E)
    \/ \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds,
          D \in [Sigils -> SUBSET (Nat \X Tids)], E \in SUBSET Names : CStandbyS(m, v, T, XB, D, E)
    \/ \E w \in Honest, n \in Names : Store(w, n)
    \/ \E m \in Honest, v \in Vers, n \in Names : StoreS(m, v, n)
    \/ \E w \in Honest, s \in Sigils, b \in Nat \X Tids : Receipt(w, s, b)
    \/ \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : ReceiptS(m, v, s, b)
    \/ \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : CByzVote(b, v, s, g, t)

CSpec == CInit /\ [][CNext]_cvars

FinalNeverSealed ==
    \A c \in Vers, s \in Sigils, g \in Nat, t \in Tids : Final(c, <<s, <<g, t>>>>) => ~Sealed(s, g, t)

-----------------------------------------------------------------------------
(* ====================  THE INVARIANT  ==================================== *)
LogOKC ==
    \A w \in Honest, s \in Sigils : act[w] =>
        \A b \in lg[w][s] :
            \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
            \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
            \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
            \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
               /\ NSealedS(s, gen[w][s], bnd[w][s])
            \/ Void(kv[w], s, b)

VoteJustC ==
    \A w \in Honest, s \in Sigils, v \in Vers, g \in Nat, t \in Tids :
        HV(v, w, s, g, t) => NormalVoteS(v, w, s, g, t) \/ NSealedS(s, g, t)

SealedNormalC ==
    \A s \in Sigils, g \in Nat, t \in Tids : Sealed(s, g, t) => NSealedS(s, g, t)

(* The evidence E read for version x holds what ONE quorum of x - 1 handed over, but for void entries.   *)
StepCoversV(E, x, Fr, Sb, Fz, Mir, R, S) ==
    \/ \E F \in SUBSET Members[x - 1] :
          /\ Cardinality(F) >= Quorum[x - 1]
          /\ F \cap Honest \subseteq Fr[x - 1]
          /\ \A h \in F \cap Honest, s \in Sigils : \A b \in Sb[x - 1][h][s] :
                b \in E[s] \/ VoidR(R, S, x, s, b)
    \/ \E T \in SUBSET Committee[x - 1] :
          /\ HasSucc(x - 1)
          /\ Cardinality(T) >= KQuorum[x - 1]
          /\ T \cap Honest \subseteq Fz[x - 1]
          /\ \A m \in T \cap Honest, s \in Sigils : \A b \in Mir[x - 1][m][s] :
                b \in E[s] \/ VoidR(R, S, x, s, b)
StepCovers(E, x) == StepCoversV(E, x, fr, sb, fz, mir, rc, rs)

Lin ==
    \A w \in Honest, x \in Vers : (x \in adv[w] /\ x # 0) => x - 1 \in Vers /\ StepCovers(hev[x][w], x)
SLin ==
    \A m \in Honest, x \in Vers : (m \in sa[x] /\ x # 0) => x - 1 \in Vers /\ StepCovers(mir[x][m], x)

BaseC ==
    /\ TypeOK
    /\ VotesShape
    /\ AdvShape
    /\ NoEquiv
    /\ ContestedSilent
    /\ AbstBound
    /\ OldVotes
    /\ CurVote
    /\ RelDisc
    /\ LogOKC
    /\ LogDead
    /\ SnapDead
    /\ VoteLogged
    /\ FrozenAdv
    /\ FrozenStays
    /\ SnapVotes
    /\ EvLogged
    /\ SnapEv
    /\ Lin
    /\ VoteJustC
    /\ SealedNormalC
    /\ FenceShape
    /\ MirVotes
    /\ SLin

(* ---- certificates ------------------------------------------------------- *)
(* Why the certificate of version c for <<s, b>> can never (again) become Final.  Nothing undoes this.     *)
Blocked(c, s, b) ==
    \/ \E h \in Members[c] \cap Honest :
          /\ <<c, h, <<s, b>>>> \notin rc
          /\ h \in fr[c] \/ HV(c, h, s, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s])
    \/ \E m \in Committee[c] \cap Honest :
          /\ <<c, m, <<s, b>>>> \notin rs
          /\ m \in fz[c] \/ b \in mir[c][m][s]
    \/ \E va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2])

CertType ==
    /\ rc \subseteq Receipts /\ rs \subseteq Receipts
    /\ nlog \in [Vers -> [Honest -> SUBSET Names]]
    /\ nmlog \in [Vers -> [Honest -> SUBSET Names]]
    /\ nsb \in [Vers -> [Honest -> SUBSET Names]]
    /\ nfm \in [Vers -> [Honest -> SUBSET Names]]

\* who signed a receipt: a participant of that version, which stored the certificate and holds it still
CertSigned ==
    /\ \A c \in Vers, h \in Honest, n \in Names : <<c, h, n>> \in rc =>
          h \in Members[c] /\ c \in adv[h] /\ n \in nlog[c][h]
    /\ \A c \in Vers, m \in Honest, n \in Names : <<c, m, n>> \in rs =>
          m \in Committee[c] /\ m \in sa[c] /\ n \in nmlog[c][m]

\* a frozen or fenced participant's snapshot is its log
CertSnap ==
    /\ \A v \in Vers : \A h \in fr[v] : nsb[v][h] = nlog[v][h]
    /\ \A v \in Vers : \A m \in fz[v] : nfm[v][m] = nmlog[v][m]

CertNoHist ==
    \A c \in Vers, h \in Honest, s \in Sigils, b \in Nat \X Tids :
        <<c, h, <<s, b>>>> \in rc => b \notin hev[c][h][s]

CertMirHist ==
    \A c \in Vers, m \in Honest, s \in Sigils, b \in Nat \X Tids :
        (<<c, m, <<s, b>>>> \in rs /\ b \in mir[c][m][s]) => Blocked(c, s, b)

\* an honest vote in c or after it: the certificate of c is never final
CertVeto ==
    \A c \in Vers, x \in Vers, h \in Honest, s \in Sigils, g \in Nat, t \in Tids :
        (c <= x /\ HV(x, h, s, g, t)) => Blocked(c, s, <<g, t>>)

\* a certificate that may still become final is held by every participant of every later version
Carried(c, n) ==
    \A x \in Vers : c < x =>
        /\ \A h \in Honest : x \in adv[h] => n \in nlog[x][h]
        /\ \A m \in Honest : m \in sa[x] => n \in nmlog[x][m]
CertCarried ==
    \A c \in Vers, s \in Sigils, b \in Nat \X Tids : Blocked(c, s, b) \/ Carried(c, <<s, b>>)

Cert == CertType /\ CertSigned /\ CertSnap /\ CertNoHist /\ CertMirHist /\ CertVeto /\ CertCarried

CInv == BaseC /\ Cert

(* =========================  static facts  =============================== *)
LEMMA MemberHonest ==
    ASSUME NEW v \in Vers
    PROVE  \E h \in Members[v] : h \in Honest
<1>1. IsFiniteSet(Members[v]) BY MembersFinite
<1>2. Cardinality(Members[v]) \in Nat BY <1>1, FS_CardinalityType
<1>3. Cardinality(Members[v]) # 0 BY <1>1, MembersNonempty, FS_EmptySet
<1>4. Quorum[v] = Cardinality(Members[v]) - Faults(Cardinality(Members[v]))
    BY VersionsFaultBounded DEF FaultBounded
<1>5. Cardinality(Members[v]) >= Quorum[v] BY <1>2, <1>3, <1>4, SMT DEF Faults
<1>. QED BY <1>5, QuorumHasHonest

LEMMA NormalImpliesC ==
    ASSUME NEW s, NEW g, NEW t, NSealed(s, g, t)
    PROVE  NSealedS(s, g, t)
<1>1. PICK v \in Vers : \E Q \in SUBSET Members[v] : NormalQuorumV(votes, hev, v, Q, s, g, t)
    BY DEF NSealed, NSealedV
<1>2. PICK Q \in SUBSET Members[v] : NormalQuorumV(votes, hev, v, Q, s, g, t) BY <1>1
<1>3. NormalQuorumC(votes, hev, rc, rs, v, Q, s, g, t)
    BY <1>2 DEF NormalQuorumV, NormalQuorumC, NormalVoteV, NormalVoteC
<1>. QED BY <1>3 DEF NSealedS, NSealedC

\* a record field updated in place keeps its type (a step of its own: the
\* backends time out on it inside a large context)
LEMMA Except2 ==
    ASSUME NEW S, NEW T, NEW U, NEW f \in [S -> [T -> U]], NEW a, NEW b, NEW x \in U
    PROVE  [f EXCEPT ![a][b] = x] \in [S -> [T -> U]]
BY Zenon, SMT

LEMMA Except3 ==
    ASSUME NEW S, NEW T, NEW U, NEW W, NEW f \in [S -> [T -> [U -> W]]], NEW a, NEW b, NEW c,
           NEW x \in W
    PROVE  [f EXCEPT ![a][b][c] = x] \in [S -> [T -> [U -> W]]]
BY Zenon, SMT

LEMMA NSealedMonoC ==
    ASSUME NEW V1, NEW V2, V1 \subseteq V2, NEW H1, NEW H2,
           \A vv \in Vers, xx \in Honest, ss \in Sigils : \A gg, tt :
               Vote(vv, xx, ss, gg, tt) \in V1 => H2[vv][xx][ss] = H1[vv][xx][ss],
           NEW R1, NEW R2, NEW S1, NEW S2, R1 \subseteq R2, S1 \subseteq S2,
           NEW s \in Sigils, NEW g, NEW t, NSealedC(V1, H1, R1, S1, s, g, t)
    PROVE  NSealedC(V2, H2, R2, S2, s, g, t)
<1>0. PICK v \in Vers : \E Q \in SUBSET Members[v] : NormalQuorumC(V1, H1, R1, S1, v, Q, s, g, t)
    BY DEF NSealedC
<1>1. PICK Q \in SUBSET Members[v] : NormalQuorumC(V1, H1, R1, S1, v, Q, s, g, t)
    BY <1>0
<1>2. Q \subseteq Members[v] /\ Cardinality(Q) >= Quorum[v] BY <1>1 DEF NormalQuorumC
<1>3. \A x \in Q : Vote(v, x, s, g, t) \in V2 BY <1>1 DEF NormalQuorumC
<1>4. \A x \in Q : x \in Honest => NormalVoteC(V2, H2, R2, S2, v, x, s, g, t)
    <2> SUFFICES ASSUME NEW x \in Q, x \in Honest PROVE NormalVoteC(V2, H2, R2, S2, v, x, s, g, t)
        OBVIOUS
    <2>1. Vote(v, x, s, g, t) \in V1 /\ NormalVoteC(V1, H1, R1, S1, v, x, s, g, t) BY <1>1 DEF NormalQuorumC
    <2>2. H2[v][x][s] = H1[v][x][s] BY <2>1
    <2>3. \A u : DeathProofV(V1, u) => DeathProofV(V2, u) BY DeathMonotone
    <2>4. \A x0, s0, b : VoidR(R1, S1, x0, s0, b) => VoidR(R2, S2, x0, s0, b) BY DEF VoidR, FinalR
    <2>. QED BY <2>1, <2>2, <2>3, <2>4 DEF NormalVoteC
<1>5. NormalQuorumC(V2, H2, R2, S2, v, Q, s, g, t) BY <1>2, <1>3, <1>4 DEF NormalQuorumC
<1>. QED BY <1>5 DEF NSealedC

LEMMA StepFrame ==
    ASSUME NEW E, NEW x,
           NEW F1, NEW B1, NEW Z1, NEW M1, NEW R1, NEW T1,
           NEW F2, NEW B2, NEW Z2, NEW M2, NEW R2, NEW T2,
           F1[x - 1] \subseteq F2[x - 1],
           \A h \in Honest : h \in F1[x - 1] => \A s \in Sigils : B2[x - 1][h][s] = B1[x - 1][h][s],
           Z1[x - 1] \subseteq Z2[x - 1],
           \A m \in Honest : m \in Z1[x - 1] => \A s \in Sigils : M2[x - 1][m][s] = M1[x - 1][m][s],
           R1 \subseteq R2 /\ T1 \subseteq T2,
           StepCoversV(E, x, F1, B1, Z1, M1, R1, T1)
    PROVE  StepCoversV(E, x, F2, B2, Z2, M2, R2, T2)
<1>v. \A x0, s, b : VoidR(R1, T1, x0, s, b) => VoidR(R2, T2, x0, s, b) BY DEF VoidR, FinalR
<1>1. CASE \E F \in SUBSET Members[x - 1] :
            /\ Cardinality(F) >= Quorum[x - 1]
            /\ F \cap Honest \subseteq F1[x - 1]
            /\ \A h \in F \cap Honest, s \in Sigils : \A b \in B1[x - 1][h][s] :
                  b \in E[s] \/ VoidR(R1, T1, x, s, b)
    <2>1. PICK F \in SUBSET Members[x - 1] :
            /\ Cardinality(F) >= Quorum[x - 1]
            /\ F \cap Honest \subseteq F1[x - 1]
            /\ \A h \in F \cap Honest, s \in Sigils : \A b \in B1[x - 1][h][s] :
                  b \in E[s] \/ VoidR(R1, T1, x, s, b)
        BY <1>1
    <2>2. F \cap Honest \subseteq F2[x - 1] BY <2>1
    <2>3. \A h \in F \cap Honest, s \in Sigils : \A b \in B2[x - 1][h][s] :
              b \in E[s] \/ VoidR(R2, T2, x, s, b)
        BY <2>1, <1>v
    <2>. QED BY <2>1, <2>2, <2>3 DEF StepCoversV
<1>2. CASE \E T \in SUBSET Committee[x - 1] :
            /\ HasSucc(x - 1)
            /\ Cardinality(T) >= KQuorum[x - 1]
            /\ T \cap Honest \subseteq Z1[x - 1]
            /\ \A m \in T \cap Honest, s \in Sigils : \A b \in M1[x - 1][m][s] :
                  b \in E[s] \/ VoidR(R1, T1, x, s, b)
    <2>1. PICK T \in SUBSET Committee[x - 1] :
            /\ HasSucc(x - 1)
            /\ Cardinality(T) >= KQuorum[x - 1]
            /\ T \cap Honest \subseteq Z1[x - 1]
            /\ \A m \in T \cap Honest, s \in Sigils : \A b \in M1[x - 1][m][s] :
                  b \in E[s] \/ VoidR(R1, T1, x, s, b)
        BY <1>2
    <2>2. T \cap Honest \subseteq Z2[x - 1] BY <2>1
    <2>3. \A m \in T \cap Honest, s \in Sigils : \A b \in M2[x - 1][m][s] :
              b \in E[s] \/ VoidR(R2, T2, x, s, b)
        BY <2>1, <1>v
    <2>. QED BY <2>1, <2>2, <2>3 DEF StepCoversV
<1>. QED BY <1>1, <1>2 DEF StepCoversV

LEMMA StepMono ==
    ASSUME NEW E1, NEW E2, NEW x, NEW F1, NEW B1, NEW Z1, NEW M1, NEW R1, NEW T1,
           \A s \in Sigils : E1[s] \subseteq E2[s],
           StepCoversV(E1, x, F1, B1, Z1, M1, R1, T1)
    PROVE  StepCoversV(E2, x, F1, B1, Z1, M1, R1, T1)
BY DEF StepCoversV

LEMMA CEvBType ==
    ASSUME BaseC, NEW v \in Vers, NEW F, NEW XB, XB \in [Sigils -> SUBSET (Nat \X Tids)]
    PROVE  [s \in Sigils |-> EvB(v, F, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
<1> SUFFICES ASSUME NEW s \in Sigils, NEW b \in EvB(v, F, XB, s) PROVE b \in Nat \X Tids OBVIOUS
<1>1. b \in UNION { sb[v][h][s] : h \in F \cap Honest } \/ b \in XB[s] BY DEF EvB
<1>2. CASE b \in XB[s] BY <1>2
<1>3. CASE b \in UNION { sb[v][h][s] : h \in F \cap Honest }
    <2>1. PICK h \in F \cap Honest : b \in sb[v][h][s] BY <1>3
    <2>. QED BY <2>1 DEF BaseC, TypeOK
<1>. QED BY <1>1, <1>2, <1>3


LEMMA CEvDType ==
    ASSUME BaseC, NEW v \in Vers, NEW F, NEW XD, XD \in [Sigils -> SUBSET Tids],
           \A s \in Sigils : \A t \in XD[s] : DeathProof(t)
    PROVE  /\ [s \in Sigils |-> EvD(v, F, XD, s)] \in [Sigils -> SUBSET Tids]
           /\ \A s \in Sigils : \A t \in EvD(v, F, XD, s) : t \in Tids /\ DeathProof(t)
<1>1. \A s \in Sigils : \A t \in EvD(v, F, XD, s) : t \in Tids /\ DeathProof(t)
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW t \in EvD(v, F, XD, s) PROVE t \in Tids /\ DeathProof(t)
        OBVIOUS
    <2>1. t \in UNION { sd[v][h][s] : h \in F \cap Honest } \/ t \in XD[s] BY DEF EvD
    <2>2. CASE t \in XD[s] BY <2>2
    <2>3. CASE t \in UNION { sd[v][h][s] : h \in F \cap Honest }
        <3>1. PICK h \in F \cap Honest : t \in sd[v][h][s] BY <2>3
        <3>. QED BY <3>1 DEF BaseC, TypeOK, SnapDead
    <2>. QED BY <2>1, <2>2, <2>3
<1>. QED BY <1>1


LEMMA CEvMType ==
    ASSUME BaseC, NEW v \in Vers, NEW T, NEW XB, XB \in [Sigils -> SUBSET (Nat \X Tids)]
    PROVE  [s \in Sigils |-> EvM(v, T, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
<1> SUFFICES ASSUME NEW s \in Sigils, NEW b \in EvM(v, T, XB, s) PROVE b \in Nat \X Tids OBVIOUS
<1>1. b \in UNION { mir[v][m][s] : m \in T \cap Honest } \/ b \in XB[s] BY DEF EvM
<1>2. CASE b \in XB[s] BY <1>2
<1>3. CASE b \in UNION { mir[v][m][s] : m \in T \cap Honest }
    <2>1. PICK m \in T \cap Honest : b \in mir[v][m][s] BY <1>3
    <2>. QED BY <2>1 DEF BaseC, TypeOK
<1>. QED BY <1>1, <1>2, <1>3
=============================================================================
