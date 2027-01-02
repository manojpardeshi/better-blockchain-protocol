------------------------------ MODULE SigilCertSafetyProofs ------------------------------
(* SigilCertSafety.tla, proof part 3 of 3: what a handover keeps, one seal *)
(* per sigil from CInv, the certificate conjuncts, and the MAIN THEOREMS   *)
(* CSpecSafety, CSpecOneSealAcrossVersions, CSpecDeathProofsSound,         *)
(* CSpecHonestNoEquiv and CSpecFinalNeverSealed.                           *)
EXTENDS SigilCertSafetyHandover

(* ====================  WHAT A HANDOVER KEEPS  =========================== *)
(* A quorum of v1 voted, each for some transition of O.                     *)
Voted(v1, A, O, s, g) ==
    /\ A \subseteq Members[v1]
    /\ Cardinality(A) >= Quorum[v1]
    /\ \A h \in A \cap Honest : \E u \in O : HV(v1, h, s, g, u)
(* ... and E, read for v2, still binds s to one of them, which no earlier   *)
(* version's certificate can ever void.                                     *)
Inherits(E, v2, O, s, g) ==
    \E u \in O : /\ <<g, u>> \in E[s]
                 /\ \A c \in Vers : c < v2 => Blocked(c, s, <<g, u>>)

NF(n) == n \in Vers => \A s \in Sigils, b \in Nat \X Tids : Blocked(n, s, b) => ~Final(n, <<s, b>>)
HD(n) == n \in Vers =>
    \A v1 \in Vers : v1 < n =>
        \A s \in Sigils, g \in Nat, O \in SUBSET Tids, A \in SUBSET Members[v1] :
            Voted(v1, A, O, s, g) =>
                /\ \A w \in Honest : n \in adv[w] => Inherits(hev[n][w], n, O, s, g)
                /\ \A m \in Honest : m \in sa[n] => Inherits(mir[n][m], n, O, s, g)

PN(n) == NF(n) /\ HD(n)

LEMMA HeldStep ==
    ASSUME BaseC, Cert, NEW n \in Nat, \A m \in 0..(n-1) : NF(m) /\ HD(m)
    PROVE  NF(n) /\ HD(n)
<1>i. /\ TypeOK /\ FrozenAdv /\ SnapVotes /\ SnapEv /\ Lin /\ SLin /\ FenceShape /\ MirVotes
    BY DEF BaseC
<1>c. /\ CertSigned /\ CertNoHist /\ CertMirHist /\ CertVeto BY DEF Cert
<1>1. HD(n)
    <2> SUFFICES ASSUME n \in Vers, NEW v1 \in Vers, v1 < n, NEW s \in Sigils, NEW g \in Nat,
                        NEW O \in SUBSET Tids, NEW A \in SUBSET Members[v1], Voted(v1, A, O, s, g)
                 PROVE  /\ \A w \in Honest : n \in adv[w] => Inherits(hev[n][w], n, O, s, g)
                        /\ \A m \in Honest : m \in sa[n] => Inherits(mir[n][m], n, O, s, g)
        BY DEF HD
    <2>vn. v1 \in Nat /\ n # 0 BY VersType
    <2> DEFINE p == n - 1
    <2> SUFFICES ASSUME NEW E, p \in Vers, StepCoversV(E, n, fr, sb, fz, mir, rc, rs)
                 PROVE  Inherits(E, n, O, s, g)
        BY <2>vn, <1>i DEF Lin, SLin, StepCovers
    <2>pn. p \in Nat /\ p \in 0..(n-1) /\ p < n BY VersType, <2>vn
    (* an entry blocked below n cannot be dropped by a reading for n         *)
    <2>keep. \A u \in O : (\A c \in Vers : c < n => Blocked(c, s, <<g, u>>))
                              => ~VoidR(rc, rs, n, s, <<g, u>>)
        <3> SUFFICES ASSUME NEW u \in O, \A c \in Vers : c < n => Blocked(c, s, <<g, u>>),
                            NEW c \in Vers, c < n, FinalR(rc, rs, c, <<s, <<g, u>>>>)
                     PROVE  FALSE
            BY DEF VoidR, Older
        <3>1. c \in 0..(n-1) BY VersType
        <3>2. NF(c) BY <3>1
        <3>3. <<g, u>> \in Nat \X Tids OBVIOUS
        <3>. QED BY <3>2, <3>3 DEF NF, Final
    <2>1. CASE \E F \in SUBSET Members[p] :
                  /\ Cardinality(F) >= Quorum[p]
                  /\ F \cap Honest \subseteq fr[p]
                  /\ \A h \in F \cap Honest, s2 \in Sigils : \A b \in sb[p][h][s2] :
                        b \in E[s2] \/ VoidR(rc, rs, n, s2, b)
        <3>1. PICK F \in SUBSET Members[p] :
                  /\ Cardinality(F) >= Quorum[p]
                  /\ F \cap Honest \subseteq fr[p]
                  /\ \A h \in F \cap Honest, s2 \in Sigils : \A b \in sb[p][h][s2] :
                        b \in E[s2] \/ VoidR(rc, rs, n, s2, b)
            BY <2>1
        <3> SUFFICES \E h \in F \cap Honest, u \in O :
                         /\ <<g, u>> \in sb[p][h][s]
                         /\ \A c \in Vers : c < n => Blocked(c, s, <<g, u>>)
            BY <3>1, <2>keep DEF Inherits
        <3>2. CASE v1 = p
            <4>1. PICK h \in A \cap F : h \in Honest
                BY <3>2, <3>1, HonestInBothQuorums DEF Voted
            <4>2. PICK u \in O : HV(p, h, s, g, u) BY <4>1, <3>2 DEF Voted
            <4>3. h \in fr[p] BY <4>1, <3>1
            <4>4. <<g, u>> \in sb[p][h][s] BY <4>1, <4>2, <4>3, <1>i DEF SnapVotes
            <4>5. \A c \in Vers : c < n => Blocked(c, s, <<g, u>>)
                <5> SUFFICES ASSUME NEW c \in Vers, c < n PROVE Blocked(c, s, <<g, u>>) OBVIOUS
                <5>1. c <= p BY VersType
                <5>. QED BY <5>1, <4>1, <4>2, <1>c DEF CertVeto
            <4>. QED BY <4>1, <4>4, <4>5
        <3>3. CASE v1 < p
            <4>1. PICK h \in F : h \in Honest BY <3>1, QuorumHasHonest
            <4>2. h \in fr[p] BY <4>1, <3>1
            <4>3. p \in adv[h] BY <4>1, <4>2, <1>i DEF FrozenAdv
            <4>4. HD(p) BY <2>pn
            <4>5. Inherits(hev[p][h], p, O, s, g) BY <4>1, <4>3, <4>4, <3>3 DEF HD
            <4>6. PICK u \in O : /\ <<g, u>> \in hev[p][h][s]
                                 /\ \A c \in Vers : c < p => Blocked(c, s, <<g, u>>)
                BY <4>5 DEF Inherits
            <4>7. <<g, u>> \in sb[p][h][s] BY <4>1, <4>2, <4>6, <1>i DEF SnapEv
            <4>8. Blocked(p, s, <<g, u>>)
                <5>0. <<g, u>> \in Nat \X Tids OBVIOUS
                <5>1. <<p, h, <<s, <<g, u>>>>>> \notin rc BY <5>0, <4>1, <4>6, <1>c DEF CertNoHist
                <5>. QED BY <5>1, <4>1, <4>2 DEF Blocked
            <4>9. \A c \in Vers : c < n => Blocked(c, s, <<g, u>>)
                <5> SUFFICES ASSUME NEW c \in Vers, c < n PROVE Blocked(c, s, <<g, u>>) OBVIOUS
                <5>1. c < p \/ c = p BY VersType
                <5>. QED BY <5>1, <4>6, <4>8
            <4>. QED BY <4>1, <4>7, <4>9
        <3>. QED BY <3>2, <3>3, <2>vn, VersType
    <2>2. CASE \E T \in SUBSET Committee[p] :
                  /\ HasSucc(p)
                  /\ Cardinality(T) >= KQuorum[p]
                  /\ T \cap Honest \subseteq fz[p]
                  /\ \A m \in T \cap Honest, s2 \in Sigils : \A b \in mir[p][m][s2] :
                        b \in E[s2] \/ VoidR(rc, rs, n, s2, b)
        <3>1. PICK T \in SUBSET Committee[p] :
                  /\ HasSucc(p)
                  /\ Cardinality(T) >= KQuorum[p]
                  /\ T \cap Honest \subseteq fz[p]
                  /\ \A m \in T \cap Honest, s2 \in Sigils : \A b \in mir[p][m][s2] :
                        b \in E[s2] \/ VoidR(rc, rs, n, s2, b)
            BY <2>2
        <3> SUFFICES \E m \in T \cap Honest, u \in O :
                         /\ <<g, u>> \in mir[p][m][s]
                         /\ \A c \in Vers : c < n => Blocked(c, s, <<g, u>>)
            BY <3>1, <2>keep DEF Inherits
        <3>2. CASE v1 = p
            <4>1. PICK h \in A : h \in Honest BY <3>2, QuorumHasHonest DEF Voted
            <4>2. PICK u \in O : HV(p, h, s, g, u) BY <4>1, <3>2 DEF Voted
            <4>3. MirQ(p, s, g, u) BY <4>1, <4>2, <3>1, <1>i DEF MirVotes
            <4>4. PICK A2 \in SUBSET Committee[p] :
                    /\ Cardinality(A2) >= KQuorum[p]
                    /\ \A m \in A2 \cap Honest : <<g, u>> \in mir[p][m][s]
                BY <4>3 DEF MirQ, MirQV
            <4>5. PICK m \in A2 \cap T : m \in Honest BY <3>1, <4>4, HonestInBothKQuorums
            <4>6. \A c \in Vers : c < n => Blocked(c, s, <<g, u>>)
                <5> SUFFICES ASSUME NEW c \in Vers, c < n PROVE Blocked(c, s, <<g, u>>) OBVIOUS
                <5>1. c <= p BY VersType
                <5>. QED BY <5>1, <4>1, <4>2, <1>c DEF CertVeto
            <4>. QED BY <4>4, <4>5, <4>6
        <3>3. CASE v1 < p
            <4>1. PICK m \in T : m \in Honest BY <3>1, KQuorumHasHonest
            <4>2. m \in fz[p] BY <4>1, <3>1
            <4>3. m \in sa[p] BY <4>2, <1>i DEF FenceShape
            <4>4. HD(p) BY <2>pn
            <4>5. Inherits(mir[p][m], p, O, s, g) BY <4>1, <4>3, <4>4, <3>3 DEF HD
            <4>6. PICK u \in O : /\ <<g, u>> \in mir[p][m][s]
                                 /\ \A c \in Vers : c < p => Blocked(c, s, <<g, u>>)
                BY <4>5 DEF Inherits
            <4>8. Blocked(p, s, <<g, u>>)
                <5>0. <<g, u>> \in Nat \X Tids OBVIOUS
                <5>1. CASE <<p, m, <<s, <<g, u>>>>>> \in rs
                    BY <5>1, <5>0, <4>1, <4>6, <1>c DEF CertMirHist
                <5>2. CASE <<p, m, <<s, <<g, u>>>>>> \notin rs
                    BY <5>2, <4>1, <4>2, <3>1 DEF Blocked
                <5>. QED BY <5>1, <5>2
            <4>9. \A c \in Vers : c < n => Blocked(c, s, <<g, u>>)
                <5> SUFFICES ASSUME NEW c \in Vers, c < n PROVE Blocked(c, s, <<g, u>>) OBVIOUS
                <5>1. c < p \/ c = p BY VersType
                <5>. QED BY <5>1, <4>6, <4>8
            <4>. QED BY <4>1, <4>6, <4>9
        <3>. QED BY <3>2, <3>3, <2>vn, VersType
    <2>. QED BY <2>1, <2>2 DEF StepCoversV
<1>2. NF(n)
    <2> SUFFICES ASSUME n \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, Blocked(n, s, b),
                        Final(n, <<s, b>>)
                 PROVE  FALSE
        BY DEF NF
    <2>1. CASE \E h \in Members[n] \cap Honest : <<n, h, <<s, b>>>> \notin rc
        BY <2>1 DEF Final, FinalR
    <2>2. CASE \E m \in Committee[n] \cap Honest : <<n, m, <<s, b>>>> \notin rs
        BY <2>2 DEF Final, FinalR
    <2>3. CASE \E va \in Vers : va < n /\ SealedIn(va, s, b[1], b[2])
        <3>1. PICK va \in Vers : va < n /\ SealedIn(va, s, b[1], b[2]) BY <2>3
        <3> DEFINE A == VotersV(votes, va, s, b[1], b[2])
        <3>2. Voted(va, A, {b[2]}, s, b[1])
            BY <3>1 DEF Voted, VotersV, SealedIn, SealedInV, HV
        <3>3. PICK h \in Members[n] : h \in Honest BY MemberHonest
        <3>4. <<n, h, <<s, b>>>> \in rc BY <3>3, <2>3 DEF Final, FinalR
        <3>5. <<s, b>> \in Names BY DEF Names
        <3>6. n \in adv[h] /\ b \notin hev[n][h][s]
            BY <3>3, <3>4, <3>5, <1>c DEF CertSigned, CertNoHist
        <3>7. Inherits(hev[n][h], n, {b[2]}, s, b[1])
            <4>1. /\ b[1] \in Nat /\ {b[2]} \in SUBSET Tids /\ A \in SUBSET Members[va]
                BY DEF VotersV
            <4>. QED BY <4>1, <3>1, <3>2, <3>3, <3>6, <1>1 DEF HD
        <3>8. <<b[1], b[2]>> \in hev[n][h][s] BY <3>7 DEF Inherits
        <3>. QED BY <3>6, <3>8
    <2>. QED BY <2>1, <2>2, <2>3 DEF Blocked
<1>. QED BY <1>1, <1>2

LEMMA HeldAll ==
    ASSUME BaseC, Cert
    PROVE  \A n \in Nat : NF(n) /\ HD(n)
<1>1. \A n \in Nat : (\A m \in 0..(n-1) : PN(m)) => PN(n)
    <2> SUFFICES ASSUME NEW n \in Nat, \A m \in 0..(n-1) : PN(m) PROVE PN(n) OBVIOUS
    <2>1. \A m \in 0..(n-1) : NF(m) /\ HD(m) BY DEF PN
    <2>2. NF(n) /\ HD(n) BY <2>1, HeldStep
    <2>. QED BY <2>2 DEF PN
<1> DEFINE Q(n) == \A m \in 0..n : PN(m)
<1>2. Q(0)
    <2>1. \A m \in 0..(0-1) : PN(m) OBVIOUS
    <2>2. PN(0) BY <2>1, <1>1
    <2>. QED BY <2>2
<1>3. \A n \in Nat : Q(n) => Q(n+1)
    <2> SUFFICES ASSUME NEW n \in Nat, Q(n) PROVE Q(n+1) OBVIOUS
    <2>1. \A m \in 0..((n+1)-1) : PN(m) OBVIOUS
    <2>2. PN(n+1) BY <2>1, <1>1
    <2>. QED BY <2>2
<1> HIDE DEF Q
<1>4. \A n \in Nat : Q(n) BY <1>2, <1>3, NatInduction, Isa
<1>. QED BY <1>4 DEF Q, PN

(* A seal blocks the certificate of EVERY version.                          *)
LEMMA SealedBlocks ==
    ASSUME BaseC, Cert, NEW c \in Vers, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
           Sealed(s, g, t)
    PROVE  Blocked(c, s, <<g, t>>)
<1>1. PICK va \in Vers : SealedIn(va, s, g, t) BY DEF Sealed, SealedV, SealedIn
<1>vn. c \in Nat /\ va \in Nat BY VersType
<1>2. CASE va < c BY <1>1, <1>2 DEF Blocked
<1>3. CASE c <= va
    <2>1. VotersV(votes, va, s, g, t) \subseteq Members[va] BY DEF VotersV
    <2>2. Cardinality(VotersV(votes, va, s, g, t)) >= Quorum[va] BY <1>1 DEF SealedIn, SealedInV
    <2>3. PICK h \in VotersV(votes, va, s, g, t) : h \in Honest BY <2>1, <2>2, QuorumHasHonest
    <2>4. HV(va, h, s, g, t) BY <2>3 DEF VotersV, HV
    <2>. QED BY <2>3, <2>4, <1>3 DEF Cert, CertVeto
<1>. QED BY <1>vn, <1>2, <1>3

LEMMA BlockedNotFinal ==
    ASSUME BaseC, Cert, NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, Blocked(c, s, b)
    PROVE  ~Final(c, <<s, b>>)
<1>1. c \in Nat BY VersType
<1>. QED BY <1>1, HeldAll DEF NF

(* What replaces the base proof's InheritVote.                              *)
InheritAll ==
    \A w \in Honest, v2 \in Vers, v1 \in Vers, s \in Sigils, g \in Nat, O \in SUBSET Tids :
        \A A \in SUBSET Members[v1] :
            (v2 \in adv[w] /\ v1 < v2 /\ Voted(v1, A, O, s, g))
                => \E u \in O : <<g, u>> \in hev[v2][w][s] /\ ~VoidR(rc, rs, v2, s, <<g, u>>)

LEMMA Inherit ==
    ASSUME BaseC, Cert
    PROVE  InheritAll
<1> SUFFICES ASSUME NEW w \in Honest, NEW v2 \in Vers, NEW v1 \in Vers, NEW s \in Sigils,
                    NEW g \in Nat, NEW O \in SUBSET Tids, NEW A \in SUBSET Members[v1],
                    v2 \in adv[w], v1 < v2, Voted(v1, A, O, s, g)
             PROVE  \E u \in O : <<g, u>> \in hev[v2][w][s] /\ ~VoidR(rc, rs, v2, s, <<g, u>>)
    BY DEF InheritAll
<1>0. v2 \in Nat BY VersType
<1>1. HD(v2) BY <1>0, HeldAll
<1>2. Inherits(hev[v2][w], v2, O, s, g) BY <1>0, <1>1 DEF HD
<1>3. PICK u \in O : /\ <<g, u>> \in hev[v2][w][s]
                     /\ \A c \in Vers : c < v2 => Blocked(c, s, <<g, u>>)
    BY <1>2 DEF Inherits
<1>4. ~VoidR(rc, rs, v2, s, <<g, u>>)
    <2> SUFFICES ASSUME NEW c \in Vers, c < v2, FinalR(rc, rs, c, <<s, <<g, u>>>>) PROVE FALSE
        BY DEF VoidR, Older
    <2>1. <<g, u>> \in Nat \X Tids OBVIOUS
    <2>. QED BY <2>1, <1>3, BlockedNotFinal DEF Final
<1>. QED BY <1>3, <1>4

(* ... when the quorum voted for one transition.                            *)
InheritOneAll ==
    \A w \in Honest, v2 \in Vers, v1 \in Vers, s \in Sigils, g \in Nat, tt \in Tids :
        \A A \in SUBSET Members[v1] :
            (v2 \in adv[w] /\ v1 < v2 /\ Cardinality(A) >= Quorum[v1]
                 /\ \A h \in A \cap Honest : HV(v1, h, s, g, tt))
                => <<g, tt>> \in hev[v2][w][s] /\ ~VoidR(rc, rs, v2, s, <<g, tt>>)

LEMMA InheritOne ==
    ASSUME BaseC, Cert
    PROVE  InheritOneAll
<1> SUFFICES ASSUME NEW w \in Honest, NEW v2 \in Vers, NEW v1 \in Vers, NEW s \in Sigils,
                    NEW g \in Nat, NEW tt \in Tids, NEW A \in SUBSET Members[v1],
                    v2 \in adv[w], v1 < v2, Cardinality(A) >= Quorum[v1],
                    \A h \in A \cap Honest : HV(v1, h, s, g, tt)
             PROVE  <<g, tt>> \in hev[v2][w][s] /\ ~VoidR(rc, rs, v2, s, <<g, tt>>)
    BY DEF InheritOneAll
<1> DEFINE O == {tt}
<1>1. O \in SUBSET Tids OBVIOUS
<1>2. Voted(v1, A, O, s, g) BY DEF Voted
<1> HIDE DEF O
<1>3. InheritAll BY Inherit
<1>4. \E u \in O : <<g, u>> \in hev[v2][w][s] /\ ~VoidR(rc, rs, v2, s, <<g, u>>)
    BY <1>1, <1>2, <1>3 DEF InheritAll
<1>. QED BY <1>4 DEF O

(* Two normal quorums for different tids at one (s, g) never coexist, in  *)
(* any versions.                                                           *)
LEMMA CTwoNormal ==
    ASSUME BaseC, Cert, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids, NEW u \in Tids, t # u,
           NEW va \in Vers, NEW Qa, NormalQuorumS(va, Qa, s, g, t),
           NEW vb \in Vers, NEW Qb, NormalQuorumS(vb, Qb, s, g, u)
    PROVE  FALSE
<1>inh. InheritOneAll BY InheritOne
<1>a. /\ Qa \subseteq Members[va] /\ Cardinality(Qa) >= Quorum[va]
      /\ \A x \in Qa : HV(va, x, s, g, t) /\ (x \in Honest => NormalVoteS(va, x, s, g, t))
    BY DEF NormalQuorumS, NormalQuorumC, HV, NormalVoteS
<1>b. /\ Qb \subseteq Members[vb] /\ Cardinality(Qb) >= Quorum[vb]
      /\ \A x \in Qb : HV(vb, x, s, g, u) /\ (x \in Honest => NormalVoteS(vb, x, s, g, u))
    BY DEF NormalQuorumS, NormalQuorumC, HV, NormalVoteS
<1>vn. va \in Nat /\ vb \in Nat BY VersType
<1>1. CASE va = vb
    <2>1. PICK x \in Qa \cap Qb : x \in Honest BY <1>1, <1>a, <1>b, HonestInBothQuorums
    <2>2. HV(va, x, s, g, t) /\ HV(vb, x, s, g, u) BY <2>1, <1>a, <1>b
    <2>. QED BY <2>1, <2>2 DEF BaseC, NoEquiv, HonestNoEquiv
<1>2. CASE va < vb
    <2>1. PICK y \in Qb : y \in Honest BY <1>b, QuorumHasHonest
    <2>2. HV(vb, y, s, g, u) /\ NormalVoteS(vb, y, s, g, u) BY <2>1, <1>b
    <2>3. vb \in adv[y] BY <2>1, <2>2, CVoteAdv
    <2>4. /\ Qa \in SUBSET Members[va] /\ Cardinality(Qa) >= Quorum[va]
          /\ \A h \in Qa \cap Honest : HV(va, h, s, g, t)
        BY <1>a
    <2>5. <<g, t>> \in hev[vb][y][s] /\ ~VoidR(rc, rs, vb, s, <<g, t>>)
        BY <1>2, <2>1, <2>3, <2>4, <1>inh DEF InheritOneAll
    <2>. QED BY <2>2, <2>5 DEF NormalVoteS, NormalVoteC
<1>3. CASE vb < va
    <2>1. PICK x \in Qa : x \in Honest BY <1>a, QuorumHasHonest
    <2>2. HV(va, x, s, g, t) /\ NormalVoteS(va, x, s, g, t) BY <2>1, <1>a
    <2>3. va \in adv[x] BY <2>1, <2>2, CVoteAdv
    <2>4. /\ Qb \in SUBSET Members[vb] /\ Cardinality(Qb) >= Quorum[vb]
          /\ \A h \in Qb \cap Honest : HV(vb, h, s, g, u)
        BY <1>b
    <2>5. <<g, u>> \in hev[va][x][s] /\ ~VoidR(rc, rs, va, s, <<g, u>>)
        BY <1>3, <2>1, <2>3, <2>4, <1>inh DEF InheritOneAll
    <2>. QED BY <2>2, <2>5 DEF NormalVoteS, NormalVoteC
<1>. QED BY <1>vn, <1>1, <1>2, <1>3

(* A quorum of any version voting against t at (s, g) and a normal quorum *)
(* for t at (s, g) never coexist.                                          *)
LEMMA CAgainstVsNormal ==
    ASSUME BaseC, Cert, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
           NEW v1 \in Vers, Cardinality(Against(v1, s, g, t)) >= Quorum[v1],
           NEW va \in Vers, NEW Qa, NormalQuorumS(va, Qa, s, g, t)
    PROVE  FALSE
<1>inh. InheritOneAll BY InheritOne
<1>inha. InheritAll BY Inherit
<1> DEFINE A == Against(v1, s, g, t)
<1>A. /\ A \subseteq Members[v1]
      /\ \A x \in A : \E u \in Tids : u # t /\ HV(v1, x, s, g, u)
    BY DEF Against, AgainstV, HV
<1>a. /\ Qa \subseteq Members[va] /\ Cardinality(Qa) >= Quorum[va]
      /\ \A x \in Qa : HV(va, x, s, g, t) /\ (x \in Honest => NormalVoteS(va, x, s, g, t))
    BY DEF NormalQuorumS, NormalQuorumC, HV, NormalVoteS
<1>vn. v1 \in Nat /\ va \in Nat BY VersType
<1>1. CASE v1 = va
    <2>1. PICK x \in A \cap Qa : x \in Honest BY <1>1, <1>A, <1>a, HonestInBothQuorums
    <2>2. PICK u \in Tids : u # t /\ HV(v1, x, s, g, u) BY <2>1, <1>A
    <2>3. HV(va, x, s, g, t) BY <2>1, <1>a
    <2>. QED BY <2>1, <2>2, <2>3 DEF BaseC, NoEquiv, HonestNoEquiv
<1>2. CASE v1 < va
    <2>1. PICK y \in Qa : y \in Honest BY <1>a, QuorumHasHonest
    <2>2. HV(va, y, s, g, t) /\ NormalVoteS(va, y, s, g, t) BY <2>1, <1>a
    <2>3. va \in adv[y] BY <2>1, <2>2, CVoteAdv
    <2>4. Voted(v1, A, Tids \ {t}, s, g) /\ A \in SUBSET Members[v1] BY <1>A DEF Voted
    <2>6. PICK u \in Tids \ {t} : <<g, u>> \in hev[va][y][s] /\ ~VoidR(rc, rs, va, s, <<g, u>>)
        BY <1>2, <2>1, <2>3, <2>4, <1>inha DEF InheritAll
    <2>. QED BY <2>2, <2>6 DEF NormalVoteS, NormalVoteC
<1>3. CASE va < v1
    <2>1. PICK x \in A : x \in Honest BY <1>A, QuorumHasHonest
    <2>2. PICK u \in Tids : u # t /\ HV(v1, x, s, g, u) BY <2>1, <1>A
    <2>3. v1 \in adv[x] BY <2>1, <2>2, CVoteAdv
    <2>4. /\ Qa \in SUBSET Members[va] /\ Cardinality(Qa) >= Quorum[va]
          /\ \A h \in Qa \cap Honest : HV(va, h, s, g, t)
        BY <1>a
    <2>5. <<g, t>> \in hev[v1][x][s] /\ ~VoidR(rc, rs, v1, s, <<g, t>>)
        BY <1>3, <2>1, <2>3, <2>4, <1>inh DEF InheritOneAll
    <2>6. NormalVoteS(v1, x, s, g, u) \/ NSealedS(s, g, u) BY <2>1, <2>2 DEF BaseC, VoteJustC
    <2>7. CASE NormalVoteS(v1, x, s, g, u) BY <2>7, <2>5, <2>2 DEF NormalVoteS, NormalVoteC
    <2>8. CASE NSealedS(s, g, u)
        <3>0. PICK vb \in Vers : \E Qb \in SUBSET Members[vb] : NormalQuorumS(vb, Qb, s, g, u)
            BY <2>8 DEF NSealedS, NSealedC, NormalQuorumS
        <3>1. PICK Qb \in SUBSET Members[vb] : NormalQuorumS(vb, Qb, s, g, u) BY <3>0
        <3>. QED BY <3>1, <2>2, CTwoNormal
    <2>. QED BY <2>6, <2>7, <2>8
<1>. QED BY <1>vn, <1>1, <1>2, <1>3

(* The core of Lemmas 1 and 2 across versions.                             *)
LEMMA CAgainstExcludesSeal ==
    ASSUME BaseC, Cert, NEW v1 \in Vers, NEW v2 \in Vers, NEW s \in Sigils, NEW g \in Nat,
           NEW t \in Tids,
           Cardinality(Against(v1, s, g, t)) >= Quorum[v1], SealedIn(v2, s, g, t)
    PROVE  FALSE
<1>1. Sealed(s, g, t) BY DEF Sealed, SealedV, SealedIn
<1>2. NSealedS(s, g, t) BY <1>1 DEF BaseC, SealedNormalC
<1>3. PICK va \in Vers : \E Qa \in SUBSET Members[va] : NormalQuorumS(va, Qa, s, g, t)
    BY <1>2 DEF NSealedS, NSealedC, NormalQuorumS
<1>4. PICK Qa \in SUBSET Members[va] : NormalQuorumS(va, Qa, s, g, t) BY <1>3
<1>. QED BY <1>4, CAgainstVsNormal

(* Two seals of s at g1 < g2, in any versions: the lower one is dead.      *)
LEMMA CSealOrder ==
    ASSUME BaseC, Cert, NEW v1 \in Vers, NEW v2 \in Vers, NEW s \in Sigils,
           NEW g1 \in Nat, NEW g2 \in Nat, NEW t1 \in Tids, NEW t2 \in Tids,
           SealedIn(v1, s, g1, t1), SealedIn(v2, s, g2, t2), g1 < g2
    PROVE  DeathProof(t1)
<1>inh. InheritOneAll BY InheritOne
<1>1. NSealedS(s, g1, t1) BY DEF BaseC, SealedNormalC, Sealed, SealedV, SealedIn
<1>2. NSealedS(s, g2, t2) BY DEF BaseC, SealedNormalC, Sealed, SealedV, SealedIn
<1>3. PICK va \in Vers : \E Qa \in SUBSET Members[va] : NormalQuorumS(va, Qa, s, g1, t1)
    BY <1>1 DEF NSealedS, NSealedC, NormalQuorumS
<1>3b. PICK Qa \in SUBSET Members[va] : NormalQuorumS(va, Qa, s, g1, t1) BY <1>3
<1>4. PICK vb \in Vers : \E Qb \in SUBSET Members[vb] : NormalQuorumS(vb, Qb, s, g2, t2)
    BY <1>2 DEF NSealedS, NSealedC, NormalQuorumS
<1>4b. PICK Qb \in SUBSET Members[vb] : NormalQuorumS(vb, Qb, s, g2, t2) BY <1>4
<1>a. /\ Qa \subseteq Members[va] /\ Cardinality(Qa) >= Quorum[va]
      /\ \A x \in Qa : HV(va, x, s, g1, t1) /\ (x \in Honest => NormalVoteS(va, x, s, g1, t1))
    BY <1>3b DEF NormalQuorumS, NormalQuorumC, HV, NormalVoteS
<1>b. /\ Qb \subseteq Members[vb] /\ Cardinality(Qb) >= Quorum[vb]
      /\ \A x \in Qb : HV(vb, x, s, g2, t2) /\ (x \in Honest => NormalVoteS(vb, x, s, g2, t2))
    BY <1>4b DEF NormalQuorumS, NormalQuorumC, HV, NormalVoteS
<1>vn. va \in Nat /\ vb \in Nat BY VersType
<1>5. CASE va = vb
    <2>1. PICK x \in Qa \cap Qb : x \in Honest BY <1>5, <1>a, <1>b, HonestInBothQuorums
    <2>2. HV(va, x, s, g1, t1) /\ HV(va, x, s, g2, t2) BY <1>5, <2>1, <1>a, <1>b
    <2>. QED BY <2>1, <2>2 DEF BaseC, RelDisc
<1>6. CASE va < vb
    <2>1. PICK y \in Qb : y \in Honest BY <1>b, QuorumHasHonest
    <2>2. HV(vb, y, s, g2, t2) /\ NormalVoteS(vb, y, s, g2, t2) BY <2>1, <1>b
    <2>3. vb \in adv[y] BY <2>1, <2>2, CVoteAdv
    <2>4. /\ Qa \in SUBSET Members[va] /\ Cardinality(Qa) >= Quorum[va]
          /\ \A h \in Qa \cap Honest : HV(va, h, s, g1, t1)
        BY <1>a
    <2>5. <<g1, t1>> \in hev[vb][y][s] /\ ~VoidR(rc, rs, vb, s, <<g1, t1>>)
        BY <1>6, <2>1, <2>3, <2>4, <1>inh DEF InheritOneAll
    <2>. QED BY <2>2, <2>5 DEF NormalVoteS, NormalVoteC, DeathProof
<1>7. CASE vb < va
    <2>1. PICK x \in Qa : x \in Honest BY <1>a, QuorumHasHonest
    <2>2. HV(va, x, s, g1, t1) /\ NormalVoteS(va, x, s, g1, t1) BY <2>1, <1>a
    <2>3. va \in adv[x] BY <2>1, <2>2, CVoteAdv
    <2>4. /\ Qb \in SUBSET Members[vb] /\ Cardinality(Qb) >= Quorum[vb]
          /\ \A h \in Qb \cap Honest : HV(vb, h, s, g2, t2)
        BY <1>b
    <2>5. <<g2, t2>> \in hev[va][x][s] /\ ~VoidR(rc, rs, va, s, <<g2, t2>>)
        BY <1>7, <2>1, <2>3, <2>4, <1>inh DEF InheritOneAll
    <2>6. FALSE BY <2>2, <2>5 DEF NormalVoteS, NormalVoteC
    <2>. QED BY <2>6
<1>. QED BY <1>vn, <1>5, <1>6, <1>7

(* SPEC Section 8 Lemma 1, across ALL charter versions.                     *)
THEOREM CInv_OneSeal == CInv => OneSealAcrossVersions
<1>. SUFFICES ASSUME BaseC, Cert, NEW s \in Sigils, NEW g \in Nat, NEW t1 \in Tids, NEW t2 \in Tids,
                     Sealed(s, g, t1), Sealed(s, g, t2), t1 # t2
              PROVE  FALSE
    BY DEF CInv, OneSealAcrossVersions
<1>1. PICK v1 \in Vers : SealedIn(v1, s, g, t1) BY DEF Sealed, SealedV, SealedIn
<1>2. PICK v2 \in Vers : SealedIn(v2, s, g, t2) BY DEF Sealed, SealedV, SealedIn
<1>3. Cardinality(Against(v2, s, g, t1)) >= Quorum[v2]
    BY <1>2, SealedAgainst DEF SealedIn, Against
<1>. QED BY <1>1, <1>3, CAgainstExcludesSeal

(* SPEC Section 8 Lemma 2, across ALL charter versions.                     *)
THEOREM CInv_DeathProofsSound == CInv => DeathProofsSound
<1>. SUFFICES ASSUME BaseC, Cert, NEW t \in Tids, DeathProof(t), Complete(t)
              PROVE  FALSE
    BY DEF CInv, DeathProofsSound
<1>1. PICK p \in Header[t] : \E v \in Vers :
          Cardinality(AgainstV(votes, v, p[1], p[2], t)) >= Quorum[v]
    BY DeathAgainst DEF DeathProof
<1>2. PICK v \in Vers : Cardinality(Against(v, p[1], p[2], t)) >= Quorum[v] BY <1>1 DEF Against
<1>3. p \in Sigils \X Nat BY HeaderType DEF ValidHeader
<1>4. Sealed(p[1], p[2], t) BY DEF Complete, CompleteV, Sealed
<1>5. PICK v2 \in Vers : SealedIn(v2, p[1], p[2], t) BY <1>4 DEF Sealed, SealedV, SealedIn
<1>. QED BY <1>2, <1>3, <1>5, CAgainstExcludesSeal

(* ======================  THE SAFETY THEOREM (SPEC 8)  ==================== *)
THEOREM CInv_Safety == CInv => Safety
<1>. SUFFICES ASSUME BaseC, Cert,
                     NEW t1 \in Tids, NEW t2 \in Tids,
                     t1 # t2, Complete(t1), Complete(t2),
                     NEW s, s \in SigilsOf(t1) \cap SigilsOf(t2)
              PROVE  FALSE
    BY DEF CInv, Safety
<1>osg. OneSealAcrossVersions BY CInv_OneSeal DEF CInv
<1>dps. DeathProofsSound BY CInv_DeathProofsSound DEF CInv
<1>p1. PICK g1 \in Nat : <<s, g1>> \in Header[t1]
    BY HeaderType DEF SigilsOf, ValidHeader
<1>p2. PICK g2 \in Nat : <<s, g2>> \in Header[t2]
    BY HeaderType DEF SigilsOf, ValidHeader
<1>sg. s \in Sigils BY <1>p1, HeaderType DEF ValidHeader
<1>se1. Sealed(s, g1, t1) BY <1>p1 DEF Complete, CompleteV, Sealed
<1>se2. Sealed(s, g2, t2) BY <1>p2 DEF Complete, CompleteV, Sealed
<1>1. CASE g1 = g2
    BY <1>1, <1>se1, <1>se2, <1>sg, <1>osg DEF OneSealAcrossVersions
<1>2. CASE g1 < g2
    <2>1. PICK v1 \in Vers : SealedIn(v1, s, g1, t1) BY <1>se1 DEF Sealed, SealedV, SealedIn
    <2>2. PICK v2 \in Vers : SealedIn(v2, s, g2, t2) BY <1>se2 DEF Sealed, SealedV, SealedIn
    <2>3. DeathProof(t1) BY <1>2, <1>sg, <2>1, <2>2, CSealOrder
    <2>. QED BY <2>3, <1>dps DEF DeathProofsSound
<1>3. CASE g2 < g1
    <2>1. PICK v1 \in Vers : SealedIn(v1, s, g1, t1) BY <1>se1 DEF Sealed, SealedV, SealedIn
    <2>2. PICK v2 \in Vers : SealedIn(v2, s, g2, t2) BY <1>se2 DEF Sealed, SealedV, SealedIn
    <2>3. DeathProof(t2) BY <1>3, <1>sg, <2>1, <2>2, CSealOrder
    <2>. QED BY <2>3, <1>dps DEF DeathProofsSound
<1>. QED BY <1>1, <1>2, <1>3, <1>p1, <1>p2, SMT

-----------------------------------------------------------------------
(* No version ever seals what a final certificate names.                    *)
THEOREM CInv_FinalNeverSealed == CInv => FinalNeverSealed
<1>. SUFFICES ASSUME BaseC, Cert, NEW c \in Vers, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                     Final(c, <<s, <<g, t>>>>), Sealed(s, g, t)
              PROVE  FALSE
    BY DEF CInv, FinalNeverSealed
<1>1. Blocked(c, s, <<g, t>>) BY SealedBlocks
<1>2. <<g, t>> \in Nat \X Tids OBVIOUS
<1>. QED BY <1>1, <1>2, BlockedNotFinal

(* ==================  the certificate conjuncts  ========================= *)
(* Every action but RECEIPT: the receipts do not change, and what Blocked   *)
(* reads only grows.                                                        *)
LEMMA CertKeep ==
    ASSUME BaseC, Cert, CertType', CertSnap',
           rc' = rc, rs' = rs,
           votes \subseteq votes',
           \A v \in Vers : fr[v] \subseteq fr'[v] /\ fz[v] \subseteq fz'[v] /\ sa[v] \subseteq sa'[v],
           \A h \in Honest, c \in Vers : c \in adv[h] => c \in adv'[h] /\ hev'[c][h] = hev[c][h],
           \A c \in Vers, m \in Honest, s \in Sigils : mir[c][m][s] \subseteq mir'[c][m][s],
           \A c \in Vers, h \in Honest : c \in adv[h] => nlog[c][h] \subseteq nlog'[c][h],
           \A c \in Vers, m \in Honest : m \in sa[c] => nmlog[c][m] \subseteq nmlog'[c][m],
           (* a receipted standby member that gains a bind: it is blocked *)
           \A c \in Vers, m \in Honest, s \in Sigils, b \in Nat \X Tids :
               (<<c, m, <<s, b>>>> \in rs /\ b \in mir'[c][m][s])
                   => b \in mir[c][m][s] \/ Blocked(c, s, b)',
           (* a new honest vote: blocked *)
           \A c \in Vers, x \in Vers, h \in Honest, s \in Sigils, g \in Nat, t \in Tids :
               (c <= x /\ HV(x, h, s, g, t)') => HV(x, h, s, g, t) \/ Blocked(c, s, <<g, t>>)',
           (* a new participant of a later version holds the certificate *)
           \A c \in Vers, x \in Vers, h \in Honest, s \in Sigils, b \in Nat \X Tids :
               (c < x /\ x \in adv'[h]) => x \in adv[h] \/ Blocked(c, s, b)' \/ <<s, b>> \in nlog'[x][h],
           \A c \in Vers, x \in Vers, m \in Honest, s \in Sigils, b \in Nat \X Tids :
               (c < x /\ m \in sa'[x]) => m \in sa[x] \/ Blocked(c, s, b)' \/ <<s, b>> \in nmlog'[x][m]
    PROVE  Cert'
<1>c. /\ CertType /\ CertSigned /\ CertSnap /\ CertNoHist /\ CertMirHist /\ CertVeto /\ CertCarried
    BY DEF Cert
<1>mono. \A c \in Vers, s \in Sigils, b \in Nat \X Tids : Blocked(c, s, b) => Blocked(c, s, b)'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, Blocked(c, s, b)
                 PROVE  Blocked(c, s, b)'
        OBVIOUS
    <2>1. CASE \E h \in Members[c] \cap Honest :
              /\ <<c, h, <<s, b>>>> \notin rc
              /\ h \in fr[c] \/ HV(c, h, s, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s])
        <3>1. PICK h \in Members[c] \cap Honest :
              /\ <<c, h, <<s, b>>>> \notin rc
              /\ h \in fr[c] \/ HV(c, h, s, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s])
            BY <2>1
        <3>2. h \in fr'[c] \/ HV(c, h, s, b[1], b[2])' \/ (c \in adv'[h] /\ b \in hev'[c][h][s])
            BY <3>1 DEF HV
        <3>. QED BY <3>1, <3>2 DEF Blocked
    <2>2. CASE \E m \in Committee[c] \cap Honest :
              /\ <<c, m, <<s, b>>>> \notin rs
              /\ m \in fz[c] \/ b \in mir[c][m][s]
        <3>1. PICK m \in Committee[c] \cap Honest :
              /\ <<c, m, <<s, b>>>> \notin rs
              /\ m \in fz[c] \/ b \in mir[c][m][s]
            BY <2>2
        <3>2. m \in fz'[c] \/ b \in mir'[c][m][s] BY <3>1
        <3>. QED BY <3>1, <3>2 DEF Blocked
    <2>3. CASE \E va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2])
        <3>1. PICK va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2]) BY <2>3
        <3>2. SealedIn(va, s, b[1], b[2])'
            <4>1. VotersV(votes, va, s, b[1], b[2]) \subseteq VotersV(votes', va, s, b[1], b[2])
                BY DEF VotersV
            <4>. QED BY <4>1, <3>1, VersType, SealedInMonotone DEF SealedIn
        <3>. QED BY <3>1, <3>2 DEF Blocked
    <2>. QED BY <2>1, <2>2, <2>3 DEF Blocked
<1>T. CertType' OBVIOUS
<1>S. CertSnap' OBVIOUS
<1>G. CertSigned'
    <2>1. ASSUME NEW c \in Vers, NEW h \in Honest, NEW n \in Names, <<c, h, n>> \in rc'
          PROVE  h \in Members[c] /\ c \in adv'[h] /\ n \in nlog'[c][h]
        <3>1. h \in Members[c] /\ c \in adv[h] /\ n \in nlog[c][h] BY <2>1, <1>c DEF CertSigned
        <3>. QED BY <3>1
    <2>2. ASSUME NEW c \in Vers, NEW m \in Honest, NEW n \in Names, <<c, m, n>> \in rs'
          PROVE  m \in Committee[c] /\ m \in sa'[c] /\ n \in nmlog'[c][m]
        <3>1. m \in Committee[c] /\ m \in sa[c] /\ n \in nmlog[c][m] BY <2>2, <1>c DEF CertSigned
        <3>. QED BY <3>1
    <2>. QED BY <2>1, <2>2 DEF CertSigned
<1>N. CertNoHist'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW h \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, h, <<s, b>>>> \in rc'
                 PROVE  b \notin hev'[c][h][s]
        BY DEF CertNoHist
    <2>0. <<s, b>> \in Names BY DEF Names
    <2>1. c \in adv[h] BY <2>0, <1>c DEF CertSigned
    <2>. QED BY <2>1, <1>c DEF CertNoHist
<1>M. CertMirHist'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW m \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, m, <<s, b>>>> \in rs', b \in mir'[c][m][s]
                 PROVE  Blocked(c, s, b)'
        BY DEF CertMirHist
    <2>1. CASE b \in mir[c][m][s]
        <3>1. Blocked(c, s, b) BY <2>1, <1>c DEF CertMirHist
        <3>. QED BY <3>1, <1>mono
    <2>2. CASE b \notin mir[c][m][s] BY <2>2
    <2>. QED BY <2>1, <2>2
<1>V. CertVeto'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW x \in Vers, NEW h \in Honest, NEW s \in Sigils,
                        NEW g \in Nat, NEW t \in Tids, c <= x, HV(x, h, s, g, t)'
                 PROVE  Blocked(c, s, <<g, t>>)'
        BY DEF CertVeto
    <2>1. CASE HV(x, h, s, g, t)
        <3>1. Blocked(c, s, <<g, t>>) BY <2>1, <1>c DEF CertVeto
        <3>2. <<g, t>> \in Nat \X Tids OBVIOUS
        <3>. QED BY <3>1, <3>2, <1>mono
    <2>2. CASE ~HV(x, h, s, g, t) BY <2>2
    <2>. QED BY <2>1, <2>2
<1>C. CertCarried'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, ~Blocked(c, s, b)'
                 PROVE  Carried(c, <<s, b>>)'
        BY DEF CertCarried
    <2>1. ~Blocked(c, s, b) BY <1>mono
    <2>2. Carried(c, <<s, b>>) BY <2>1, <1>c DEF CertCarried
    <2>3. ASSUME NEW x \in Vers, c < x, NEW h \in Honest, x \in adv'[h]
          PROVE  <<s, b>> \in nlog'[x][h]
        <3>1. CASE x \in adv[h]
            <4>1. <<s, b>> \in nlog[x][h] BY <3>1, <2>2, <2>3 DEF Carried
            <4>. QED BY <4>1, <3>1
        <3>2. CASE x \notin adv[h] BY <3>2, <2>3
        <3>. QED BY <3>1, <3>2
    <2>4. ASSUME NEW x \in Vers, c < x, NEW m \in Honest, m \in sa'[x]
          PROVE  <<s, b>> \in nmlog'[x][m]
        <3>1. CASE m \in sa[x]
            <4>1. <<s, b>> \in nmlog[x][m] BY <3>1, <2>2, <2>4 DEF Carried
            <4>. QED BY <4>1, <3>1
        <3>2. CASE m \notin sa[x] BY <3>2, <2>4
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>3, <2>4 DEF Carried
<1>. QED BY <1>T, <1>S, <1>G, <1>N, <1>M, <1>V, <1>C DEF Cert

(* ---- what a handover carries ------------------------------------------- *)
LEMMA CarryR ==
    ASSUME BaseC, Cert, NEW v0 \in Vers, v0 - 1 \in Vers, NEW F,
           F \subseteq Members[v0 - 1], Cardinality(F) >= Quorum[v0 - 1],
           F \cap Honest \subseteq fr[v0 - 1],
           NEW c \in Vers, c < v0, NEW s \in Sigils, NEW b \in Nat \X Tids, ~Blocked(c, s, b)
    PROVE  \E h \in F \cap Honest : <<s, b>> \in nsb[v0 - 1][h]
<1> DEFINE p == v0 - 1
<1>vn. c \in Nat /\ p \in Nat /\ (c = p \/ c < p) BY VersType
<1>1. PICK h \in F : h \in Honest BY QuorumHasHonest
<1>2. h \in fr[p] /\ h \in Members[p] BY <1>1
<1>3. <<s, b>> \in nlog[p][h]
    <2>1. CASE c = p
        <3>1. <<p, h, <<s, b>>>> \in rc BY <2>1, <1>1, <1>2 DEF Blocked
        <3>2. <<s, b>> \in Names BY DEF Names
        <3>. QED BY <3>1, <3>2, <1>1 DEF Cert, CertSigned
    <2>2. CASE c < p
        <3>1. Carried(c, <<s, b>>) BY DEF Cert, CertCarried
        <3>2. p \in adv[h] BY <1>1, <1>2 DEF BaseC, FrozenAdv
        <3>. QED BY <3>1, <3>2, <2>2, <1>1 DEF Carried
    <2>. QED BY <2>1, <2>2, <1>vn
<1>4. nsb[p][h] = nlog[p][h] BY <1>2 DEF Cert, CertSnap
<1>. QED BY <1>1, <1>3, <1>4

LEMMA CarryS ==
    ASSUME BaseC, Cert, NEW v0 \in Vers, v0 - 1 \in Vers, NEW T,
           HasSucc(v0 - 1), T \subseteq Committee[v0 - 1], Cardinality(T) >= KQuorum[v0 - 1],
           T \cap Honest \subseteq fz[v0 - 1],
           NEW c \in Vers, c < v0, NEW s \in Sigils, NEW b \in Nat \X Tids, ~Blocked(c, s, b)
    PROVE  \E m \in T \cap Honest : <<s, b>> \in nfm[v0 - 1][m]
<1> DEFINE p == v0 - 1
<1>vn. c \in Nat /\ p \in Nat /\ (c = p \/ c < p) BY VersType
<1>1. PICK m \in T : m \in Honest BY KQuorumHasHonest
<1>2. m \in fz[p] /\ m \in Committee[p] BY <1>1
<1>3. <<s, b>> \in nmlog[p][m]
    <2>1. CASE c = p
        <3>1. <<p, m, <<s, b>>>> \in rs BY <2>1, <1>1, <1>2 DEF Blocked
        <3>2. <<s, b>> \in Names BY DEF Names
        <3>. QED BY <3>1, <3>2, <1>1 DEF Cert, CertSigned
    <2>2. CASE c < p
        <3>1. Carried(c, <<s, b>>) BY DEF Cert, CertCarried
        <3>2. m \in sa[p] BY <1>1, <1>2 DEF BaseC, FenceShape
        <3>. QED BY <3>1, <3>2, <2>2, <1>1 DEF Carried
    <2>. QED BY <2>1, <2>2, <1>vn
<1>4. nfm[p][m] = nmlog[p][m] BY <1>2 DEF Cert, CertSnap
<1>. QED BY <1>1, <1>3, <1>4

(* ---- the actions that change no certificate variable, nor anything Blocked reads but votes --- *)
LEMMA QuietCert ==
    ASSUME CInv, UNCHANGED cx, votes' = votes,
           UNCHANGED <<adv, fr, hev, mir, fz, sa>>
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK BY DEF CInv, BaseC
<1>c. CertType /\ CertSnap BY <1>i DEF Cert
<1>T. CertType' BY <1>c DEF CertType, cx
<1>S. CertSnap' BY <1>c DEF CertSnap, cx
<1>1. rc' = rc /\ rs' = rs /\ nlog' = nlog /\ nmlog' = nmlog BY DEF cx
<1>2. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t)
    BY DEF HV
<1>. QED BY <1>i, <1>T, <1>S, <1>1, <1>2, CertKeep

LEMMA SpendCert ==
    ASSUME CInv, NEW w0 \in Honest, NEW s0 \in Sigils, NEW t0 \in Tids, CSpend(w0, s0, t0)
    PROVE  Cert'
<1> DEFINE g0 == GenOf(t0, s0)
           v0 == kv[w0]
           nv == Vote(v0, w0, s0, g0, t0)
<1>i. BaseC /\ Cert /\ TypeOK /\ AdvShape BY DEF CInv, BaseC
<1>a. act[w0] /\ ~frz[w0] /\ s0 \in SigilsOf(t0) BY DEF CSpend, Spend
<1>g. g0 \in Nat BY <1>a, GenOfSpec
<1>v0. v0 \in Vers /\ v0 \in adv[w0] /\ w0 \in Members[v0] BY <1>a, <1>i DEF TypeOK, AdvShape
<1>post. /\ votes' = votes \cup {nv}
         /\ UNCHANGED <<adv, fr, hev, mir, fz, sa, kv>>
         /\ UNCHANGED cx
    BY DEF CSpend, Spend
<1>b. <<g0, t0>> \in Nat \X Tids BY <1>g
<1>g2. Sealed(s0, g0, t0) \/ <<s0, <<g0, t0>>>> \notin nlog[v0][w0] BY DEF CSpend
<1>1. rc' = rc /\ rs' = rs /\ nlog' = nlog /\ nmlog' = nmlog BY <1>post DEF cx
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=>
          (HV(v, w, s, g, t) \/ (v = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0))
    BY <1>post, VoteEq DEF HV
(* the veto: the new vote's certificate, of this version or an earlier, is never final *)
<1>k. \A c \in Vers : c <= v0 => Blocked(c, s0, <<g0, t0>>)'
    <2> SUFFICES ASSUME NEW c \in Vers, c <= v0 PROVE Blocked(c, s0, <<g0, t0>>)' OBVIOUS
    <2>vn. c \in Nat /\ v0 \in Nat BY <1>v0, VersType
    <2>m. Blocked(c, s0, <<g0, t0>>) => Blocked(c, s0, <<g0, t0>>)'
        <3> SUFFICES ASSUME Blocked(c, s0, <<g0, t0>>) PROVE Blocked(c, s0, <<g0, t0>>)' OBVIOUS
        <3> DEFINE b == <<g0, t0>>
        <3>1. CASE \E h \in Members[c] \cap Honest :
                  /\ <<c, h, <<s0, b>>>> \notin rc
                  /\ h \in fr[c] \/ HV(c, h, s0, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s0])
            BY <3>1, <1>1, <1>post, <1>hv DEF Blocked
        <3>2. CASE \E m \in Committee[c] \cap Honest :
                  /\ <<c, m, <<s0, b>>>> \notin rs
                  /\ m \in fz[c] \/ b \in mir[c][m][s0]
            BY <3>2, <1>1, <1>post DEF Blocked
        <3>3. CASE \E va \in Vers : va < c /\ SealedIn(va, s0, b[1], b[2])
            <4>1. PICK va \in Vers : va < c /\ SealedIn(va, s0, b[1], b[2]) BY <3>3
            <4>2. votes \subseteq votes' BY <1>post
            <4>3. SealedIn(va, s0, b[1], b[2])' BY <4>1, <4>2, SealedInMonotone DEF SealedIn
            <4>. QED BY <4>1, <4>3 DEF Blocked
        <3>. QED BY <3>1, <3>2, <3>3 DEF Blocked
    <2>1. CASE Sealed(s0, g0, t0) BY <2>1, <2>m, <1>i, <1>g, SealedBlocks
    <2>2. CASE <<s0, <<g0, t0>>>> \notin nlog[v0][w0]
        <3>1. CASE c = v0
            <4>0. <<s0, <<g0, t0>>>> \in Names BY <1>b DEF Names
            <4>1. <<v0, w0, <<s0, <<g0, t0>>>>>> \notin rc BY <2>2, <4>0, <1>v0, <1>i DEF Cert, CertSigned
            <4>2. HV(v0, w0, s0, g0, t0)' BY <1>hv, <1>post
            <4>. QED BY <3>1, <4>1, <4>2, <1>v0, <1>1, <1>post DEF Blocked
        <3>2. CASE c < v0
            <4>1. Blocked(c, s0, <<g0, t0>>) \/ Carried(c, <<s0, <<g0, t0>>>>)
                BY <1>b, <1>i DEF Cert, CertCarried
            <4>2. ~Carried(c, <<s0, <<g0, t0>>>>) BY <2>2, <3>2, <1>v0 DEF Carried
            <4>. QED BY <4>1, <4>2, <2>m
        <3>. QED BY <3>1, <3>2, <2>vn
    <2>. QED BY <2>1, <2>2, <1>g2
<1>T. CertType' BY <1>i, <1>1, <1>post DEF Cert, CertType, cx
<1>S. CertSnap' BY <1>i, <1>1, <1>post DEF Cert, CertSnap, cx
<1>w. votes \subseteq votes' BY <1>post
<1>new. \A c \in Vers, x \in Vers, h \in Honest, s \in Sigils, g \in Nat, t \in Tids :
          (c <= x /\ HV(x, h, s, g, t)') => HV(x, h, s, g, t) \/ Blocked(c, s, <<g, t>>)'
    BY <1>hv, <1>k
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>1, <1>new, <1>post, CertKeep

LEMMA ByzCert ==
    ASSUME CInv, NEW bk \in Byz, NEW v1 \in Vers, NEW s1 \in Sigils, NEW g1 \in Nat, NEW t1 \in Tids,
           CByzVote(bk, v1, s1, g1, t1)
    PROVE  Cert'
<1>i. BaseC /\ Cert BY DEF CInv
<1>post. /\ votes' = votes \cup {Vote(v1, bk, s1, g1, t1)}
         /\ UNCHANGED <<adv, fr, hev, mir, fz, sa>>
         /\ UNCHANGED cx
    BY DEF CByzVote, ByzVote
<1>1. rc' = rc /\ rs' = rs /\ nlog' = nlog /\ nmlog' = nmlog BY <1>post DEF cx
<1>nb. bk \notin Honest BY HonestByzDisjoint
<1>hv. \A v, w, s, g, t : w \in Honest => (HV(v, w, s, g, t)' <=> HV(v, w, s, g, t))
    <2> SUFFICES ASSUME NEW v, NEW w, NEW s, NEW g, NEW t, w \in Honest
                 PROVE  HV(v, w, s, g, t)' <=> HV(v, w, s, g, t)
        OBVIOUS
    <2>1. Vote(v, w, s, g, t) # Vote(v1, bk, s1, g1, t1) BY <1>nb, VoteEq
    <2>. QED BY <2>1, <1>post DEF HV
<1>T. CertType' BY <1>i, <1>1, <1>post DEF Cert, CertType, cx
<1>S. CertSnap' BY <1>i, <1>1, <1>post DEF Cert, CertSnap, cx
<1>w. votes \subseteq votes' BY <1>post
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>1, <1>hv, <1>post, CertKeep

LEMMA FreezeCert ==
    ASSUME CInv, NEW w0 \in Honest, CFreeze(w0)
    PROVE  Cert'
<1> DEFINE v0 == kv[w0]
<1>i. BaseC /\ Cert /\ TypeOK /\ AdvShape /\ FrozenStays BY DEF CInv, BaseC
<1>a. act[w0] /\ ~frz[w0] BY DEF CFreeze, Freeze
<1>v0. v0 \in Vers BY <1>a, <1>i DEF TypeOK
<1>post. /\ fr' = [fr EXCEPT ![v0] = @ \cup {w0}]
         /\ nsb' = [nsb EXCEPT ![v0][w0] = nlog[v0][w0]]
         /\ UNCHANGED <<votes, adv, hev, mir, fz, sa, rc, rs, nlog, nmlog, nfm>>
    BY DEF CFreeze, Freeze
<1>fr. \A v \in Vers : fr'[v] = IF v = v0 THEN fr[v] \cup {w0} ELSE fr[v]
    BY <1>i, <1>post, <1>v0 DEF TypeOK
<1>c. CertType /\ CertSnap BY <1>i DEF Cert
<1>T. CertType'
    <2>1. nsb' \in [Vers -> [Honest -> SUBSET Names]] BY <1>c, <1>post, <1>v0 DEF CertType
    <2>. QED BY <2>1, <1>c, <1>post DEF CertType
<1>nsb. \A v \in Vers, h \in Honest : nsb'[v][h] = IF v = v0 /\ h = w0 THEN nlog[v0][w0] ELSE nsb[v][h]
    BY <1>c, <1>post, <1>v0 DEF CertType
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        <3>a. fr \in [Vers -> SUBSET Honest] BY <1>i DEF TypeOK
        <3>0. h \in Honest BY <3>a, <2>1, <1>fr
        <3>1. CASE v = v0 /\ h = w0 BY <3>1, <1>nsb, <1>post
        <3>2. CASE ~(v = v0 /\ h = w0)
            <4>1. h \in fr[v] BY <3>2, <1>fr, <2>1
            <4>. QED BY <4>1, <3>2, <3>0, <1>nsb, <1>c, <1>post DEF CertSnap
        <3>. QED BY <3>1, <3>2
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        BY <2>2, <1>c, <1>post DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>w. /\ votes \subseteq votes' /\ rc' = rc /\ rs' = rs /\ nlog' = nlog /\ nmlog' = nmlog
    BY <1>post
<1>f. \A v \in Vers : fr[v] \subseteq fr'[v] /\ fz[v] \subseteq fz'[v] /\ sa[v] \subseteq sa'[v]
    BY <1>fr, <1>post
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>f, <1>hv, <1>post, CertKeep

LEMMA FenceCert ==
    ASSUME CInv, NEW m0 \in Honest, NEW v0 \in Vers, CFence(m0, v0)
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK BY DEF CInv, BaseC
<1>post. /\ fz' = [fz EXCEPT ![v0] = @ \cup {m0}]
         /\ nfm' = [nfm EXCEPT ![v0][m0] = nmlog[v0][m0]]
         /\ UNCHANGED <<votes, adv, fr, hev, mir, sa, rc, rs, nlog, nmlog, nsb>>
    BY DEF CFence, Fence
<1>fz. \A v \in Vers : fz'[v] = IF v = v0 THEN fz[v] \cup {m0} ELSE fz[v] BY <1>i, <1>post DEF TypeOK
<1>c. CertType /\ CertSnap BY <1>i DEF Cert
<1>T. CertType'
    <2>1. nfm' \in [Vers -> [Honest -> SUBSET Names]] BY <1>c, <1>post DEF CertType
    <2>. QED BY <2>1, <1>c, <1>post DEF CertType
<1>nfm. \A v \in Vers, h \in Honest : nfm'[v][h] = IF v = v0 /\ h = m0 THEN nmlog[v0][m0] ELSE nfm[v][h]
    BY <1>c, <1>post DEF CertType
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        BY <2>1, <1>c, <1>post DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        <3>0. m \in Honest BY <1>i, <2>2, <1>fz DEF TypeOK
        <3>1. CASE v = v0 /\ m = m0 BY <3>1, <1>nfm, <1>post
        <3>2. CASE ~(v = v0 /\ m = m0)
            <4>1. m \in fz[v] BY <3>2, <1>fz, <2>2
            <4>. QED BY <4>1, <3>2, <3>0, <1>nfm, <1>c, <1>post DEF CertSnap
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>w. /\ votes \subseteq votes' /\ rc' = rc /\ rs' = rs /\ nlog' = nlog /\ nmlog' = nmlog
    BY <1>post
<1>f. \A v \in Vers : fr[v] \subseteq fr'[v] /\ fz[v] \subseteq fz'[v] /\ sa[v] \subseteq sa'[v]
    BY <1>fz, <1>post
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>f, <1>hv, <1>post, CertKeep

LEMMA MirrorCert ==
    ASSUME CInv, NEW m0 \in Honest, NEW v0 \in Vers, NEW s0 \in Sigils, NEW b0 \in Nat \X Tids,
           CMirrorAck(m0, v0, s0, b0)
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK BY DEF CInv, BaseC
<1>a. m0 \notin fz[v0] BY DEF CMirrorAck, MirrorAck
<1>post. /\ mir' = [mir EXCEPT ![v0][m0][s0] = @ \cup {b0}]
         /\ UNCHANGED <<votes, adv, fr, hev, fz, sa>>
         /\ UNCHANGED cx
    BY DEF CMirrorAck, MirrorAck
<1>1. rc' = rc /\ rs' = rs /\ nlog' = nlog /\ nmlog' = nmlog BY <1>post DEF cx
<1>mir. \A v \in Vers, m \in Honest, s \in Sigils :
          mir'[v][m][s] = IF v = v0 /\ m = m0 /\ s = s0 THEN mir[v][m][s] \cup {b0} ELSE mir[v][m][s]
    BY <1>i, <1>post DEF TypeOK
<1>T. CertType' BY <1>i, <1>1, <1>post DEF Cert, CertType, cx
<1>S. CertSnap' BY <1>i, <1>1, <1>post DEF Cert, CertSnap, cx
<1>g. \A c \in Vers, m \in Honest, s \in Sigils, b \in Nat \X Tids :
         (<<c, m, <<s, b>>>> \in rs /\ b \in mir'[c][m][s])
             => b \in mir[c][m][s] \/ Blocked(c, s, b)'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW m \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, m, <<s, b>>>> \in rs, b \in mir'[c][m][s], b \notin mir[c][m][s]
                 PROVE  Blocked(c, s, b)'
        OBVIOUS
    <2>1. c = v0 /\ m = m0 /\ s = s0 /\ b = b0 BY <1>mir
    <2>2. <<s, b>> \in nmlog[c][m] BY <1>i DEF Names, Cert, CertSigned
    <2>3. Sealed(s, b[1], b[2]) BY <2>1, <2>2 DEF CMirrorAck
    <2>4. PICK va \in Vers : SealedIn(va, s, b[1], b[2]) BY <2>3 DEF Sealed, SealedV, SealedIn
    <2>vn. c \in Nat /\ va \in Nat BY VersType
    <2>5. votes \subseteq votes' BY <1>post
    <2>6. SealedIn(va, s, b[1], b[2])' BY <2>4, <2>5, SealedInMonotone DEF SealedIn
    <2>7. CASE va < c BY <2>6, <2>7 DEF Blocked
    <2>8. CASE c <= va
        <3>1. Cardinality(VotersV(votes, va, s, b[1], b[2])) >= Quorum[va] BY <2>4 DEF SealedIn, SealedInV
        <3>2. VotersV(votes, va, s, b[1], b[2]) \subseteq Members[va] BY DEF VotersV
        <3>3. PICK h \in VotersV(votes, va, s, b[1], b[2]) : h \in Honest BY <3>1, <3>2, QuorumHasHonest
        <3>4. HV(va, h, s, b[1], b[2]) BY <3>3 DEF VotersV, HV
        <3>5. /\ b[1] \in Nat /\ b[2] \in Tids /\ b = <<b[1], b[2]>> OBVIOUS
        <3>6. Blocked(c, s, b) BY <2>8, <3>3, <3>4, <3>5, <1>i DEF Cert, CertVeto
        <3>7. CASE \E h2 \in Members[c] \cap Honest :
                  /\ <<c, h2, <<s, b>>>> \notin rc
                  /\ h2 \in fr[c] \/ HV(c, h2, s, b[1], b[2]) \/ (c \in adv[h2] /\ b \in hev[c][h2][s])
            BY <3>7, <1>1, <1>post DEF Blocked, HV
        <3>8. CASE \E m2 \in Committee[c] \cap Honest :
                  /\ <<c, m2, <<s, b>>>> \notin rs
                  /\ m2 \in fz[c] \/ b \in mir[c][m2][s]
            <4>1. PICK m2 \in Committee[c] \cap Honest :
                  /\ <<c, m2, <<s, b>>>> \notin rs
                  /\ m2 \in fz[c] \/ b \in mir[c][m2][s]
                BY <3>8
            <4>2. m2 \in fz'[c] \/ b \in mir'[c][m2][s] BY <4>1, <1>post, <1>mir
            <4>. QED BY <4>1, <4>2, <1>1 DEF Blocked
        <3>9. CASE \E v2 \in Vers : v2 < c /\ SealedIn(v2, s, b[1], b[2])
            <4>1. PICK v2 \in Vers : v2 < c /\ SealedIn(v2, s, b[1], b[2]) BY <3>9
            <4>2. votes \subseteq votes' BY <1>post
            <4>3. SealedIn(v2, s, b[1], b[2])' BY <4>1, <4>2, SealedInMonotone DEF SealedIn
            <4>. QED BY <4>1, <4>3 DEF Blocked
        <3>. QED BY <3>6, <3>7, <3>8, <3>9 DEF Blocked
    <2>. QED BY <2>7, <2>8, <2>vn
<1>w. votes \subseteq votes' BY <1>post
<1>grow. \A c \in Vers, m \in Honest, s \in Sigils : mir[c][m][s] \subseteq mir'[c][m][s] BY <1>mir
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>1, <1>g, <1>grow, <1>hv, <1>post, CertKeep

(* ADOPT: w0 becomes a participant of v0 and gets the names E.              *)
LEMMA AdoptCert ==
    ASSUME CInv, NEW w0 \in Honest, NEW v0 \in Vers, v0 >= 1, v0 - 1 \in Vers,
           NEW EB, NEW ED, NEW XS, NEW NG, AdoptCore(w0, v0, EB, ED, XS, NG),
           EB \in [Sigils -> SUBSET (Nat \X Tids)],
           NEW E, E \subseteq Names, nlog' = [nlog EXCEPT ![v0][w0] = E],
           UNCHANGED <<rc, rs, nmlog, nsb, nfm>>,
           \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
               (c < v0 /\ ~Blocked(c, s, b)) => <<s, b>> \in E
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK /\ AdvShape /\ VotesShape /\ FrozenAdv BY DEF CInv, BaseC
<1>a. w0 \in Members[v0] /\ (act[w0] => kv[w0] < v0) BY DEF AdoptCore
<1>post. /\ hev' = [hev EXCEPT ![v0][w0] = EB]
         /\ adv' = [adv EXCEPT ![w0] = @ \cup {v0}]
         /\ UNCHANGED <<votes, fr, mir, fz, sa>>
    BY DEF AdoptCore
<1>k1. v0 \notin adv[w0]
    <2>1. CASE act[w0] BY <2>1, <1>a, <1>i, VersType DEF AdvShape, TypeOK
    <2>2. CASE ~act[w0] BY <2>2, <1>i DEF AdvShape
    <2>. QED BY <2>1, <2>2
<1>k3. w0 \notin fr[v0] BY <1>k1, <1>i DEF FrozenAdv
<1>c. CertType /\ CertSigned /\ CertSnap BY <1>i DEF Cert
<1>nlog. \A v \in Vers, h \in Honest : nlog'[v][h] = IF v = v0 /\ h = w0 THEN E ELSE nlog[v][h]
    BY <1>c DEF CertType
<1>adv. \A w \in Honest : adv'[w] = IF w = w0 THEN adv[w0] \cup {v0} ELSE adv[w]
    BY <1>i, <1>post DEF TypeOK
<1>hev. \A c \in Vers, h \in Honest : c \in adv[h] => c \in adv'[h] /\ hev'[c][h] = hev[c][h]
    <2> SUFFICES ASSUME NEW c \in Vers, NEW h \in Honest, c \in adv[h]
                 PROVE  c \in adv'[h] /\ hev'[c][h] = hev[c][h]
        OBVIOUS
    <2>1. ~(c = v0 /\ h = w0) BY <1>k1
    <2>. QED BY <2>1, <1>adv, <1>i, <1>post DEF TypeOK
<1>T. CertType'
    <2>1. nlog' \in [Vers -> [Honest -> SUBSET Names]] BY <1>c DEF CertType
    <2>. QED BY <2>1, <1>c DEF CertType
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        <3>1. h \in fr[v] /\ h \in Honest BY <2>1, <1>post, <1>i DEF TypeOK
        <3>2. ~(v = v0 /\ h = w0) BY <3>1, <1>k3
        <3>. QED BY <3>1, <3>2, <1>nlog, <1>c DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        BY <2>2, <1>c, <1>post DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>grow. \A c \in Vers, h \in Honest : c \in adv[h] => nlog[c][h] \subseteq nlog'[c][h]
    BY <1>k1, <1>nlog
<1>new. \A c \in Vers, x \in Vers, h \in Honest, s \in Sigils, b \in Nat \X Tids :
          (c < x /\ x \in adv'[h]) => x \in adv[h] \/ Blocked(c, s, b)' \/ <<s, b>> \in nlog'[x][h]
    <2> SUFFICES ASSUME NEW c \in Vers, NEW x \in Vers, NEW h \in Honest, NEW s \in Sigils,
                        NEW b \in Nat \X Tids, c < x, x \in adv'[h], x \notin adv[h],
                        ~Blocked(c, s, b)'
                 PROVE  <<s, b>> \in nlog'[x][h]
        OBVIOUS
    <2>1. h = w0 /\ x = v0 BY <1>adv
    <2>2. Blocked(c, s, b) => Blocked(c, s, b)'
        <3> SUFFICES ASSUME Blocked(c, s, b) PROVE Blocked(c, s, b)' OBVIOUS
        <3>1. CASE \E h2 \in Members[c] \cap Honest :
                  /\ <<c, h2, <<s, b>>>> \notin rc
                  /\ h2 \in fr[c] \/ HV(c, h2, s, b[1], b[2]) \/ (c \in adv[h2] /\ b \in hev[c][h2][s])
            <4>1. PICK h2 \in Members[c] \cap Honest :
                      /\ <<c, h2, <<s, b>>>> \notin rc
                      /\ h2 \in fr[c] \/ HV(c, h2, s, b[1], b[2]) \/ (c \in adv[h2] /\ b \in hev[c][h2][s])
                BY <3>1
            <4>2. h2 \in fr'[c] \/ HV(c, h2, s, b[1], b[2])' \/ (c \in adv'[h2] /\ b \in hev'[c][h2][s])
                BY <4>1, <1>hev, <1>post DEF HV
            <4>. QED BY <4>1, <4>2 DEF Blocked
        <3>2. CASE \E m \in Committee[c] \cap Honest :
                  /\ <<c, m, <<s, b>>>> \notin rs
                  /\ m \in fz[c] \/ b \in mir[c][m][s]
            BY <3>2, <1>post DEF Blocked
        <3>3. CASE \E va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2])
            BY <3>3, <1>post DEF Blocked, SealedIn, SealedInV, VotersV
        <3>. QED BY <3>1, <3>2, <3>3 DEF Blocked
    <2>3. <<s, b>> \in E BY <2>1, <2>2
    <2>. QED BY <2>1, <2>3, <1>nlog
<1>w. /\ votes \subseteq votes' /\ rc' = rc /\ rs' = rs /\ nmlog' = nmlog
    BY <1>post
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>f. \A v \in Vers : fr[v] \subseteq fr'[v] /\ fz[v] \subseteq fz'[v] /\ sa[v] \subseteq sa'[v]
    BY <1>post
<1>m. /\ \A c \in Vers, m \in Honest, s \in Sigils : mir[c][m][s] \subseteq mir'[c][m][s]
      /\ \A c \in Vers, m \in Honest : m \in sa[c] => nmlog[c][m] \subseteq nmlog'[c][m]
    BY <1>post
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>hv, <1>f, <1>m, <1>hev, <1>grow, <1>new, <1>post, CertKeep

(* STANDBY: m0 becomes a standby member of v0 with the evidence Ev and the names E. *)
LEMMA StandbyCert ==
    ASSUME CInv, NEW m0 \in Honest, NEW v0 \in Vers, NEW Ev, StandbyCore(m0, v0, Ev),
           NEW E, E \subseteq Names, nmlog' = [nmlog EXCEPT ![v0][m0] = @ \cup E],
           UNCHANGED <<rc, rs, nlog, nsb, nfm>>,
           \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
               (c < v0 /\ ~Blocked(c, s, b)) => <<s, b>> \in E
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK /\ FenceShape BY DEF CInv, BaseC
<1>a. m0 \notin sa[v0] BY DEF StandbyCore
<1>post. /\ mir' = [mir EXCEPT ![v0][m0] = [s \in Sigils |-> mir[v0][m0][s] \cup Ev[s]]]
         /\ sa' = [sa EXCEPT ![v0] = @ \cup {m0}]
         /\ UNCHANGED <<votes, adv, fr, hev, fz>>
    BY DEF StandbyCore
<1>c. CertType /\ CertSigned /\ CertSnap BY <1>i DEF Cert
<1>nm. \A v \in Vers, h \in Honest : nmlog'[v][h] = IF v = v0 /\ h = m0 THEN nmlog[v][h] \cup E ELSE nmlog[v][h]
    BY <1>c DEF CertType
<1>mir. \A v \in Vers, m \in Honest, s \in Sigils :
          mir'[v][m][s] = IF v = v0 /\ m = m0 THEN mir[v][m][s] \cup Ev[s] ELSE mir[v][m][s]
    BY <1>i, <1>post DEF TypeOK
<1>sa. \A v \in Vers : sa'[v] = IF v = v0 THEN sa[v] \cup {m0} ELSE sa[v] BY <1>i, <1>post DEF TypeOK
<1>T. CertType'
    <2>1. nmlog' \in [Vers -> [Honest -> SUBSET Names]] BY <1>c DEF CertType
    <2>. QED BY <2>1, <1>c DEF CertType
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        BY <2>1, <1>c, <1>post DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        <3>1. m \in fz[v] /\ m \in Honest BY <2>2, <1>post, <1>i DEF TypeOK
        <3>2. ~(v = v0 /\ m = m0) BY <3>1, <1>a, <1>i DEF FenceShape
        <3>. QED BY <3>1, <3>2, <1>nm, <1>c DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>g. \A c \in Vers, m \in Honest, s \in Sigils, b \in Nat \X Tids :
         (<<c, m, <<s, b>>>> \in rs /\ b \in mir'[c][m][s])
             => b \in mir[c][m][s] \/ Blocked(c, s, b)'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW m \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, m, <<s, b>>>> \in rs, b \in mir'[c][m][s], b \notin mir[c][m][s]
                 PROVE  FALSE
        OBVIOUS
    <2>1. c = v0 /\ m = m0 BY <1>mir
    <2>2. m \in sa[c] BY <1>i DEF Names, Cert, CertSigned
    <2>. QED BY <2>1, <2>2, <1>a
<1>grow. /\ \A c \in Vers, m \in Honest, s \in Sigils : mir[c][m][s] \subseteq mir'[c][m][s]
         /\ \A c \in Vers, m \in Honest : m \in sa[c] => nmlog[c][m] \subseteq nmlog'[c][m]
    BY <1>mir, <1>nm
<1>new. \A c \in Vers, x \in Vers, m \in Honest, s \in Sigils, b \in Nat \X Tids :
          (c < x /\ m \in sa'[x]) => m \in sa[x] \/ Blocked(c, s, b)' \/ <<s, b>> \in nmlog'[x][m]
    <2> SUFFICES ASSUME NEW c \in Vers, NEW x \in Vers, NEW m \in Honest, NEW s \in Sigils,
                        NEW b \in Nat \X Tids, c < x, m \in sa'[x], m \notin sa[x],
                        ~Blocked(c, s, b)'
                 PROVE  <<s, b>> \in nmlog'[x][m]
        OBVIOUS
    <2>1. m = m0 /\ x = v0 BY <1>sa
    <2>2. Blocked(c, s, b) => Blocked(c, s, b)'
        <3> SUFFICES ASSUME Blocked(c, s, b) PROVE Blocked(c, s, b)' OBVIOUS
        <3>1. CASE \E h2 \in Members[c] \cap Honest :
                  /\ <<c, h2, <<s, b>>>> \notin rc
                  /\ h2 \in fr[c] \/ HV(c, h2, s, b[1], b[2]) \/ (c \in adv[h2] /\ b \in hev[c][h2][s])
            BY <3>1, <1>post DEF Blocked, HV
        <3>2. CASE \E m2 \in Committee[c] \cap Honest :
                  /\ <<c, m2, <<s, b>>>> \notin rs
                  /\ m2 \in fz[c] \/ b \in mir[c][m2][s]
            <4>1. PICK m2 \in Committee[c] \cap Honest :
                  /\ <<c, m2, <<s, b>>>> \notin rs
                  /\ m2 \in fz[c] \/ b \in mir[c][m2][s]
                BY <3>2
            <4>2. m2 \in fz'[c] \/ b \in mir'[c][m2][s] BY <4>1, <1>post, <1>grow
            <4>. QED BY <4>1, <4>2 DEF Blocked
        <3>3. CASE \E va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2])
            BY <3>3, <1>post DEF Blocked, SealedIn, SealedInV, VotersV
        <3>. QED BY <3>1, <3>2, <3>3 DEF Blocked
    <2>3. <<s, b>> \in E BY <2>1, <2>2
    <2>. QED BY <2>1, <2>3, <1>nm
<1>w. /\ votes \subseteq votes' /\ rc' = rc /\ rs' = rs /\ nlog' = nlog
    BY <1>post
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>f. \A v \in Vers : fr[v] \subseteq fr'[v] /\ fz[v] \subseteq fz'[v] /\ sa[v] \subseteq sa'[v]
    BY <1>sa, <1>post
<1>h. /\ \A h \in Honest, c \in Vers : c \in adv[h] => c \in adv'[h] /\ hev'[c][h] = hev[c][h]
      /\ \A c \in Vers, h \in Honest : c \in adv[h] => nlog[c][h] \subseteq nlog'[c][h]
    BY <1>post
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>hv, <1>f, <1>h, <1>g, <1>grow, <1>new, <1>post, CertKeep

(* Store, by a member or a standby member: a name is added to a log.        *)
LEMMA StoreCert ==
    ASSUME CInv, NEW w0 \in Honest, NEW n \in Names, Store(w0, n)
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK /\ FrozenStays BY DEF CInv, BaseC
<1>a. act[w0] /\ ~frz[w0] BY DEF Store
<1>v0. kv[w0] \in Vers /\ w0 \notin fr[kv[w0]] BY <1>a, <1>i DEF TypeOK, FrozenStays
<1>post. /\ nlog' = [nlog EXCEPT ![kv[w0]][w0] = @ \cup {n}]
         /\ UNCHANGED <<votes, adv, fr, hev, mir, fz, sa, rc, rs, nmlog, nsb, nfm>>
    BY DEF Store, vars
<1>c. CertType /\ CertSnap BY <1>i DEF Cert
<1>nlog. \A v \in Vers, h \in Honest :
           nlog'[v][h] = IF v = kv[w0] /\ h = w0 THEN nlog[v][h] \cup {n} ELSE nlog[v][h]
    BY <1>c, <1>post, <1>v0 DEF CertType
<1>T. CertType'
    <2>1. nlog' \in [Vers -> [Honest -> SUBSET Names]]
        <3>1. nlog \in [Vers -> [Honest -> SUBSET Names]] BY <1>c DEF CertType
        <3>2. nlog[kv[w0]][w0] \cup {n} \in SUBSET Names BY <3>1, <1>v0
        <3>3. nlog' = [nlog EXCEPT ![kv[w0]][w0] = nlog[kv[w0]][w0] \cup {n}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>. QED BY <2>1, <1>c, <1>post DEF CertType
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        <3>1. h \in fr[v] /\ h \in Honest BY <2>1, <1>post, <1>i DEF TypeOK
        <3>2. ~(v = kv[w0] /\ h = w0) BY <3>1, <1>v0
        <3>. QED BY <3>1, <3>2, <1>nlog, <1>c, <1>post DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        BY <2>2, <1>c, <1>post DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>grow. \A c \in Vers, h \in Honest : c \in adv[h] => nlog[c][h] \subseteq nlog'[c][h] BY <1>nlog
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>w. /\ votes \subseteq votes' /\ rc' = rc /\ rs' = rs /\ nmlog' = nmlog BY <1>post
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>hv, <1>grow, <1>post, CertKeep

LEMMA StoreSCert ==
    ASSUME CInv, NEW m0 \in Honest, NEW v0 \in Vers, NEW n \in Names, StoreS(m0, v0, n)
    PROVE  Cert'
<1>i. BaseC /\ Cert /\ TypeOK BY DEF CInv, BaseC
<1>a. m0 \notin fz[v0] BY DEF StoreS
<1>post. /\ nmlog' = [nmlog EXCEPT ![v0][m0] = @ \cup {n}]
         /\ UNCHANGED <<votes, adv, fr, hev, mir, fz, sa, rc, rs, nlog, nsb, nfm>>
    BY DEF StoreS, vars
<1>c. CertType /\ CertSnap BY <1>i DEF Cert
<1>nm. \A v \in Vers, h \in Honest :
           nmlog'[v][h] = IF v = v0 /\ h = m0 THEN nmlog[v][h] \cup {n} ELSE nmlog[v][h]
    BY <1>c, <1>post DEF CertType
<1>T. CertType'
    <2>1. nmlog' \in [Vers -> [Honest -> SUBSET Names]]
        <3>1. nmlog \in [Vers -> [Honest -> SUBSET Names]] BY <1>c DEF CertType
        <3>2. nmlog[v0][m0] \cup {n} \in SUBSET Names BY <3>1
        <3>3. nmlog' = [nmlog EXCEPT ![v0][m0] = nmlog[v0][m0] \cup {n}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>. QED BY <2>1, <1>c, <1>post DEF CertType
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        BY <2>1, <1>c, <1>post DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        <3>1. m \in fz[v] /\ m \in Honest BY <2>2, <1>post, <1>i DEF TypeOK
        <3>2. ~(v = v0 /\ m = m0) BY <3>1, <1>a
        <3>. QED BY <3>1, <3>2, <1>nm, <1>c, <1>post DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>grow. \A c \in Vers, m \in Honest : m \in sa[c] => nmlog[c][m] \subseteq nmlog'[c][m] BY <1>nm
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>w. /\ votes \subseteq votes' /\ rc' = rc /\ rs' = rs /\ nlog' = nlog BY <1>post
<1>. QED BY <1>i, <1>T, <1>S, <1>w, <1>hv, <1>grow, <1>post, CertKeep

(* ---- RECEIPT ------------------------------------------------------------ *)
LEMMA ReceiptCert ==
    ASSUME CInv, NEW w0 \in Honest, NEW s0 \in Sigils, NEW b0 \in Nat \X Tids, Receipt(w0, s0, b0)
    PROVE  Cert'
<1> DEFINE v0 == kv[w0]
           n0 == <<s0, b0>>
<1>i. BaseC /\ Cert /\ TypeOK /\ AdvShape /\ FrozenStays /\ VoteLogged /\ EvLogged BY DEF CInv, BaseC
<1>a. act[w0] /\ ~frz[w0] /\ b0 \notin lg[w0][s0] BY DEF Receipt, UnfrozenOK, HistoryOK
<1>v0. v0 \in Vers /\ v0 \in adv[w0] /\ w0 \in Members[v0] BY <1>a, <1>i DEF TypeOK, AdvShape
<1>n0. n0 \in Names BY DEF Names
(* the signer was never a reason for this certificate to fail              *)
<1>nf. w0 \notin fr[v0] BY <1>a, <1>i DEF FrozenStays
<1>nv. ~HV(v0, w0, s0, b0[1], b0[2])
    <2>1. b0[1] \in Nat /\ b0[2] \in Tids /\ b0 = <<b0[1], b0[2]>> OBVIOUS
    <2>. QED BY <2>1, <1>a, <1>i DEF VoteLogged
<1>nh. b0 \notin hev[v0][w0][s0] BY <1>a, <1>i DEF EvLogged
<1>post. /\ rc' = rc \cup {<<v0, w0, n0>>}
         /\ nlog' = [nlog EXCEPT ![v0][w0] = @ \cup {n0}]
         /\ UNCHANGED <<votes, adv, fr, hev, mir, fz, sa, rs, nmlog, nsb, nfm>>
    BY DEF Receipt, vars
<1>c. /\ CertType /\ CertSigned /\ CertSnap /\ CertNoHist /\ CertMirHist /\ CertVeto /\ CertCarried
    BY <1>i DEF Cert
<1>nlog. \A v \in Vers, h \in Honest :
           nlog'[v][h] = IF v = v0 /\ h = w0 THEN nlog[v][h] \cup {n0} ELSE nlog[v][h]
    BY <1>c, <1>post, <1>v0 DEF CertType
<1>mono. \A c \in Vers, s \in Sigils, b \in Nat \X Tids : Blocked(c, s, b) => Blocked(c, s, b)'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, Blocked(c, s, b)
                 PROVE  Blocked(c, s, b)'
        OBVIOUS
    <2>1. CASE \E h \in Members[c] \cap Honest :
              /\ <<c, h, <<s, b>>>> \notin rc
              /\ h \in fr[c] \/ HV(c, h, s, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s])
        <3>1. PICK h \in Members[c] \cap Honest :
              /\ <<c, h, <<s, b>>>> \notin rc
              /\ h \in fr[c] \/ HV(c, h, s, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s])
            BY <2>1
        <3>2. <<c, h, <<s, b>>>> # <<v0, w0, n0>>
            <4> SUFFICES ASSUME c = v0, h = w0, s = s0, b = b0 PROVE FALSE OBVIOUS
            <4>. QED BY <3>1, <1>nf, <1>nv, <1>nh
        <3>3. <<c, h, <<s, b>>>> \notin rc' BY <3>1, <3>2, <1>post
        <3>4. h \in fr'[c] \/ HV(c, h, s, b[1], b[2])' \/ (c \in adv'[h] /\ b \in hev'[c][h][s])
            BY <3>1, <1>post DEF HV
        <3>. QED BY <3>3, <3>4 DEF Blocked
    <2>2. CASE \E m \in Committee[c] \cap Honest :
              /\ <<c, m, <<s, b>>>> \notin rs
              /\ m \in fz[c] \/ b \in mir[c][m][s]
        BY <2>2, <1>post DEF Blocked
    <2>3. CASE \E va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2])
        BY <2>3, <1>post DEF Blocked, SealedIn, SealedInV, VotersV
    <2>. QED BY <2>1, <2>2, <2>3 DEF Blocked
<1>T. CertType'
    <2>1. nlog' \in [Vers -> [Honest -> SUBSET Names]]
        <3>1. nlog \in [Vers -> [Honest -> SUBSET Names]] BY <1>c DEF CertType
        <3>2. nlog[v0][w0] \cup {n0} \in SUBSET Names BY <3>1, <1>v0, <1>n0
        <3>3. nlog' = [nlog EXCEPT ![v0][w0] = nlog[v0][w0] \cup {n0}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>2. rc' \subseteq Receipts BY <1>c, <1>post, <1>v0, <1>n0 DEF CertType, Receipts
    <2>. QED BY <2>1, <2>2, <1>c, <1>post DEF CertType
<1>G. CertSigned'
    <2>1. ASSUME NEW c \in Vers, NEW h \in Honest, NEW n \in Names, <<c, h, n>> \in rc'
          PROVE  h \in Members[c] /\ c \in adv'[h] /\ n \in nlog'[c][h]
        <3>1. CASE <<c, h, n>> \in rc
            <4>1. h \in Members[c] /\ c \in adv[h] /\ n \in nlog[c][h] BY <3>1, <1>c DEF CertSigned
            <4>. QED BY <4>1, <1>nlog, <1>post
        <3>2. CASE <<c, h, n>> = <<v0, w0, n0>>
            <4>1. c = v0 /\ h = w0 /\ n = n0 BY <3>2
            <4>. QED BY <4>1, <1>v0, <1>nlog, <1>post
        <3>. QED BY <3>1, <3>2, <2>1, <1>post
    <2>2. ASSUME NEW c \in Vers, NEW m \in Honest, NEW n \in Names, <<c, m, n>> \in rs'
          PROVE  m \in Committee[c] /\ m \in sa'[c] /\ n \in nmlog'[c][m]
        BY <2>2, <1>c, <1>post DEF CertSigned
    <2>. QED BY <2>1, <2>2 DEF CertSigned
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        <3>1. h \in fr[v] /\ h \in Honest BY <2>1, <1>post, <1>i DEF TypeOK
        <3>2. ~(v = v0 /\ h = w0) BY <3>1, <1>nf
        <3>. QED BY <3>1, <3>2, <1>nlog, <1>c, <1>post DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        BY <2>2, <1>c, <1>post DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>N. CertNoHist'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW h \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, h, <<s, b>>>> \in rc'
                 PROVE  b \notin hev'[c][h][s]
        BY DEF CertNoHist
    <2>1. CASE <<c, h, <<s, b>>>> \in rc BY <2>1, <1>c, <1>post DEF CertNoHist
    <2>2. CASE <<c, h, <<s, b>>>> = <<v0, w0, n0>>
        <3>1. c = v0 /\ h = w0 /\ s = s0 /\ b = b0 BY <2>2
        <3>. QED BY <3>1, <1>nh, <1>post
    <2>. QED BY <2>1, <2>2, <1>post
<1>M. CertMirHist'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW m \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, m, <<s, b>>>> \in rs', b \in mir'[c][m][s]
                 PROVE  Blocked(c, s, b)'
        BY DEF CertMirHist
    <2>1. Blocked(c, s, b) BY <1>c, <1>post DEF CertMirHist
    <2>. QED BY <2>1, <1>mono
<1>V. CertVeto'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW x \in Vers, NEW h \in Honest, NEW s \in Sigils,
                        NEW g \in Nat, NEW t \in Tids, c <= x, HV(x, h, s, g, t)'
                 PROVE  Blocked(c, s, <<g, t>>)'
        BY DEF CertVeto
    <2>1. Blocked(c, s, <<g, t>>) BY <1>c, <1>post DEF CertVeto, HV
    <2>2. <<g, t>> \in Nat \X Tids OBVIOUS
    <2>. QED BY <2>1, <2>2, <1>mono
<1>C. CertCarried'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, ~Blocked(c, s, b)'
                 PROVE  Carried(c, <<s, b>>)'
        BY DEF CertCarried
    <2>1. ~Blocked(c, s, b) BY <1>mono
    <2>2. Carried(c, <<s, b>>) BY <2>1, <1>c DEF CertCarried
    <2>3. ASSUME NEW x \in Vers, c < x
          PROVE  /\ \A h \in Honest : x \in adv'[h] => <<s, b>> \in nlog'[x][h]
                 /\ \A m \in Honest : m \in sa'[x] => <<s, b>> \in nmlog'[x][m]
        <3>1. /\ \A h \in Honest : x \in adv[h] => <<s, b>> \in nlog[x][h]
              /\ \A m \in Honest : m \in sa[x] => <<s, b>> \in nmlog[x][m]
            BY <2>2, <2>3 DEF Carried
        <3>. QED BY <3>1, <1>nlog, <1>post
    <2>. QED BY <2>3 DEF Carried
<1>. QED BY <1>T, <1>G, <1>S, <1>N, <1>M, <1>V, <1>C DEF Cert

LEMMA ReceiptSCert ==
    ASSUME CInv, NEW m0 \in Honest, NEW v0 \in Vers, NEW s0 \in Sigils, NEW b0 \in Nat \X Tids,
           ReceiptS(m0, v0, s0, b0)
    PROVE  Cert'
<1> DEFINE n0 == <<s0, b0>>
<1>i. BaseC /\ Cert /\ TypeOK BY DEF CInv, BaseC
<1>a. /\ m0 \in Committee[v0] /\ m0 \in sa[v0] /\ m0 \notin fz[v0] /\ b0 \notin mir[v0][m0][s0]
    BY DEF ReceiptS, UnfencedOK, SHistoryOK
<1>n0. n0 \in Names BY DEF Names
<1>post. /\ rs' = rs \cup {<<v0, m0, n0>>}
         /\ nmlog' = [nmlog EXCEPT ![v0][m0] = @ \cup {n0}]
         /\ UNCHANGED <<votes, adv, fr, hev, mir, fz, sa, rc, nlog, nsb, nfm>>
    BY DEF ReceiptS, vars
<1>c. /\ CertType /\ CertSigned /\ CertSnap /\ CertNoHist /\ CertMirHist /\ CertVeto /\ CertCarried
    BY <1>i DEF Cert
<1>nm. \A v \in Vers, h \in Honest :
           nmlog'[v][h] = IF v = v0 /\ h = m0 THEN nmlog[v][h] \cup {n0} ELSE nmlog[v][h]
    BY <1>c, <1>post DEF CertType
<1>mono. \A c \in Vers, s \in Sigils, b \in Nat \X Tids : Blocked(c, s, b) => Blocked(c, s, b)'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, Blocked(c, s, b)
                 PROVE  Blocked(c, s, b)'
        OBVIOUS
    <2>1. CASE \E h \in Members[c] \cap Honest :
              /\ <<c, h, <<s, b>>>> \notin rc
              /\ h \in fr[c] \/ HV(c, h, s, b[1], b[2]) \/ (c \in adv[h] /\ b \in hev[c][h][s])
        BY <2>1, <1>post DEF Blocked, HV
    <2>2. CASE \E m \in Committee[c] \cap Honest :
              /\ <<c, m, <<s, b>>>> \notin rs
              /\ m \in fz[c] \/ b \in mir[c][m][s]
        <3>1. PICK m \in Committee[c] \cap Honest :
              /\ <<c, m, <<s, b>>>> \notin rs
              /\ m \in fz[c] \/ b \in mir[c][m][s]
            BY <2>2
        <3>2. <<c, m, <<s, b>>>> # <<v0, m0, n0>>
            <4> SUFFICES ASSUME c = v0, m = m0, s = s0, b = b0 PROVE FALSE OBVIOUS
            <4>. QED BY <3>1, <1>a
        <3>3. <<c, m, <<s, b>>>> \notin rs' BY <3>1, <3>2, <1>post
        <3>4. m \in fz'[c] \/ b \in mir'[c][m][s] BY <3>1, <1>post
        <3>. QED BY <3>3, <3>4 DEF Blocked
    <2>3. CASE \E va \in Vers : va < c /\ SealedIn(va, s, b[1], b[2])
        BY <2>3, <1>post DEF Blocked, SealedIn, SealedInV, VotersV
    <2>. QED BY <2>1, <2>2, <2>3 DEF Blocked
<1>T. CertType'
    <2>1. nmlog' \in [Vers -> [Honest -> SUBSET Names]]
        <3>1. nmlog \in [Vers -> [Honest -> SUBSET Names]] BY <1>c DEF CertType
        <3>2. nmlog[v0][m0] \cup {n0} \in SUBSET Names BY <3>1, <1>n0
        <3>3. nmlog' = [nmlog EXCEPT ![v0][m0] = nmlog[v0][m0] \cup {n0}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>2. rs' \subseteq Receipts BY <1>c, <1>post, <1>n0 DEF CertType, Receipts
    <2>. QED BY <2>1, <2>2, <1>c, <1>post DEF CertType
<1>G. CertSigned'
    <2>1. ASSUME NEW c \in Vers, NEW h \in Honest, NEW n \in Names, <<c, h, n>> \in rc'
          PROVE  h \in Members[c] /\ c \in adv'[h] /\ n \in nlog'[c][h]
        BY <2>1, <1>c, <1>post DEF CertSigned
    <2>2. ASSUME NEW c \in Vers, NEW m \in Honest, NEW n \in Names, <<c, m, n>> \in rs'
          PROVE  m \in Committee[c] /\ m \in sa'[c] /\ n \in nmlog'[c][m]
        <3>1. CASE <<c, m, n>> \in rs
            <4>1. m \in Committee[c] /\ m \in sa[c] /\ n \in nmlog[c][m] BY <3>1, <1>c DEF CertSigned
            <4>. QED BY <4>1, <1>nm, <1>post
        <3>2. CASE <<c, m, n>> = <<v0, m0, n0>>
            <4>1. c = v0 /\ m = m0 /\ n = n0 BY <3>2
            <4>. QED BY <4>1, <1>a, <1>nm, <1>post
        <3>. QED BY <3>1, <3>2, <2>2, <1>post
    <2>. QED BY <2>1, <2>2 DEF CertSigned
<1>S. CertSnap'
    <2>1. ASSUME NEW v \in Vers, NEW h \in fr'[v] PROVE nsb'[v][h] = nlog'[v][h]
        BY <2>1, <1>c, <1>post DEF CertSnap
    <2>2. ASSUME NEW v \in Vers, NEW m \in fz'[v] PROVE nfm'[v][m] = nmlog'[v][m]
        <3>1. m \in fz[v] /\ m \in Honest BY <2>2, <1>post, <1>i DEF TypeOK
        <3>2. ~(v = v0 /\ m = m0) BY <3>1, <1>a
        <3>. QED BY <3>1, <3>2, <1>nm, <1>c, <1>post DEF CertSnap
    <2>. QED BY <2>1, <2>2 DEF CertSnap
<1>N. CertNoHist' BY <1>c, <1>post DEF CertNoHist
<1>M. CertMirHist'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW m \in Honest, NEW s \in Sigils, NEW b \in Nat \X Tids,
                        <<c, m, <<s, b>>>> \in rs', b \in mir'[c][m][s]
                 PROVE  Blocked(c, s, b)'
        BY DEF CertMirHist
    <2>1. CASE <<c, m, <<s, b>>>> \in rs
        <3>1. Blocked(c, s, b) BY <2>1, <1>c, <1>post DEF CertMirHist
        <3>. QED BY <3>1, <1>mono
    <2>2. CASE <<c, m, <<s, b>>>> = <<v0, m0, n0>>
        <3>1. c = v0 /\ m = m0 /\ s = s0 /\ b = b0 BY <2>2
        <3>. QED BY <3>1, <1>a, <1>post
    <2>. QED BY <2>1, <2>2, <1>post
<1>V. CertVeto'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW x \in Vers, NEW h \in Honest, NEW s \in Sigils,
                        NEW g \in Nat, NEW t \in Tids, c <= x, HV(x, h, s, g, t)'
                 PROVE  Blocked(c, s, <<g, t>>)'
        BY DEF CertVeto
    <2>1. Blocked(c, s, <<g, t>>) BY <1>c, <1>post DEF CertVeto, HV
    <2>2. <<g, t>> \in Nat \X Tids OBVIOUS
    <2>. QED BY <2>1, <2>2, <1>mono
<1>C. CertCarried'
    <2> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, ~Blocked(c, s, b)'
                 PROVE  Carried(c, <<s, b>>)'
        BY DEF CertCarried
    <2>1. ~Blocked(c, s, b) BY <1>mono
    <2>2. Carried(c, <<s, b>>) BY <2>1, <1>c DEF CertCarried
    <2>3. ASSUME NEW x \in Vers, c < x
          PROVE  /\ \A h \in Honest : x \in adv'[h] => <<s, b>> \in nlog'[x][h]
                 /\ \A m \in Honest : m \in sa'[x] => <<s, b>> \in nmlog'[x][m]
        <3>1. /\ \A h \in Honest : x \in adv[h] => <<s, b>> \in nlog[x][h]
              /\ \A m \in Honest : m \in sa[x] => <<s, b>> \in nmlog[x][m]
            BY <2>2, <2>3 DEF Carried
        <3>. QED BY <3>1, <1>nm, <1>post
    <2>. QED BY <2>3 DEF Carried
<1>. QED BY <1>T, <1>G, <1>S, <1>N, <1>M, <1>V, <1>C DEF Cert

(* =========================  the whole machine  ========================== *)
LEMMA CInitInv == CInit => CInv
<1> SUFFICES ASSUME CInit PROVE CInv OBVIOUS
<1>v. votes = {} BY DEF CInit, Init
<1>r. InitRecords BY DEF CInit, Init
<1>c. /\ rc = {} /\ rs = {}
      /\ nlog = [v \in Vers |-> [w \in Honest |-> {}]]
      /\ nmlog = [v \in Vers |-> [w \in Honest |-> {}]]
      /\ nsb = [v \in Vers |-> [w \in Honest |-> {}]]
      /\ nfm = [v \in Vers |-> [w \in Honest |-> {}]]
    BY DEF CInit
<1>I. Inv BY InitInv DEF CInit
<1>e. /\ \A w \in Honest : adv[w] \subseteq {0}
      /\ \A v \in Vers : fr[v] = {} /\ fz[v] = {} /\ sa[v] = {}
    BY <1>r DEF InitRecords
<1>hv. \A v, w, s, g, t : ~HV(v, w, s, g, t) BY <1>v DEF HV
<1>LO. LogOKC BY <1>I, NormalImpliesC DEF Inv, LogOK, LogOKC
<1>VJ. VoteJustC BY <1>hv DEF VoteJustC
<1>SN. SealedNormalC BY <1>I, NormalImpliesC DEF Inv, SealedNormal, SealedNormalC
<1>LI. Lin BY <1>e DEF Lin
<1>SY. SLin BY <1>e DEF SLin
<1>B. BaseC BY <1>I, <1>LO, <1>VJ, <1>SN, <1>LI, <1>SY DEF Inv, BaseC
<1>T. CertType BY <1>c DEF CertType
<1>1. CertSigned BY <1>c DEF CertSigned
<1>2. CertSnap BY <1>e DEF CertSnap
<1>3. CertNoHist BY <1>c DEF CertNoHist
<1>4. CertMirHist BY <1>c DEF CertMirHist
<1>5. CertVeto BY <1>hv DEF CertVeto
<1>6. CertCarried BY <1>e, VersType DEF CertCarried, Carried
<1>. QED BY <1>B, <1>T, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF CInv, Cert

LEMMA CNextInv == CInv /\ [CNext]_cvars => CInv'
<1> SUFFICES ASSUME CInv, [CNext]_cvars PROVE CInv' OBVIOUS
<1>i. BaseC /\ Cert BY DEF CInv
<1>ty. TypeOK BY <1>i DEF BaseC
<1> SUFFICES BaseC' /\ Cert' BY DEF CInv
<1>1. CASE \E w \in Honest, s \in Sigils, t \in Tids : CSpend(w, s, t)
    <2>1. PICK w \in Honest, s \in Sigils, t \in Tids : CSpend(w, s, t) BY <1>1
    <2>2. Spend(w, s, t) /\ rc' = rc /\ rs' = rs BY <2>1 DEF CSpend, cx
    <2>. QED BY <2>1, <2>2, <1>i, CSpendInv, SpendCert
<1>2. CASE \E w \in Honest, s \in Sigils : CRelease(w, s)
    <2>1. PICK w \in Honest, s \in Sigils : CRelease(w, s) BY <1>2
    <2>2. Release(w, s) /\ UNCHANGED cx /\ rc' = rc /\ rs' = rs BY <2>1 DEF CRelease, cx
    <2>3. votes' = votes /\ UNCHANGED <<adv, fr, hev, mir, fz, sa>> BY <2>2 DEF Release
    <2>. QED BY <2>2, <2>3, <1>i, CReleaseInv, QuietCert
<1>3. CASE \E w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : CReleaseCand(w, s, c, ng)
    <2>1. PICK w \in Honest, s \in Sigils, c \in Nat \X Tids, ng \in Nat : CReleaseCand(w, s, c, ng)
        BY <1>3
    <2>2. ReleaseCand(w, s, c, ng) /\ UNCHANGED cx /\ rc' = rc /\ rs' = rs BY <2>1 DEF CReleaseCand, cx
    <2>3. votes' = votes /\ UNCHANGED <<adv, fr, hev, mir, fz, sa>> BY <2>2 DEF ReleaseCand
    <2>. QED BY <2>2, <2>3, <1>i, CReleaseCandInv, QuietCert
<1>4. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids : CResolveContested(w, s, b)
    <2>1. PICK w \in Honest, s \in Sigils, b \in Nat \X Tids : CResolveContested(w, s, b) BY <1>4
    <2>2. ResolveContested(w, s, b) /\ UNCHANGED cx /\ rc' = rc /\ rs' = rs
        BY <2>1 DEF CResolveContested, cx
    <2>3. votes' = votes /\ UNCHANGED <<adv, fr, hev, mir, fz, sa>> BY <2>2 DEF ResolveContested
    <2>. QED BY <2>2, <2>3, <1>i, CResolveInv, QuietCert
<1>5. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids, D \in [Sigils -> SUBSET (Nat \X Tids)] :
              CLoneSurvivor(w, s, b, D)
    <2>1. PICK w \in Honest, s \in Sigils, b \in Nat \X Tids, D \in [Sigils -> SUBSET (Nat \X Tids)] :
              CLoneSurvivor(w, s, b, D)
        BY <1>5
    <2>2. /\ UNCHANGED cx /\ rc' = rc /\ rs' = rs
          /\ votes' = votes /\ UNCHANGED <<adv, fr, hev, mir, fz, sa>>
        BY <2>1 DEF CLoneSurvivor, cx
    <2>. QED BY <2>1, <2>2, <1>i, CLoneInv, QuietCert
<1>6. CASE \E w \in Honest : CFreeze(w)
    <2>1. PICK w \in Honest : CFreeze(w) BY <1>6
    <2>2. Freeze(w) /\ rc' = rc /\ rs' = rs BY <2>1 DEF CFreeze
    <2>. QED BY <2>1, <2>2, <1>i, CFreezeInv, FreezeCert
<1>7. CASE \E w \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds, XD \in ForgeDead,
              XS \in ForgeSeals, NG \in [Sigils -> Nat], D \in [Sigils -> SUBSET (Nat \X Tids)],
              E \in SUBSET Names : CAdopt(w, v, F, XB, XD, XS, NG, D, E)
    <2>1. PICK w \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds, XD \in ForgeDead,
              XS \in ForgeSeals, NG \in [Sigils -> Nat], D \in [Sigils -> SUBSET (Nat \X Tids)],
              E \in SUBSET Names : CAdopt(w, v, F, XB, XD, XS, NG, D, E)
        BY <1>7
    <2> DEFINE EBf == [s \in Sigils |-> EvB(v - 1, F, XB, s) \ D[s]]
               EDf == [s \in Sigils |-> EvD(v - 1, F, XD, s)]
    <2>2. /\ v >= 1 /\ v - 1 \in Vers
          /\ F \subseteq Members[v - 1] /\ Cardinality(F) >= Quorum[v - 1]
          /\ F \cap Honest \subseteq fr[v - 1]
          /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
          /\ AdoptCore(w, v, EBf, EDf, XS, NG)
          /\ E \subseteq Names /\ \A h \in F \cap Honest : nsb[v - 1][h] \subseteq E
          /\ nlog' = [nlog EXCEPT ![v][w] = E]
          /\ UNCHANGED <<rc, rs, nmlog, nsb, nfm>>
        BY <2>1 DEF CAdopt
    <2>3. [s \in Sigils |-> EvB(v - 1, F, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
        BY <2>2, <1>i, CEvBType
    <2>4. EBf \in [Sigils -> SUBSET (Nat \X Tids)] BY <2>3
    <2>5. \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
             (c < v /\ ~Blocked(c, s, b)) => <<s, b>> \in E
        <3> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, c < v,
                            ~Blocked(c, s, b)
                     PROVE  <<s, b>> \in E
            OBVIOUS
        <3>1. \E h \in F \cap Honest : <<s, b>> \in nsb[v - 1][h] BY <2>2, <1>i, CarryR
        <3>. QED BY <3>1, <2>2
    <2>6. BaseC' BY <2>1, <1>i, AdoptBase
    <2>7. Cert' BY <2>2, <2>4, <2>5, AdoptCert
    <2>. QED BY <2>6, <2>7
<1>8. CASE \E w \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds, XD \in ForgeDead,
              XS \in ForgeSeals, NG \in [Sigils -> Nat], D \in [Sigils -> SUBSET (Nat \X Tids)],
              E \in SUBSET Names : CAdoptS(w, v, T, XB, XD, XS, NG, D, E)
    <2>1. PICK w \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds, XD \in ForgeDead,
              XS \in ForgeSeals, NG \in [Sigils -> Nat], D \in [Sigils -> SUBSET (Nat \X Tids)],
              E \in SUBSET Names : CAdoptS(w, v, T, XB, XD, XS, NG, D, E)
        BY <1>8
    <2> DEFINE EMf == [s \in Sigils |-> EvM(v - 1, T, XB, s) \ D[s]]
    <2>2. /\ v >= 1 /\ v - 1 \in Vers /\ HasSucc(v - 1)
          /\ T \subseteq Committee[v - 1] /\ Cardinality(T) >= KQuorum[v - 1]
          /\ T \cap Honest \subseteq fz[v - 1]
          /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
          /\ AdoptCore(w, v, EMf, XD, XS, NG)
          /\ E \subseteq Names /\ \A m \in T \cap Honest : nfm[v - 1][m] \subseteq E
          /\ nlog' = [nlog EXCEPT ![v][w] = E]
          /\ UNCHANGED <<rc, rs, nmlog, nsb, nfm>>
        BY <2>1 DEF CAdoptS
    <2>3. [s \in Sigils |-> EvM(v - 1, T, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
        BY <2>2, <1>i, CEvMType
    <2>4. EMf \in [Sigils -> SUBSET (Nat \X Tids)] BY <2>3
    <2>5. \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
             (c < v /\ ~Blocked(c, s, b)) => <<s, b>> \in E
        <3> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, c < v,
                            ~Blocked(c, s, b)
                     PROVE  <<s, b>> \in E
            OBVIOUS
        <3>1. \E m \in T \cap Honest : <<s, b>> \in nfm[v - 1][m] BY <2>2, <1>i, CarryS
        <3>. QED BY <3>1, <2>2
    <2>6. BaseC' BY <2>1, <1>i, AdoptSBase
    <2>7. Cert' BY <2>2, <2>4, <2>5, AdoptCert
    <2>. QED BY <2>6, <2>7
<1>9. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : CMirrorAck(m, v, s, b)
    <2>1. PICK m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : CMirrorAck(m, v, s, b) BY <1>9
    <2>2. MirrorAck(m, v, s, b) /\ rc' = rc /\ rs' = rs BY <2>1 DEF CMirrorAck, cx
    <2>. QED BY <2>1, <2>2, <1>i, CMirrorAckInv, MirrorCert
<1>10. CASE \E m \in Honest, v \in Vers : CFence(m, v)
    <2>1. PICK m \in Honest, v \in Vers : CFence(m, v) BY <1>10
    <2>2. Fence(m, v) /\ rc' = rc /\ rs' = rs BY <2>1 DEF CFence
    <2>. QED BY <2>1, <2>2, <1>i, CFenceInv, FenceCert
<1>11. CASE \E m \in Honest, XB \in ForgeBinds : CStandby0(m, XB)
    <2>1. PICK m \in Honest, XB \in ForgeBinds : CStandby0(m, XB) BY <1>11
    <2>2. 0 \in Vers /\ StandbyCore(m, 0, XB) /\ UNCHANGED cx BY <2>1 DEF CStandby0, Standby0
    <2> DEFINE E == {}
    <2>3. /\ E \subseteq Names /\ nmlog' = [nmlog EXCEPT ![0][m] = @ \cup E]
          /\ UNCHANGED <<rc, rs, nlog, nsb, nfm>>
        <3>1. nmlog \in [Vers -> [Honest -> SUBSET Names]] BY <1>i DEF Cert, CertType
        <3>. QED BY <3>1, <2>2, VersType DEF cx
    <2>4. \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
             (c < 0 /\ ~Blocked(c, s, b)) => <<s, b>> \in E
        BY VersType
    <2>5. Cert' BY <2>2, <2>3, <2>4, StandbyCert
    <2>. QED BY <2>1, <2>5, <1>i, Standby0Base
<1>12. CASE \E m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds,
              D \in [Sigils -> SUBSET (Nat \X Tids)], E \in SUBSET Names : CStandbyR(m, v, F, XB, D, E)
    <2>1. PICK m \in Honest, v \in Vers, F \in SUBSET Witnesses, XB \in ForgeBinds,
              D \in [Sigils -> SUBSET (Nat \X Tids)], E \in SUBSET Names : CStandbyR(m, v, F, XB, D, E)
        BY <1>12
    <2> DEFINE EBf == [s \in Sigils |-> EvB(v - 1, F, XB, s) \ D[s]]
    <2>2. /\ v - 1 \in Vers
          /\ F \subseteq Members[v - 1] /\ Cardinality(F) >= Quorum[v - 1]
          /\ F \cap Honest \subseteq fr[v - 1]
          /\ StandbyCore(m, v, EBf)
          /\ E \subseteq Names /\ \A h \in F \cap Honest : nsb[v - 1][h] \subseteq E
          /\ nmlog' = [nmlog EXCEPT ![v][m] = @ \cup E]
          /\ UNCHANGED <<rc, rs, nlog, nsb, nfm>>
        BY <2>1 DEF CStandbyR
    <2>5. \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
             (c < v /\ ~Blocked(c, s, b)) => <<s, b>> \in E
        <3> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, c < v,
                            ~Blocked(c, s, b)
                     PROVE  <<s, b>> \in E
            OBVIOUS
        <3>1. \E h \in F \cap Honest : <<s, b>> \in nsb[v - 1][h] BY <2>2, <1>i, CarryR
        <3>. QED BY <3>1, <2>2
    <2>6. BaseC' BY <2>1, <1>i, StandbyRBase
    <2>7. Cert' BY <2>2, <2>5, StandbyCert
    <2>. QED BY <2>6, <2>7
<1>13. CASE \E m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds,
              D \in [Sigils -> SUBSET (Nat \X Tids)], E \in SUBSET Names : CStandbyS(m, v, T, XB, D, E)
    <2>1. PICK m \in Honest, v \in Vers, T \in SUBSET Witnesses, XB \in ForgeBinds,
              D \in [Sigils -> SUBSET (Nat \X Tids)], E \in SUBSET Names : CStandbyS(m, v, T, XB, D, E)
        BY <1>13
    <2> DEFINE EMf == [s \in Sigils |-> EvM(v - 1, T, XB, s) \ D[s]]
    <2>2. /\ v - 1 \in Vers /\ HasSucc(v - 1)
          /\ T \subseteq Committee[v - 1] /\ Cardinality(T) >= KQuorum[v - 1]
          /\ T \cap Honest \subseteq fz[v - 1]
          /\ StandbyCore(m, v, EMf)
          /\ E \subseteq Names /\ \A h \in T \cap Honest : nfm[v - 1][h] \subseteq E
          /\ nmlog' = [nmlog EXCEPT ![v][m] = @ \cup E]
          /\ UNCHANGED <<rc, rs, nlog, nsb, nfm>>
        BY <2>1 DEF CStandbyS
    <2>5. \A c \in Vers, s \in Sigils, b \in Nat \X Tids :
             (c < v /\ ~Blocked(c, s, b)) => <<s, b>> \in E
        <3> SUFFICES ASSUME NEW c \in Vers, NEW s \in Sigils, NEW b \in Nat \X Tids, c < v,
                            ~Blocked(c, s, b)
                     PROVE  <<s, b>> \in E
            OBVIOUS
        <3>1. \E h \in T \cap Honest : <<s, b>> \in nfm[v - 1][h] BY <2>2, <1>i, CarryS
        <3>. QED BY <3>1, <2>2
    <2>6. BaseC' BY <2>1, <1>i, StandbySBase
    <2>7. Cert' BY <2>2, <2>5, StandbyCert
    <2>. QED BY <2>6, <2>7
<1>14. CASE \E w \in Honest, n \in Names : Store(w, n)
    <2>1. PICK w \in Honest, n \in Names : Store(w, n) BY <1>14
    <2>2. UNCHANGED vars /\ rc \subseteq rc' /\ rs \subseteq rs' BY <2>1 DEF Store
    <2>. QED BY <2>1, <2>2, <1>i, GrowInv, StoreCert
<1>15. CASE \E m \in Honest, v \in Vers, n \in Names : StoreS(m, v, n)
    <2>1. PICK m \in Honest, v \in Vers, n \in Names : StoreS(m, v, n) BY <1>15
    <2>2. UNCHANGED vars /\ rc \subseteq rc' /\ rs \subseteq rs' BY <2>1 DEF StoreS
    <2>. QED BY <2>1, <2>2, <1>i, GrowInv, StoreSCert
<1>16. CASE \E w \in Honest, s \in Sigils, b \in Nat \X Tids : Receipt(w, s, b)
    <2>1. PICK w \in Honest, s \in Sigils, b \in Nat \X Tids : Receipt(w, s, b) BY <1>16
    <2>2. UNCHANGED vars /\ rc \subseteq rc' /\ rs \subseteq rs' BY <2>1 DEF Receipt
    <2>. QED BY <2>1, <2>2, <1>i, GrowInv, ReceiptCert
<1>17. CASE \E m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : ReceiptS(m, v, s, b)
    <2>1. PICK m \in Honest, v \in Vers, s \in Sigils, b \in Nat \X Tids : ReceiptS(m, v, s, b) BY <1>17
    <2>2. UNCHANGED vars /\ rc \subseteq rc' /\ rs \subseteq rs' BY <2>1 DEF ReceiptS
    <2>. QED BY <2>1, <2>2, <1>i, GrowInv, ReceiptSCert
<1>18. CASE \E b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : CByzVote(b, v, s, g, t)
    <2>1. PICK b \in Byz, v \in Vers, s \in Sigils, g \in Nat, t \in Tids : CByzVote(b, v, s, g, t) BY <1>18
    <2>2. ByzVote(b, v, s, g, t) /\ rc' = rc /\ rs' = rs BY <2>1 DEF CByzVote, cx
    <2>. QED BY <2>1, <2>2, <1>i, CByzVoteInv, ByzCert
<1>19. CASE UNCHANGED cvars
    <2>1. UNCHANGED vars /\ rc \subseteq rc' /\ rs \subseteq rs' /\ UNCHANGED cx
          /\ votes' = votes /\ UNCHANGED <<adv, fr, hev, mir, fz, sa>>
        BY <1>19 DEF cvars, cx, vars
    <2>. QED BY <2>1, <1>i, GrowInv, QuietCert
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12,
            <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19 DEF CNext

-----------------------------------------------------------------------------
(* =====================  MAIN THEOREMS (unbounded)  ====================== *)
THEOREM SpecCInv == CSpec => []CInv
<1>1. CInit => CInv BY CInitInv
<1>2. CInv /\ [CNext]_cvars => CInv' BY CNextInv
<1>. QED BY <1>1, <1>2, PTL DEF CSpec

(* No sigil is an input of two different complete transitions.              *)
THEOREM CSpecSafety == CSpec => []Safety
<1>1. CInv => Safety BY CInv_Safety
<1>. QED BY <1>1, SpecCInv, PTL

THEOREM CSpecOneSealAcrossVersions == CSpec => []OneSealAcrossVersions
<1>1. CInv => OneSealAcrossVersions BY CInv_OneSeal
<1>. QED BY <1>1, SpecCInv, PTL

THEOREM CSpecDeathProofsSound == CSpec => []DeathProofsSound
<1>1. CInv => DeathProofsSound BY CInv_DeathProofsSound
<1>. QED BY <1>1, SpecCInv, PTL

THEOREM CSpecHonestNoEquiv == CSpec => []HonestNoEquiv
<1>1. CInv => HonestNoEquiv BY DEF CInv, BaseC, NoEquiv
<1>. QED BY <1>1, SpecCInv, PTL

THEOREM CSpecFinalNeverSealed == CSpec => []FinalNeverSealed
<1>1. CInv => FinalNeverSealed BY CInv_FinalNeverSealed
<1>. QED BY <1>1, SpecCInv, PTL
=============================================================================
