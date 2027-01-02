-------------------------- MODULE SigilCertHistory --------------------------
(***************************************************************************)
(* NO CERTIFICATE NAMES A SEALED TRANSITION, AND A SEALED BINDING IS NEVER  *)
(* LOST (SPEC 5.8), for every number of versions, members, standby members *)
(* and transitions (TLAPS).                                                *)
(*                                                                         *)
(* SigilCertVeto.tla leaves bind entries out.  This module adds them to the *)
(* same machine, with the one rule that needs them:                        *)
(*                                                                         *)
(*   Sign    a certificate of v only if no honest member of v, and no       *)
(*           honest standby member of its committee, has EVER logged a bind *)
(*           of what it names (witness.ever_bound, Standby.mirrored).      *)
(*   Vote    logs the bind; with a successor committee only after a quorum  *)
(*           of it mirrored the bind (SPEC 5.1, 5.5).                      *)
(*   Join    (ADOPT, STANDBY) keeps every bind of the handover, except that *)
(*           it MAY drop any that a final certificate names, whichever      *)
(*           adopter it is and whatever it can or cannot verify.           *)
(*                                                                         *)
(* Release entries do not appear at all: nothing here rests on an adopter  *)
(* verifying a death proof, or on the entry reaching it.                   *)
(*                                                                         *)
(* PROVED:  SealedCarried     a seal in v: every honest participant of every *)
(*                            later version holds the bind;                *)
(*          CertifiedNeverSealed   a final certificate (signed and stored   *)
(*                            everywhere) names a transition that no        *)
(*                            version, earlier or later, ever seals.        *)
(* So a certificate drops no binding a seal rests on.  Not modelled: how   *)
(* ADOPT turns the logs into a record (that a logged bind is never left    *)
(* behind as "unbound at g" is SigilRotProofs.tla), generations (an id     *)
(* names one (sigil, generation, tid)), checkpoints, old builds.           *)
(***************************************************************************)
EXTENDS SigilCertVeto

ASSUME SomeHonest == \A v \in Vers : Members[v] \cap Honest # {}
ASSUME QuorumMeet ==
    \A v \in Vers : \A P, Q \in Quorums[v] : P \cap Q \cap Honest # {}
ASSUME KQuorumMeet ==
    \A v \in Vers : \A S, T \in KQuorums[v] : S \cap T \cap Honest # {}

VARIABLES
    blog,       \* blog[v][w]: the bind entries of w's log as a member of v
    bmlog       \* bmlog[v][m]: ... of m's mirror log as a standby member of v

hvars == <<vars, blog, bmlog>>

\* A final certificate of i exists: any adopter may be shown it.
Droppable(i) == \E u \in Vers : <<i, u>> \in signed /\ Stored(<<i, u>>)

\* What a handover into x carries of the bind entries.
HandedB(x, B) ==
    /\ x \in Vers /\ x >= 1 /\ x - 1 \in Vers
    /\ \/ \E F \in Quorums[x - 1] :
             /\ F \cap Honest \subseteq fr[x - 1]
             /\ \A h \in F \cap Honest : \A i \in blog[x - 1][h] : Droppable(i) \/ i \in B
       \/ \E T \in KQuorums[x - 1] :
             /\ T \cap Honest \subseteq fc[x - 1]
             /\ \A h \in T \cap Honest : \A i \in bmlog[x - 1][h] : Droppable(i) \/ i \in B

NoHistory(i, v) ==
    /\ \A w \in Members[v] \cap Honest : i \notin blog[v][w]
    /\ \A m \in Committee[v] \cap Honest : i \notin bmlog[v][m]

\* The mirror acks a vote needs when its version has a successor committee.
Mirrored(x, i) ==
    Committee[x] # {} => \E T \in KQuorums[x] : \A m \in T \cap Honest : i \in bmlog[x][m]

HSign(i, v) == Sign(i, v) /\ NoHistory(i, v) /\ UNCHANGED <<blog, bmlog>>

HStore(c, w) == (Store(c, w) \/ StoreS(c, w)) /\ UNCHANGED <<blog, bmlog>>

HAdopt(w, x, E, B) ==
    /\ Adopt(w, x, E) /\ HandedB(x, B)
    /\ blog' = [blog EXCEPT ![x][w] = B]
    /\ UNCHANGED bmlog

HStandby(m, x, E, B) ==
    /\ Standby(m, x, E) /\ (x = 0 \/ HandedB(x, B))
    /\ bmlog' = [bmlog EXCEPT ![x][m] = B]
    /\ UNCHANGED blog

HSeal(w, v) == (Freeze(w, v) \/ Fence(w, v)) /\ UNCHANGED <<blog, bmlog>>

HVote(w, x, i) ==
    /\ Vote(w, x, i) /\ Mirrored(x, i)
    /\ blog' = [blog EXCEPT ![x][w] = @ \cup {i}]
    /\ UNCHANGED bmlog

Mirror(m, x, i) ==
    /\ m \in sb[x] /\ m \notin fc[x]
    /\ bmlog' = [bmlog EXCEPT ![x][m] = @ \cup {i}]
    /\ UNCHANGED <<vars, blog>>

HInit ==
    /\ Init
    /\ blog = [v \in Vers |-> [w \in Honest |-> {}]]
    /\ bmlog = [v \in Vers |-> [w \in Honest |-> {}]]

HNext ==
    \/ \E i \in Ids, v \in Vers : HSign(i, v)
    \/ \E c \in Certs, w \in Honest : HStore(c, w)
    \/ \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HAdopt(w, x, E, B)
    \/ \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HStandby(w, x, E, B)
    \/ \E w \in Honest, v \in Vers : HSeal(w, v)
    \/ \E w \in Honest, x \in Vers, i \in Ids : HVote(w, x, i)
    \/ \E m \in Honest, x \in Vers, i \in Ids : Mirror(m, x, i)

HSpec == HInit /\ [][HNext]_hvars

-----------------------------------------------------------------------------
SealedCarried ==
    \A v \in Vers, x \in Vers, i \in Ids : (x > v /\ Sealed(v, i)) =>
        /\ \A w \in Honest : x \in adv[w] => i \in blog[x][w]
        /\ \A m \in sb[x] : i \in bmlog[x][m]

CertifiedNeverSealed ==
    \A c \in signed : Stored(c) => \A x \in Vers : ~Sealed(x, c[1])

-----------------------------------------------------------------------------
(* Why i can no longer be sealed in v, in a form that no step undoes.       *)
CannotVote(h, v, i) ==
    \/ h \in fr[v]
    \/ <<i, v>> \in signed
    \/ \E u \in Vers : <<i, u>> \in log[v][h]
    \/ /\ Committee[v] # {}
       /\ \A T \in KQuorums[v] : \E m \in T \cap Honest : m \in fc[v] /\ i \notin bmlog[v][m]

Dead(v, i) ==
    \A Q \in Quorums[v] : \E h \in Q \cap Honest : <<v, h, i>> \notin votes /\ CannotVote(h, v, i)

Certified(v, i) == \E u \in Vers : u <= v /\ <<i, u>> \in signed /\ Stored(<<i, u>>)

Gone(v, i) == Dead(v, i) \/ Certified(v, i)

BTypeOK ==
    /\ blog \in [Vers -> [Honest -> SUBSET Ids]]
    /\ bmlog \in [Vers -> [Honest -> SUBSET Ids]]

Fresh ==
    \A x \in Vers, w \in Honest :
        /\ x \notin adv[w] => log[x][w] = {} /\ blog[x][w] = {}
        /\ w \notin sb[x] => mlog[x][w] = {} /\ bmlog[x][w] = {}

Logged ==
    \A v \in Vers, w \in Honest, i \in Ids : <<v, w, i>> \in votes => i \in blog[v][w] /\ Mirrored(v, i)

Unlogged ==
    \A i \in Ids, u \in Vers : <<i, u>> \in signed =>
        \A w \in Members[u] \cap Honest : u \in adv[w] /\ i \notin blog[u][w]

Carry ==
    \A v \in Vers, x \in Vers, i \in Ids : x > v =>
        /\ \A w \in Honest : x \in adv[w] => i \in blog[x][w] \/ Gone(v, i)
        /\ \A m \in sb[x] : i \in bmlog[x][m] \/ Gone(v, i)

HInv == Inv /\ BTypeOK /\ Fresh /\ Logged /\ Unlogged /\ Carry

LEMMA Projects == HNext /\ UNCHANGED <<>> => [Next]_vars
<1> SUFFICES ASSUME HNext PROVE [Next]_vars OBVIOUS
<1>1. CASE \E i \in Ids, v \in Vers : HSign(i, v) BY <1>1 DEF HSign, Next
<1>2. CASE \E c \in Certs, w \in Honest : HStore(c, w) BY <1>2 DEF HStore, Next
<1>3. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HAdopt(w, x, E, B)
    BY <1>3 DEF HAdopt, Next
<1>4. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HStandby(w, x, E, B)
    BY <1>4 DEF HStandby, Next
<1>5. CASE \E w \in Honest, v \in Vers : HSeal(w, v) BY <1>5 DEF HSeal, Next
<1>6. CASE \E w \in Honest, x \in Vers, i \in Ids : HVote(w, x, i) BY <1>6 DEF HVote, Next
<1>7. CASE \E m \in Honest, x \in Vers, i \in Ids : Mirror(m, x, i) BY <1>7 DEF Mirror
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF HNext

LEMMA DeadNoSeal ==
    ASSUME NEW v \in Vers, NEW i, Dead(v, i)
    PROVE  ~Sealed(v, i)
BY QuorumHonest DEF Dead, Sealed

LEMMA GoneNoSeal ==
    ASSUME Inv, NEW v \in Vers, NEW i, Gone(v, i)
    PROVE  ~Sealed(v, i)
<1>1. CASE Dead(v, i) BY <1>1, DeadNoSeal
<1>2. CASE Certified(v, i)
    <2>1. PICK u \in Vers : u <= v /\ <<i, u>> \in signed /\ Stored(<<i, u>>) BY <1>2 DEF Certified
    <2>2. ~Broken(<<i, u>>) BY <2>1 DEF Stored, Broken
    <2>3. v >= u BY <2>1, VersType
    <2>. QED BY <2>1, <2>2, <2>3, HeldNoSeal
<1>. QED BY <1>1, <1>2 DEF Gone

\* Nothing that made i dead is ever undone, and no honest vote can undo it either.
LEMMA GoneStable ==
    ASSUME HInv, [HNext]_hvars, NEW v \in Vers, NEW i \in Ids, Gone(v, i)
    PROVE  Gone(v, i)'
<1>t. /\ TypeOK /\ Shape /\ Fresh /\ BTypeOK /\ Inv BY DEF HInv, Inv
<1>n. [Next]_vars /\ Inv'
    <2>1. [Next]_vars
        <3>1. CASE HNext BY <3>1, Projects
        <3>2. CASE UNCHANGED hvars BY <3>2 DEF hvars
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>1, <1>t, NextInv
<1>m. /\ signed \subseteq signed'
      /\ \A y \in Vers : fr[y] \subseteq fr'[y] /\ fc[y] \subseteq fc'[y]
      /\ \A y \in Vers, h \in Honest : log[y][h] \subseteq log'[y][h]
      /\ \A y \in Vers, m \in Honest : mlog[y][m] \subseteq mlog'[y][m] \/ m \notin sb[y]
      /\ \A y \in Vers, m \in Honest : m \in fc[y] => bmlog'[y][m] = bmlog[y][m]
    <2> SUFFICES ASSUME HNext
                 PROVE  /\ signed \subseteq signed'
                        /\ \A y \in Vers : fr[y] \subseteq fr'[y] /\ fc[y] \subseteq fc'[y]
                        /\ \A y \in Vers, h \in Honest : log[y][h] \subseteq log'[y][h]
                        /\ \A y \in Vers, m \in Honest : mlog[y][m] \subseteq mlog'[y][m] \/ m \notin sb[y]
                        /\ \A y \in Vers, m \in Honest : m \in fc[y] => bmlog'[y][m] = bmlog[y][m]
        BY DEF hvars, vars
    <2>1. CASE \E j \in Ids, u \in Vers : HSign(j, u) BY <2>1 DEF HSign, Sign
    <2>2. CASE \E c \in Certs, w \in Honest : HStore(c, w)
        <3>1. PICK c \in Certs, w \in Honest : HStore(c, w) BY <2>2
        <3>0. c[2] \in Vers BY DEF Certs
        <3>2. CASE Store(c, w)
            <4>1. \A y \in Vers, h \in Honest : log[y][h] \subseteq log'[y][h]
                BY <3>2, <3>0, <1>t DEF Store, TypeOK
            <4>. QED BY <4>1, <3>1, <3>2 DEF HStore, Store
        <3>3. CASE StoreS(c, w)
            <4>1. \A y \in Vers, m \in Honest : mlog[y][m] \subseteq mlog'[y][m]
                BY <3>3, <3>0, <1>t DEF StoreS, TypeOK
            <4>. QED BY <4>1, <3>1, <3>3 DEF HStore, StoreS
        <3>. QED BY <3>1, <3>2, <3>3 DEF HStore
    <2>3. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HAdopt(w, x, E, B)
        <3>1. PICK w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HAdopt(w, x, E, B)
            BY <2>3
        <3>2. log[x][w] = {} BY <3>1, <1>t DEF HAdopt, Adopt, Fresh
        <3>3. \A y \in Vers, h \in Honest : log[y][h] \subseteq log'[y][h]
            BY <3>1, <3>2, <1>t DEF HAdopt, Adopt, TypeOK
        <3>. QED BY <3>1, <3>3 DEF HAdopt, Adopt
    <2>4. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HStandby(w, x, E, B)
        <3>1. PICK w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : HStandby(w, x, E, B)
            BY <2>4
        <3>2. w \notin sb[x] BY <3>1 DEF HStandby, Standby
        <3>3. w \notin fc[x] BY <3>2, <1>t DEF Shape
        <3>. QED BY <3>1, <3>2, <3>3, <1>t DEF HStandby, Standby, TypeOK, BTypeOK
    <2>5. CASE \E w \in Honest, u \in Vers : HSeal(w, u)
        BY <2>5, <1>t DEF HSeal, Freeze, Fence, TypeOK
    <2>6. CASE \E w \in Honest, x \in Vers, j \in Ids : HVote(w, x, j) BY <2>6 DEF HVote, Vote
    <2>7. CASE \E m \in Honest, x \in Vers, j \in Ids : Mirror(m, x, j)
        BY <2>7, <1>t DEF Mirror, vars, BTypeOK
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF HNext
<1>1. CASE Certified(v, i)
    <2>1. PICK u \in Vers : u <= v /\ <<i, u>> \in signed /\ Stored(<<i, u>>) BY <1>1 DEF Certified
    <2>2. <<i, u>>[2] = u /\ <<i, u>> \in signed' BY <2>1, <1>m
    <2>3. \A w \in Members[u] \cap Honest : <<i, u>> \in log'[u][w]
        BY <2>1, <2>2, <1>m DEF Stored
    <2>4. \A m \in Committee[u] \cap Honest : <<i, u>> \in mlog'[u][m]
        <3> SUFFICES ASSUME NEW m \in Committee[u] \cap Honest PROVE <<i, u>> \in mlog'[u][m] OBVIOUS
        <3>1. <<i, u>> \in mlog[u][m] BY <2>1, <2>2 DEF Stored
        <3>2. m \in sb[u] BY <3>1, <2>1, <1>t DEF Fresh
        <3>. QED BY <3>1, <3>2, <1>m
    <2>5. Stored(<<i, u>>)' BY <2>2, <2>3, <2>4 DEF Stored
    <2>. QED BY <2>1, <2>2, <2>5 DEF Certified, Gone
<1>2. CASE Dead(v, i)
    <2> SUFFICES Dead(v, i)' BY DEF Gone
    <2> SUFFICES ASSUME NEW Q \in Quorums[v]
                 PROVE  \E h \in Q \cap Honest : <<v, h, i>> \notin votes' /\ CannotVote(h, v, i)'
        BY DEF Dead
    <2>1. PICK h \in Q \cap Honest : <<v, h, i>> \notin votes /\ CannotVote(h, v, i) BY <1>2 DEF Dead
    <2>2. <<v, h, i>> \notin votes'
        <3> SUFFICES ASSUME <<v, h, i>> \in votes' PROVE FALSE OBVIOUS
        <3>1. PICK w \in Honest, x \in Vers, j \in Ids : HVote(w, x, j) /\ <<v, h, i>> = <<x, w, j>>
            <4>1. HNext BY <2>1 DEF hvars, vars
            <4>. QED BY <4>1, <2>1 DEF HNext, HSign, Sign, HStore, Store, StoreS, HAdopt, Adopt, HStandby,
                        Standby, HSeal, Freeze, Fence, HVote, Vote, Mirror, vars
        <3>2. w = h /\ x = v /\ j = i BY <3>1
        <3>3. h \notin fr[v] BY <3>1, <3>2 DEF HVote, Vote
        <3>4. ~Sealed(v, i) BY <1>2, DeadNoSeal
        <3>5. <<i, v>> \notin signed /\ \A u \in Vers : <<i, u>> \notin log[v][h]
            BY <3>1, <3>2, <3>4 DEF HVote, Vote
        <3>6. Mirrored(v, i) BY <3>1, <3>2 DEF HVote
        <3>. QED BY <2>1, <3>3, <3>5, <3>6 DEF CannotVote, Mirrored
    <2>3. CannotVote(h, v, i)'
        <3>1. CASE h \in fr[v] BY <3>1, <1>m DEF CannotVote
        <3>2. CASE <<i, v>> \in signed BY <3>2, <1>m DEF CannotVote
        <3>3. CASE \E u \in Vers : <<i, u>> \in log[v][h] BY <3>3, <1>m DEF CannotVote
        <3>4. CASE /\ Committee[v] # {}
                   /\ \A T \in KQuorums[v] : \E m \in T \cap Honest : m \in fc[v] /\ i \notin bmlog[v][m]
            <4> SUFFICES ASSUME NEW T \in KQuorums[v]
                         PROVE  \E m \in T \cap Honest : m \in fc'[v] /\ i \notin bmlog'[v][m]
                BY <3>4 DEF CannotVote
            <4>1. PICK m \in T \cap Honest : m \in fc[v] /\ i \notin bmlog[v][m] BY <3>4
            <4>. QED BY <4>1, <1>m
        <3>. QED BY <2>1, <3>1, <3>2, <3>3, <3>4 DEF CannotVote
    <2>. QED BY <2>2, <2>3
<1>. QED BY <1>1, <1>2 DEF Gone

-----------------------------------------------------------------------------
LEMMA HInitInv == HInit => HInv
<1> SUFFICES ASSUME HInit PROVE HInv OBVIOUS
<1>1. Inv BY InitInv DEF HInit
<1>2. BTypeOK BY DEF HInit, BTypeOK
<1>3. Fresh BY DEF HInit, Init, Fresh
<1>4. Logged BY DEF HInit, Init, Logged
<1>5. Unlogged BY DEF HInit, Init, Unlogged
<1>6. Carry
    <2> SUFFICES ASSUME NEW v \in Vers, NEW x \in Vers, NEW i \in Ids, x > v
                 PROVE  /\ \A w \in Honest : x \in adv[w] => i \in blog[x][w] \/ Gone(v, i)
                        /\ \A m \in sb[x] : i \in bmlog[x][m] \/ Gone(v, i)
        BY DEF Carry
    <2>1. x # 0 BY VersType
    <2>. QED BY <2>1 DEF HInit, Init
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF HInv

\* What every handover into x keeps: the bind of anything that is not gone at an earlier version.
LEMMA HandoverCarries ==
    ASSUME HInv, NEW x \in Vers, NEW B, HandedB(x, B), NEW v \in Vers, x > v, NEW i \in Ids
    PROVE  i \in B \/ Gone(v, i)
<1>t. /\ TypeOK /\ Shape /\ BTypeOK /\ Logged /\ Unlogged /\ Carry BY DEF HInv, Inv
<1>1. x - 1 \in Vers /\ x >= 1 BY DEF HandedB
<1>n. v \in Nat /\ x \in Nat BY VersType
\* A bind a final certificate may drop is of something gone.
<1>d. Droppable(i) => Gone(v, i)
    <2> SUFFICES ASSUME Droppable(i) PROVE Gone(v, i) OBVIOUS
    <2>1. PICK u \in Vers : <<i, u>> \in signed /\ Stored(<<i, u>>) BY DEF Droppable
    <2>m. u \in Nat BY VersType
    <2>2. CASE u <= v BY <2>1, <2>2 DEF Gone, Certified
    <2>3. CASE ~(u <= v)
        <3>1. u > v BY <2>3, <2>m, <1>n
        <3>2. PICK w \in Members[u] \cap Honest : TRUE BY SomeHonest
        <3>3. u \in adv[w] /\ i \notin blog[u][w] BY <2>1, <3>2, <1>t DEF Unlogged
        <3>. QED BY <3>1, <3>2, <3>3, <1>t DEF Carry
    <2>. QED BY <2>2, <2>3
<1>2. CASE Gone(v, i) BY <1>2
<1>3. CASE ~Gone(v, i)
    <2>1. CASE \E F \in Quorums[x - 1] :
                  /\ F \cap Honest \subseteq fr[x - 1]
                  /\ \A h \in F \cap Honest : \A j \in blog[x - 1][h] : Droppable(j) \/ j \in B
        <3>1. PICK F \in Quorums[x - 1] :
                  /\ F \cap Honest \subseteq fr[x - 1]
                  /\ \A h \in F \cap Honest : \A j \in blog[x - 1][h] : Droppable(j) \/ j \in B
            BY <2>1
        <3>2. \E h \in F \cap Honest : i \in blog[x - 1][h]
            <4>1. CASE v = x - 1
                <5>1. ~Dead(v, i) BY <1>3 DEF Gone
                <5>2. PICK Q \in Quorums[v] :
                          \A h \in Q \cap Honest : <<v, h, i>> \in votes \/ ~CannotVote(h, v, i)
                    BY <5>1 DEF Dead
                <5>3. PICK h \in Q \cap F \cap Honest : TRUE BY <5>2, <3>1, <4>1, QuorumMeet
                <5>4. CannotVote(h, v, i) BY <5>3, <3>1, <4>1 DEF CannotVote
                <5>5. <<v, h, i>> \in votes BY <5>2, <5>3, <5>4
                <5>. QED BY <5>5, <5>3, <4>1, <1>t DEF Logged
            <4>2. CASE v # x - 1
                <5>1. x - 1 > v BY <4>2, <1>n
                <5>2. PICK h \in F : h \in Honest BY <1>1, QuorumHonest
                <5>3. x - 1 \in adv[h] BY <5>2, <3>1, <1>1, <1>t DEF Shape
                <5>. QED BY <5>1, <5>2, <5>3, <1>1, <1>3, <1>t DEF Carry
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <3>1, <3>2, <1>d
    <2>2. CASE \E T \in KQuorums[x - 1] :
                  /\ T \cap Honest \subseteq fc[x - 1]
                  /\ \A h \in T \cap Honest : \A j \in bmlog[x - 1][h] : Droppable(j) \/ j \in B
        <3>1. PICK T \in KQuorums[x - 1] :
                  /\ T \cap Honest \subseteq fc[x - 1]
                  /\ \A h \in T \cap Honest : \A j \in bmlog[x - 1][h] : Droppable(j) \/ j \in B
            BY <2>2
        <3>2. \E m \in T \cap Honest : i \in bmlog[x - 1][m]
            <4>1. CASE v = x - 1
                <5>0. Committee[v] # {} BY <3>1, <4>1, <1>1, KQuorumHonest
                <5>1. ~Dead(v, i) BY <1>3 DEF Gone
                <5>2. PICK Q \in Quorums[v] :
                          \A h \in Q \cap Honest : <<v, h, i>> \in votes \/ ~CannotVote(h, v, i)
                    BY <5>1 DEF Dead
                <5>3. PICK h \in Q \cap Honest : TRUE BY <5>2, QuorumHonest
                <5>4. CASE <<v, h, i>> \in votes
                    <6>1. Mirrored(v, i) BY <5>3, <5>4, <1>t DEF Logged
                    <6>2. PICK S \in KQuorums[v] : \A m \in S \cap Honest : i \in bmlog[v][m]
                        BY <6>1, <5>0 DEF Mirrored
                    <6>3. PICK m \in S \cap T \cap Honest : TRUE BY <3>1, <4>1, KQuorumMeet
                    <6>. QED BY <6>2, <6>3, <4>1
                <5>5. CASE <<v, h, i>> \notin votes
                    <6>1. ~CannotVote(h, v, i) BY <5>2, <5>3, <5>5
                    <6>2. PICK S \in KQuorums[v] :
                              \A m \in S \cap Honest : ~(m \in fc[v] /\ i \notin bmlog[v][m])
                        BY <6>1, <5>0 DEF CannotVote
                    <6>3. PICK m \in S \cap T \cap Honest : TRUE BY <3>1, <4>1, KQuorumMeet
                    <6>. QED BY <6>2, <6>3, <3>1, <4>1
                <5>. QED BY <5>4, <5>5
            <4>2. CASE v # x - 1
                <5>1. x - 1 > v BY <4>2, <1>n
                <5>2. PICK m \in T : m \in Honest BY <1>1, KQuorumHonest
                <5>3. m \in sb[x - 1] BY <5>2, <3>1, <1>1, <1>t DEF Shape
                <5>. QED BY <5>1, <5>2, <5>3, <1>1, <1>3, <1>t DEF Carry
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <3>1, <3>2, <1>d
    <2>. QED BY <2>1, <2>2 DEF HandedB
<1>. QED BY <1>2, <1>3

LEMMA HNextInv == HInv /\ [HNext]_hvars => HInv'
<1> SUFFICES ASSUME HInv, [HNext]_hvars PROVE HInv' OBVIOUS
<1>t. /\ Inv /\ TypeOK /\ Shape /\ BTypeOK /\ Fresh /\ Logged /\ Unlogged /\ Carry BY DEF HInv, Inv
<1>v. [Next]_vars
    <2>1. CASE HNext BY <2>1, Projects
    <2>2. CASE UNCHANGED hvars BY <2>2 DEF hvars
    <2>. QED BY <2>1, <2>2
<1>i. Inv' BY <1>v, <1>t, NextInv
<1>g. \A v \in Vers, i \in Ids : Gone(v, i) => Gone(v, i)' BY GoneStable
<1>u. CASE UNCHANGED hvars
    <2>1. BTypeOK' /\ Fresh' /\ Logged' /\ Unlogged'
        BY <1>u, <1>t DEF hvars, vars, BTypeOK, Fresh, Logged, Unlogged, Mirrored
    <2>2. Carry' BY <1>u, <1>t, <1>g DEF hvars, vars, Carry
    <2>. QED BY <1>i, <2>1, <2>2 DEF HInv
<1>1. ASSUME NEW i \in Ids, NEW v \in Vers, HSign(i, v) PROVE HInv'
    <2>a. UNCHANGED <<adv, fr, sb, fc, log, mlog, votes, blog, bmlog>> BY <1>1 DEF HSign, Sign
    <2>s. signed' = signed \cup {<<i, v>>} BY <1>1 DEF HSign, Sign
    <2>1. BTypeOK' /\ Fresh' /\ Logged'
        BY <2>a, <1>t DEF BTypeOK, Fresh, Logged, Mirrored
    <2>2. Unlogged'
        <3> SUFFICES ASSUME NEW j \in Ids, NEW u \in Vers, <<j, u>> \in signed',
                            NEW w \in Members[u] \cap Honest
                     PROVE  u \in adv[w] /\ j \notin blog[u][w]
            BY <2>a DEF Unlogged
        <3>1. CASE <<j, u>> \in signed BY <3>1, <1>t DEF Unlogged
        <3>2. CASE j = i /\ u = v BY <3>2, <1>1 DEF HSign, Sign, NoHistory
        <3>. QED BY <3>1, <3>2, <2>s
    <2>3. Carry' BY <2>a, <1>t, <1>g DEF Carry
    <2>. QED BY <1>i, <2>1, <2>2, <2>3 DEF HInv
<1>2. ASSUME NEW c \in Certs, NEW w \in Honest, HStore(c, w) PROVE HInv'
    <2>a. UNCHANGED <<signed, adv, fr, sb, fc, votes, blog, bmlog>> BY <1>2 DEF HStore, Store, StoreS
    <2>0. c[2] \in Vers BY DEF Certs
    <2>1. BTypeOK' /\ Logged' /\ Unlogged'
        BY <2>a, <1>t DEF BTypeOK, Logged, Unlogged, Mirrored
    <2>2. Fresh'
        <3>1. CASE Store(c, w) BY <3>1, <2>a, <2>0, <1>t DEF Store, Fresh, TypeOK
        <3>2. CASE StoreS(c, w) BY <3>2, <2>a, <2>0, <1>t DEF StoreS, Fresh, TypeOK
        <3>. QED BY <3>1, <3>2, <1>2 DEF HStore
    <2>3. Carry' BY <2>a, <1>t, <1>g DEF Carry
    <2>. QED BY <1>i, <2>1, <2>2, <2>3 DEF HInv
<1>3. ASSUME NEW w \in Honest, NEW x \in Vers, NEW E \in SUBSET Certs, NEW B \in SUBSET Ids,
             HAdopt(w, x, E, B)
      PROVE  HInv'
    <2>a. UNCHANGED <<signed, fr, sb, fc, mlog, votes, bmlog>> BY <1>3 DEF HAdopt, Adopt
    <2>h. x \notin adv[w] /\ w \in Members[x] BY <1>3 DEF HAdopt, Adopt
    <2>d. \A h \in Honest : adv'[h] = IF h = w THEN adv[h] \cup {x} ELSE adv[h]
        BY <1>3, <1>t DEF HAdopt, Adopt, TypeOK
    <2>l. \A y \in Vers, h \in Honest :
              /\ log'[y][h] = IF y = x /\ h = w THEN E ELSE log[y][h]
              /\ blog'[y][h] = IF y = x /\ h = w THEN B ELSE blog[y][h]
        BY <1>3, <1>t DEF HAdopt, Adopt, TypeOK, BTypeOK
    <2>0. blog[x][w] = {} BY <2>h, <1>t DEF Fresh
    <2>1. BTypeOK' BY <1>3, <1>t DEF HAdopt, BTypeOK
    <2>2. Fresh' BY <2>a, <2>d, <2>l, <1>t DEF Fresh
    <2>3. Logged'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW i \in Ids, <<v, h, i>> \in votes
                     PROVE  i \in blog'[v][h] /\ Mirrored(v, i)'
            BY <2>a DEF Logged
        <3>1. i \in blog[v][h] /\ Mirrored(v, i) BY <1>t DEF Logged
        <3>2. Mirrored(v, i)' BY <3>1, <2>a DEF Mirrored
        <3>. QED BY <3>1, <3>2, <2>0, <2>l
    <2>4. Unlogged'
        <3> SUFFICES ASSUME NEW j \in Ids, NEW u \in Vers, <<j, u>> \in signed,
                            NEW h \in Members[u] \cap Honest
                     PROVE  u \in adv'[h] /\ j \notin blog'[u][h]
            BY <2>a DEF Unlogged
        <3>1. u \in adv[h] /\ j \notin blog[u][h] BY <1>t DEF Unlogged
        <3>2. ~(u = x /\ h = w) BY <3>1, <2>h
        <3>. QED BY <3>1, <3>2, <2>d, <2>l
    <2>5. Carry'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW y \in Vers, NEW i \in Ids, y > v
                     PROVE  /\ \A h \in Honest : y \in adv'[h] => i \in blog'[y][h] \/ Gone(v, i)'
                            /\ \A m \in sb'[y] : i \in bmlog'[y][m] \/ Gone(v, i)'
            BY DEF Carry
        <3>1. \A h \in Honest : y \in adv'[h] => i \in blog'[y][h] \/ Gone(v, i)'
            <4> SUFFICES ASSUME NEW h \in Honest, y \in adv'[h] PROVE i \in blog'[y][h] \/ Gone(v, i)'
                OBVIOUS
            <4>1. CASE y = x /\ h = w
                <5>1. HandedB(x, B) BY <1>3 DEF HAdopt
                <5>2. i \in B \/ Gone(v, i) BY <5>1, <4>1, HandoverCarries
                <5>. QED BY <5>2, <4>1, <2>l, <1>g
            <4>2. CASE ~(y = x /\ h = w)
                <5>1. y \in adv[h] BY <4>2, <2>d
                <5>2. i \in blog[y][h] \/ Gone(v, i) BY <5>1, <1>t DEF Carry
                <5>. QED BY <5>2, <4>2, <2>l, <1>g
            <4>. QED BY <4>1, <4>2
        <3>2. \A m \in sb'[y] : i \in bmlog'[y][m] \/ Gone(v, i)' BY <2>a, <1>t, <1>g DEF Carry
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <1>i, <2>1, <2>2, <2>3, <2>4, <2>5 DEF HInv
<1>4. ASSUME NEW w \in Honest, NEW x \in Vers, NEW E \in SUBSET Certs, NEW B \in SUBSET Ids,
             HStandby(w, x, E, B)
      PROVE  HInv'
    <2>a. UNCHANGED <<signed, adv, fr, fc, log, votes, blog>> BY <1>4 DEF HStandby, Standby
    <2>h. w \notin sb[x] BY <1>4 DEF HStandby, Standby
    <2>s. \A y \in Vers : sb'[y] = IF y = x THEN sb[y] \cup {w} ELSE sb[y]
        BY <1>4, <1>t DEF HStandby, Standby, TypeOK
    <2>l. \A y \in Vers, h \in Honest :
              /\ mlog'[y][h] = IF y = x /\ h = w THEN E ELSE mlog[y][h]
              /\ bmlog'[y][h] = IF y = x /\ h = w THEN B ELSE bmlog[y][h]
        BY <1>4, <1>t DEF HStandby, Standby, TypeOK, BTypeOK
    <2>0. bmlog[x][w] = {} BY <2>h, <1>t DEF Fresh
    <2>1. BTypeOK' BY <1>4, <1>t DEF HStandby, BTypeOK
    <2>2. Fresh' BY <2>a, <2>s, <2>l, <1>t DEF Fresh
    <2>3. Logged'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW i \in Ids, <<v, h, i>> \in votes
                     PROVE  i \in blog[v][h] /\ Mirrored(v, i)'
            BY <2>a DEF Logged
        <3>1. i \in blog[v][h] /\ Mirrored(v, i) BY <1>t DEF Logged
        <3>2. Mirrored(v, i)'
            <4> SUFFICES ASSUME Committee[v] # {} PROVE Mirrored(v, i)' BY DEF Mirrored
            <4>1. PICK T \in KQuorums[v] : \A m \in T \cap Honest : i \in bmlog[v][m]
                BY <3>1 DEF Mirrored
            <4>2. \A m \in T \cap Honest : i \in bmlog'[v][m] BY <4>1, <2>0, <2>l
            <4>. QED BY <4>2 DEF Mirrored
        <3>. QED BY <3>1, <3>2
    <2>4. Unlogged' BY <2>a, <1>t DEF Unlogged
    <2>5. Carry'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW y \in Vers, NEW i \in Ids, y > v
                     PROVE  /\ \A h \in Honest : y \in adv'[h] => i \in blog'[y][h] \/ Gone(v, i)'
                            /\ \A m \in sb'[y] : i \in bmlog'[y][m] \/ Gone(v, i)'
            BY DEF Carry
        <3>1. \A h \in Honest : y \in adv'[h] => i \in blog'[y][h] \/ Gone(v, i)' BY <2>a, <1>t, <1>g DEF Carry
        <3>2. \A m \in sb'[y] : i \in bmlog'[y][m] \/ Gone(v, i)'
            <4> SUFFICES ASSUME NEW m \in sb'[y] PROVE i \in bmlog'[y][m] \/ Gone(v, i)' OBVIOUS
            <4>n. v \in Nat /\ y \in Nat BY VersType
            <4>1. CASE y = x /\ m = w
                <5>0. x # 0 BY <4>1, <4>n
                <5>1. HandedB(x, B) BY <5>0, <1>4 DEF HStandby
                <5>2. i \in B \/ Gone(v, i) BY <5>1, <4>1, HandoverCarries
                <5>. QED BY <5>2, <4>1, <2>l, <1>g
            <4>2. CASE ~(y = x /\ m = w)
                <5>1. m \in sb[y] BY <4>2, <2>s
                <5>2. m \in Honest BY <5>1, <1>t DEF TypeOK
                <5>3. i \in bmlog[y][m] \/ Gone(v, i) BY <5>1, <1>t DEF Carry
                <5>. QED BY <5>2, <5>3, <4>2, <2>l, <1>g
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <1>i, <2>1, <2>2, <2>3, <2>4, <2>5 DEF HInv
<1>5. ASSUME NEW w \in Honest, NEW v \in Vers, HSeal(w, v) PROVE HInv'
    <2>a. UNCHANGED <<signed, adv, sb, log, mlog, votes, blog, bmlog>> BY <1>5 DEF HSeal, Freeze, Fence
    <2>1. BTypeOK' /\ Fresh' /\ Logged' /\ Unlogged'
        BY <2>a, <1>t DEF BTypeOK, Fresh, Logged, Unlogged, Mirrored
    <2>2. Carry' BY <2>a, <1>t, <1>g DEF Carry
    <2>. QED BY <1>i, <2>1, <2>2 DEF HInv
<1>6. ASSUME NEW w \in Honest, NEW x \in Vers, NEW i \in Ids, HVote(w, x, i) PROVE HInv'
    <2>a. UNCHANGED <<signed, adv, fr, sb, fc, log, mlog, bmlog>> BY <1>6 DEF HVote, Vote
    <2>g. w \in Members[x] /\ x \in adv[w] BY <1>6 DEF HVote, Vote
    <2>w. votes' = votes \cup {<<x, w, i>>} BY <1>6 DEF HVote, Vote
    <2>l. \A y \in Vers, h \in Honest :
              blog'[y][h] = IF y = x /\ h = w THEN blog[y][h] \cup {i} ELSE blog[y][h]
        BY <1>6, <1>t DEF HVote, BTypeOK
    <2>1. BTypeOK' BY <1>6, <1>t DEF HVote, BTypeOK
    <2>2. Fresh' BY <2>a, <2>g, <2>l, <1>t DEF Fresh
    <2>3. Logged'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW j \in Ids, <<v, h, j>> \in votes'
                     PROVE  j \in blog'[v][h] /\ Mirrored(v, j)'
            BY DEF Logged
        <3>1. CASE <<v, h, j>> \in votes
            <4>1. j \in blog[v][h] /\ Mirrored(v, j) BY <3>1, <1>t DEF Logged
            <4>2. Mirrored(v, j)' BY <4>1, <2>a DEF Mirrored
            <4>. QED BY <4>1, <4>2, <2>l
        <3>2. CASE v = x /\ h = w /\ j = i
            <4>1. Mirrored(x, i) BY <1>6 DEF HVote
            <4>2. Mirrored(x, i)' BY <4>1, <2>a DEF Mirrored
            <4>. QED BY <4>2, <3>2, <2>l
        <3>. QED BY <3>1, <3>2, <2>w
    <2>4. Unlogged'
        <3> SUFFICES ASSUME NEW j \in Ids, NEW u \in Vers, <<j, u>> \in signed,
                            NEW h \in Members[u] \cap Honest
                     PROVE  u \in adv[h] /\ j \notin blog'[u][h]
            BY <2>a DEF Unlogged
        <3>1. u \in adv[h] /\ j \notin blog[u][h] BY <1>t DEF Unlogged
        <3>2. ASSUME u = x, h = w, j = i PROVE FALSE
            <4>1. \A z \in Honest : <<u, z, j>> \notin votes BY <1>t DEF Inv, Held
            <4>2. ~Sealed(u, j) BY <4>1, SealVoter
            <4>. QED BY <4>2, <3>2, <1>6 DEF HVote, Vote
        <3>. QED BY <3>1, <3>2, <2>l
    <2>5. Carry'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW y \in Vers, NEW j \in Ids, y > v
                     PROVE  /\ \A h \in Honest : y \in adv'[h] => j \in blog'[y][h] \/ Gone(v, j)'
                            /\ \A m \in sb'[y] : j \in bmlog'[y][m] \/ Gone(v, j)'
            BY DEF Carry
        <3>1. \A h \in Honest : y \in adv'[h] => j \in blog'[y][h] \/ Gone(v, j)' BY <2>a, <2>l, <1>t, <1>g DEF Carry
        <3>2. \A m \in sb'[y] : j \in bmlog'[y][m] \/ Gone(v, j)' BY <2>a, <1>t, <1>g DEF Carry
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <1>i, <2>1, <2>2, <2>3, <2>4, <2>5 DEF HInv
<1>7. ASSUME NEW m \in Honest, NEW x \in Vers, NEW i \in Ids, Mirror(m, x, i) PROVE HInv'
    <2>a. UNCHANGED <<signed, adv, fr, sb, fc, log, mlog, votes, blog>> BY <1>7 DEF Mirror, vars
    <2>g. m \in sb[x] BY <1>7 DEF Mirror
    <2>l. \A y \in Vers, h \in Honest :
              bmlog'[y][h] = IF y = x /\ h = m THEN bmlog[y][h] \cup {i} ELSE bmlog[y][h]
        BY <1>7, <1>t DEF Mirror, BTypeOK
    <2>1. BTypeOK' BY <1>7, <1>t DEF Mirror, BTypeOK
    <2>2. Fresh' BY <2>a, <2>g, <2>l, <1>t DEF Fresh
    <2>3. Logged'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW j \in Ids, <<v, h, j>> \in votes
                     PROVE  j \in blog[v][h] /\ Mirrored(v, j)'
            BY <2>a DEF Logged
        <3>1. j \in blog[v][h] /\ Mirrored(v, j) BY <1>t DEF Logged
        <3>2. Mirrored(v, j)'
            <4> SUFFICES ASSUME Committee[v] # {} PROVE Mirrored(v, j)' BY DEF Mirrored
            <4>1. PICK T \in KQuorums[v] : \A k \in T \cap Honest : j \in bmlog[v][k]
                BY <3>1 DEF Mirrored
            <4>2. \A k \in T \cap Honest : j \in bmlog'[v][k] BY <4>1, <2>l
            <4>. QED BY <4>2 DEF Mirrored
        <3>. QED BY <3>1, <3>2
    <2>4. Unlogged' BY <2>a, <1>t DEF Unlogged
    <2>5. Carry'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW y \in Vers, NEW j \in Ids, y > v
                     PROVE  /\ \A h \in Honest : y \in adv'[h] => j \in blog'[y][h] \/ Gone(v, j)'
                            /\ \A k \in sb'[y] : j \in bmlog'[y][k] \/ Gone(v, j)'
            BY DEF Carry
        <3>1. \A h \in Honest : y \in adv'[h] => j \in blog'[y][h] \/ Gone(v, j)' BY <2>a, <1>t, <1>g DEF Carry
        <3>2. \A k \in sb'[y] : j \in bmlog'[y][k] \/ Gone(v, j)'
            <4> SUFFICES ASSUME NEW k \in sb'[y] PROVE j \in bmlog'[y][k] \/ Gone(v, j)' OBVIOUS
            <4>1. k \in sb[y] /\ k \in Honest BY <2>a, <1>t DEF TypeOK
            <4>2. j \in bmlog[y][k] \/ Gone(v, j) BY <4>1, <1>t DEF Carry
            <4>. QED BY <4>1, <4>2, <2>l, <1>g
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <1>i, <2>1, <2>2, <2>3, <2>4, <2>5 DEF HInv
<1>. QED BY <1>u, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF HNext

THEOREM HInvAlways == HSpec => []HInv
BY HInitInv, HNextInv, PTL DEF HSpec

THEOREM SealIsCarried == HSpec => []SealedCarried
<1>1. HInv => SealedCarried
    <2> SUFFICES ASSUME HInv, NEW v \in Vers, NEW x \in Vers, NEW i \in Ids, x > v, Sealed(v, i)
                 PROVE  /\ \A w \in Honest : x \in adv[w] => i \in blog[x][w]
                        /\ \A m \in sb[x] : i \in bmlog[x][m]
        BY DEF SealedCarried
    <2>1. ~Gone(v, i) BY GoneNoSeal DEF HInv
    <2>. QED BY <2>1 DEF HInv, Carry
<1>. QED BY <1>1, HInvAlways, PTL

THEOREM FinalNamesNothingSealed == HSpec => []CertifiedNeverSealed
<1>1. HInv => CertifiedNeverSealed
    <2> SUFFICES ASSUME HInv, NEW c \in signed, Stored(c), NEW x \in Vers, Sealed(x, c[1])
                 PROVE  FALSE
        BY DEF CertifiedNeverSealed
    <2>t. Inv /\ TypeOK /\ Unlogged /\ Carry BY DEF HInv, Inv
    <2>0. c \in Certs /\ c = <<c[1], c[2]>> /\ c[1] \in Ids /\ c[2] \in Vers BY <2>t DEF TypeOK, Certs
    <2>n. x \in Nat /\ c[2] \in Nat BY <2>0, VersType
    <2>1. CASE x >= c[2]
        <3>1. ~Broken(c) BY DEF Stored, Broken
        <3>. QED BY <3>1, <2>1, <2>t, HeldNoSeal
    <2>2. CASE ~(x >= c[2])
        <3>1. c[2] > x BY <2>2, <2>n
        <3>2. PICK w \in Members[c[2]] \cap Honest : TRUE BY <2>0, SomeHonest
        <3>3. c[2] \in adv[w] /\ c[1] \notin blog[c[2]][w] BY <2>0, <3>2, <2>t DEF Unlogged
        <3>4. ~Gone(x, c[1]) BY <2>t, GoneNoSeal
        <3>. QED BY <2>0, <3>1, <3>2, <3>3, <3>4, <2>t DEF Carry
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, HInvAlways, PTL
=============================================================================
