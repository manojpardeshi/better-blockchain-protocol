--------------------------- MODULE SigilCertBlock ---------------------------
(***************************************************************************)
(* A BINDING THAT CAN NEVER BE SEALED MUST STILL BE CARRIED (SPEC 5.8),    *)
(* for every number of versions, members, standby members and transitions  *)
(* (TLAPS).                                                                *)
(*                                                                         *)
(* WHY.  SigilCertHistory.tla proves that a final certificate drops no     *)
(* binding a seal rests on.  That is not enough.  A member that holds u1   *)
(* does not vote t, and that is why a death proof of t (q votes for other  *)
(* transitions) stays true after the handover.  u1 itself may be unsealable *)
(* (a split vote), so SigilCertHistory lets a handover drop it: its Carry  *)
(* keeps only what is not Gone, and a transition no quorum can still vote  *)
(* is Gone.  Under its rule, where ANY final certificate drops, a version  *)
(* that was succeeded before its members adopted could then lose u1 to a   *)
(* certificate of a LATER version, and seal t (MC_lroth.tla).              *)
(*                                                                         *)
(* THE RULE (BHandedB): a handover into x drops a bind only under a final  *)
(* certificate of a version BELOW x.  Two things the code does and         *)
(* SigilCertHistory did not need are added (BStore, BMirror): a member     *)
(* that holds a binding stores no certificate of it as its receipt         *)
(* (witness.receipt, Standby.receipt), and a standby member that holds a   *)
(* certificate of it mirrors it no more (the veto).  As there, an id names *)
(* one authorisation.  Every run of BSpec is a run of HSpec.               *)
(*                                                                         *)
(* PROVED (BlockerCarried): take any set O of transitions such that every  *)
(* handover out of version 0 holds the bind of one of them (Base: as the   *)
(* honest voters at one (sigil, generation) for transitions other than t   *)
(* do, whenever t has a death proof of votes there).  Then every honest    *)
(* member and standby member of every later version holds the bind of one  *)
(* of them.                                                                *)
(* NOT MODELLED, as there: how ADOPT turns a log into a record (that a     *)
(* member holding the bind of another transition at g, or released past g, *)
(* votes no t at g), generations, checkpoints, builds from before the rule. *)
(***************************************************************************)
EXTENDS SigilCertHistory

\* the drop a handover into x may make
DropBelow(x, i) == \E u \in Vers : u < x /\ <<i, u>> \in signed /\ Stored(<<i, u>>)

BHandedB(x, B) ==
    /\ x \in Vers /\ x >= 1 /\ x - 1 \in Vers
    /\ \/ \E F \in Quorums[x - 1] :
             /\ F \cap Honest \subseteq fr[x - 1]
             /\ \A h \in F \cap Honest : \A i \in blog[x - 1][h] : DropBelow(x, i) \/ i \in B
       \/ \E T \in KQuorums[x - 1] :
             /\ T \cap Honest \subseteq fc[x - 1]
             /\ \A h \in T \cap Honest : \A i \in bmlog[x - 1][h] : DropBelow(x, i) \/ i \in B

BStore(c, w) ==
    /\ \/ Store(c, w) /\ c[1] \notin blog[c[2]][w]
       \/ StoreS(c, w) /\ c[1] \notin bmlog[c[2]][w]
    /\ UNCHANGED <<blog, bmlog>>

BAdopt(w, x, E, B) == HAdopt(w, x, E, B) /\ BHandedB(x, B)
BStandby(m, x, E, B) == HStandby(m, x, E, B) /\ (x = 0 \/ BHandedB(x, B))
BMirror(m, x, i) == Mirror(m, x, i) /\ <<i, x>> \notin mlog[x][m]

BNext ==
    \/ \E i \in Ids, v \in Vers : HSign(i, v)
    \/ \E c \in Certs, w \in Honest : BStore(c, w)
    \/ \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BAdopt(w, x, E, B)
    \/ \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BStandby(w, x, E, B)
    \/ \E w \in Honest, v \in Vers : HSeal(w, v)
    \/ \E w \in Honest, x \in Vers, i \in Ids : HVote(w, x, i)
    \/ \E m \in Honest, x \in Vers, i \in Ids : BMirror(m, x, i)

BSpec == HInit /\ [][BNext]_hvars

-----------------------------------------------------------------------------
\* some honest participant of u holds i
HeldAt(u, i) ==
    \/ \E q \in Members[u] \cap Honest : u \in adv[q] /\ i \in blog[u][q]
    \/ \E q \in sb[u] : i \in bmlog[u][q]
\* ... of every version below x, so that no certificate below x can ever be final
Anchored(x, i) == \A u \in Vers : u < x => HeldAt(u, i)

KeptAt(O, x) ==
    /\ \A w \in Honest : x \in adv[w] => \E i \in O : i \in blog[x][w] /\ Anchored(x, i)
    /\ \A m \in sb[x] : \E i \in O : i \in bmlog[x][m] /\ Anchored(x, i)
Kept(O) == \A x \in Vers : x >= 1 => KeptAt(O, x)

\* every handover out of version 0 holds the bind of one of O
Base(O) ==
    /\ \A F \in Quorums[0] :
          F \cap Honest \subseteq fr[0] => \E h \in F \cap Honest : \E i \in O : i \in blog[0][h]
    /\ \A T \in KQuorums[0] :
          T \cap Honest \subseteq fc[0] => \E m \in T \cap Honest : \E i \in O : i \in bmlog[0][m]

\* no participant stores a certificate of what it holds
Excl ==
    \A c \in signed :
        /\ \A q \in Members[c[2]] \cap Honest : c \in log[c[2]][q] => c[1] \notin blog[c[2]][q]
        /\ \A q \in Committee[c[2]] \cap Honest : c \in mlog[c[2]][q] => c[1] \notin bmlog[c[2]][q]
\* a certificate of v was signed by its standby members, who had entered
Stood == \A c \in signed : \A m \in Committee[c[2]] \cap Honest : m \in sb[c[2]]

BInv == HInv /\ Excl /\ Stood

-----------------------------------------------------------------------------
LEMMA Refines == [BNext]_hvars => [HNext]_hvars
<1> SUFFICES ASSUME BNext PROVE HNext OBVIOUS
<1>1. CASE \E c \in Certs, w \in Honest : BStore(c, w) BY <1>1 DEF BStore, HStore, HNext
<1>2. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BAdopt(w, x, E, B)
    BY <1>2 DEF BAdopt, HNext
<1>3. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BStandby(w, x, E, B)
    BY <1>3 DEF BStandby, HNext
<1>4. CASE \E m \in Honest, x \in Vers, i \in Ids : BMirror(m, x, i) BY <1>4 DEF BMirror, HNext
<1>. QED BY <1>1, <1>2, <1>3, <1>4 DEF BNext, HNext

LEMMA Mono ==
    ASSUME HInv, [BNext]_hvars, NEW u \in Vers, NEW i, HeldAt(u, i)
    PROVE  HeldAt(u, i)'
<1>t. /\ TypeOK /\ Shape /\ BTypeOK /\ Fresh BY DEF HInv, Inv
<1> SUFFICES /\ \A h \in Honest : adv[h] \subseteq adv'[h]
             /\ \A y \in Vers : sb[y] \subseteq sb'[y]
             /\ \A y \in Vers, h \in Honest : u \in adv[h] => blog[u][h] \subseteq blog'[u][h]
             /\ \A h \in sb[u] : bmlog[u][h] \subseteq bmlog'[u][h]
    BY <1>t DEF HeldAt, TypeOK
<1>s. \A h \in sb[u] : h \in Honest BY <1>t DEF TypeOK
<1>1. CASE UNCHANGED hvars BY <1>1 DEF hvars, vars
<1>2. CASE \E j \in Ids, v \in Vers : HSign(j, v) BY <1>2 DEF HSign, Sign
<1>3. CASE \E c \in Certs, w \in Honest : BStore(c, w) BY <1>3 DEF BStore, Store, StoreS
<1>4. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BAdopt(w, x, E, B)
    <2>1. PICK w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BAdopt(w, x, E, B)
        BY <1>4
    <2>2. x \notin adv[w] /\ UNCHANGED <<sb, bmlog>> BY <2>1 DEF BAdopt, HAdopt, Adopt
    <2>3. \A h \in Honest : adv[h] \subseteq adv'[h]
        BY <2>1, <1>t DEF BAdopt, HAdopt, Adopt, TypeOK
    <2>4. \A h \in Honest : u \in adv[h] => blog[u][h] \subseteq blog'[u][h]
        BY <2>1, <2>2, <1>t DEF BAdopt, HAdopt, BTypeOK
    <2>. QED BY <2>2, <2>3, <2>4
<1>5. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BStandby(w, x, E, B)
    <2>1. PICK w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BStandby(w, x, E, B)
        BY <1>5
    <2>2. w \notin sb[x] /\ UNCHANGED <<adv, blog>> BY <2>1 DEF BStandby, HStandby, Standby
    <2>3. \A y \in Vers : sb[y] \subseteq sb'[y]
        BY <2>1, <1>t DEF BStandby, HStandby, Standby, TypeOK
    <2>4. \A h \in sb[u] : bmlog[u][h] \subseteq bmlog'[u][h]
        BY <2>1, <2>2, <1>s, <1>t DEF BStandby, HStandby, BTypeOK
    <2>. QED BY <2>2, <2>3, <2>4
<1>6. CASE \E w \in Honest, v \in Vers : HSeal(w, v) BY <1>6 DEF HSeal, Freeze, Fence
<1>7. CASE \E w \in Honest, x \in Vers, j \in Ids : HVote(w, x, j)
    BY <1>7, <1>t DEF HVote, Vote, BTypeOK
<1>8. CASE \E m \in Honest, x \in Vers, j \in Ids : BMirror(m, x, j)
    BY <1>8, <1>s, <1>t DEF BMirror, Mirror, BTypeOK, vars
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF BNext

\* What every handover into x keeps under the rule.
LEMMA BHandover ==
    ASSUME BInv, NEW O, Base(O), Kept(O), NEW x \in Vers, NEW B, BHandedB(x, B)
    PROVE  \E i \in O : i \in B /\ Anchored(x, i)
<1>t. /\ TypeOK /\ Shape /\ BTypeOK /\ Excl BY DEF BInv, HInv, Inv
<1>1. x - 1 \in Vers /\ x >= 1 BY DEF BHandedB
<1>n. x \in Nat /\ x - 1 \in Nat BY <1>1, VersType
\* What is held below x cannot be dropped.
<1>d. ASSUME NEW i, Anchored(x, i) PROVE ~DropBelow(x, i)
    <2> SUFFICES ASSUME NEW u \in Vers, u < x, <<i, u>> \in signed, Stored(<<i, u>>) PROVE FALSE
        BY DEF DropBelow
    <2>c. <<i, u>>[1] = i /\ <<i, u>>[2] = u OBVIOUS
    <2>1. HeldAt(u, i) BY <1>d DEF Anchored
    <2>2. CASE \E q \in Members[u] \cap Honest : u \in adv[q] /\ i \in blog[u][q]
        <3>1. PICK q \in Members[u] \cap Honest : u \in adv[q] /\ i \in blog[u][q] BY <2>2
        <3>2. <<i, u>> \in log[u][q] BY <2>c, <3>1 DEF Stored
        <3>. QED BY <2>c, <3>1, <3>2, <1>t DEF Excl
    <2>3. CASE \E q \in sb[u] : i \in bmlog[u][q]
        <3>1. PICK q \in sb[u] : i \in bmlog[u][q] BY <2>3
        <3>2. q \in Committee[u] \cap Honest BY <3>1, <1>t DEF Shape, TypeOK
        <3>3. <<i, u>> \in mlog[u][q] BY <2>c, <3>2 DEF Stored
        <3>. QED BY <2>c, <3>1, <3>2, <3>3, <1>t DEF Excl
    <2>. QED BY <2>1, <2>2, <2>3 DEF HeldAt
\* Held in x - 1 and anchored there: anchored in x.
<1>a. ASSUME NEW i, x - 1 >= 1, Anchored(x - 1, i), HeldAt(x - 1, i) PROVE Anchored(x, i)
    <2> SUFFICES ASSUME NEW u \in Vers, u < x PROVE HeldAt(u, i) BY DEF Anchored
    <2>1. u \in Nat BY VersType
    <2>2. u = x - 1 \/ u < x - 1 BY <2>1, <1>n
    <2>. QED BY <2>2, <1>a DEF Anchored
<1>z. ASSUME NEW i, x - 1 = 0, HeldAt(0, i) PROVE Anchored(x, i)
    <2> SUFFICES ASSUME NEW u \in Vers, u < x PROVE HeldAt(u, i) BY DEF Anchored
    <2>1. u \in Nat BY VersType
    <2>2. u = 0 BY <2>1, <1>n, <1>z
    <2>. QED BY <2>2, <1>z
<1>2. CASE \E F \in Quorums[x - 1] :
              /\ F \cap Honest \subseteq fr[x - 1]
              /\ \A h \in F \cap Honest : \A i \in blog[x - 1][h] : DropBelow(x, i) \/ i \in B
    <2>1. PICK F \in Quorums[x - 1] :
              /\ F \cap Honest \subseteq fr[x - 1]
              /\ \A h \in F \cap Honest : \A i \in blog[x - 1][h] : DropBelow(x, i) \/ i \in B
        BY <1>2
    <2>2. \E h \in F \cap Honest, i \in O : i \in blog[x - 1][h] /\ Anchored(x, i)
        <3>1. CASE x - 1 = 0
            <4>1. PICK h \in F \cap Honest, i \in O : i \in blog[0][h] BY <3>1, <2>1 DEF Base
            <4>2. h \in Members[0] /\ 0 \in adv[h]
                BY <3>1, <4>1, <2>1, <1>1, <1>t, QuorumHonest DEF Shape
            <4>3. HeldAt(0, i) BY <4>1, <4>2 DEF HeldAt
            <4>. QED BY <3>1, <4>1, <4>3, <1>z
        <3>2. CASE x - 1 # 0
            <4>0. x - 1 >= 1 BY <3>2, <1>n
            <4>1. PICK h \in F : h \in Honest BY <1>1, QuorumHonest
            <4>2. h \in Members[x - 1] /\ x - 1 \in adv[h] BY <4>1, <2>1, <1>1, <1>t DEF Shape
            <4>3. PICK i \in O : i \in blog[x - 1][h] /\ Anchored(x - 1, i)
                BY <4>0, <4>1, <4>2, <1>1 DEF Kept, KeptAt
            <4>4. HeldAt(x - 1, i) BY <4>1, <4>2, <4>3 DEF HeldAt
            <4>. QED BY <4>0, <4>1, <4>3, <4>4, <1>a
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>1, <2>2, <1>d
<1>3. CASE \E T \in KQuorums[x - 1] :
              /\ T \cap Honest \subseteq fc[x - 1]
              /\ \A h \in T \cap Honest : \A i \in bmlog[x - 1][h] : DropBelow(x, i) \/ i \in B
    <2>1. PICK T \in KQuorums[x - 1] :
              /\ T \cap Honest \subseteq fc[x - 1]
              /\ \A h \in T \cap Honest : \A i \in bmlog[x - 1][h] : DropBelow(x, i) \/ i \in B
        BY <1>3
    <2>2. \E m \in T \cap Honest, i \in O : i \in bmlog[x - 1][m] /\ Anchored(x, i)
        <3>1. CASE x - 1 = 0
            <4>1. PICK m \in T \cap Honest, i \in O : i \in bmlog[0][m] BY <3>1, <2>1 DEF Base
            <4>2. m \in sb[0] BY <3>1, <4>1, <2>1, <1>1, <1>t DEF Shape
            <4>3. HeldAt(0, i) BY <4>1, <4>2 DEF HeldAt
            <4>. QED BY <3>1, <4>1, <4>3, <1>z
        <3>2. CASE x - 1 # 0
            <4>0. x - 1 >= 1 BY <3>2, <1>n
            <4>1. PICK m \in T : m \in Honest BY <1>1, KQuorumHonest
            <4>2. m \in sb[x - 1] BY <4>1, <2>1, <1>1, <1>t DEF Shape
            <4>3. PICK i \in O : i \in bmlog[x - 1][m] /\ Anchored(x - 1, i)
                BY <4>0, <4>2, <1>1 DEF Kept, KeptAt
            <4>4. HeldAt(x - 1, i) BY <4>2, <4>3 DEF HeldAt
            <4>. QED BY <4>0, <4>1, <4>3, <4>4, <1>a
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>1, <2>2, <1>d
<1>. QED BY <1>2, <1>3 DEF BHandedB

LEMMA BInitInv == HInit => BInv /\ \A O : Kept(O)
<1> SUFFICES ASSUME HInit PROVE BInv /\ \A O : Kept(O) OBVIOUS
<1>1. HInv BY HInitInv
<1>2. signed = {} BY DEF HInit, Init
<1>3. Excl /\ Stood BY <1>2 DEF Excl, Stood
<1>4. ASSUME NEW O PROVE Kept(O)
    <2> SUFFICES ASSUME NEW x \in Vers, x >= 1 PROVE KeptAt(O, x) BY DEF Kept
    <2>1. x # 0 BY VersType
    <2>2. sb[x] = {} /\ \A w \in Honest : x \notin adv[w] BY <2>1 DEF HInit, Init
    <2>. QED BY <2>2 DEF KeptAt
<1>. QED BY <1>1, <1>3, <1>4 DEF BInv

LEMMA BInvStep == BInv /\ [BNext]_hvars => BInv'
<1> SUFFICES ASSUME BInv, [BNext]_hvars PROVE BInv' OBVIOUS
<1>t. /\ HInv /\ Inv /\ TypeOK /\ Shape /\ BTypeOK /\ Fresh /\ Unlogged /\ Excl /\ Stood
    BY DEF BInv, HInv, Inv
<1>h. HInv' BY <1>t, Refines, HNextInv
<1> SUFFICES Excl' /\ Stood' BY <1>h DEF BInv
<1>c. \A c \in signed : c = <<c[1], c[2]>> /\ c[1] \in Ids /\ c[2] \in Vers BY <1>t DEF TypeOK, Certs
<1>1. CASE UNCHANGED hvars BY <1>1, <1>t DEF hvars, vars, Excl, Stood
<1>2. ASSUME NEW i \in Ids, NEW v \in Vers, HSign(i, v) PROVE Excl' /\ Stood'
    <2>a. UNCHANGED <<sb, log, mlog, blog, bmlog>> /\ signed' = signed \cup {<<i, v>>}
        BY <1>2 DEF HSign, Sign
    <2>1. /\ \A w \in Members[v] \cap Honest : i \notin blog[v][w]
          /\ \A m \in Committee[v] \cap Honest : i \notin bmlog[v][m] /\ m \in sb[v]
        BY <1>2 DEF HSign, Sign, NoHistory
    <2>2. <<i, v>>[1] = i /\ <<i, v>>[2] = v OBVIOUS
    <2>. QED BY <2>a, <2>1, <2>2, <1>t DEF Excl, Stood
<1>3. ASSUME NEW c \in Certs, NEW w \in Honest, BStore(c, w) PROVE Excl' /\ Stood'
    <2>a. UNCHANGED <<signed, sb, blog, bmlog>> BY <1>3 DEF BStore, Store, StoreS
    <2>0. c[2] \in Vers BY DEF Certs
    <2>s. Stood' BY <2>a, <1>t DEF Stood
    <2>1. CASE Store(c, w) /\ c[1] \notin blog[c[2]][w]
        <3>1. /\ UNCHANGED mlog
              /\ \A y \in Vers, h \in Honest :
                    log'[y][h] = IF y = c[2] /\ h = w THEN log[y][h] \cup {c} ELSE log[y][h]
            BY <2>1, <2>0, <1>t DEF Store, TypeOK
        <3>. QED BY <2>1, <2>s, <2>a, <3>1, <1>t, <1>c DEF Excl
    <2>2. CASE StoreS(c, w) /\ c[1] \notin bmlog[c[2]][w]
        <3>1. /\ UNCHANGED log
              /\ \A y \in Vers, h \in Honest :
                    mlog'[y][h] = IF y = c[2] /\ h = w THEN mlog[y][h] \cup {c} ELSE mlog[y][h]
            BY <2>2, <2>0, <1>t DEF StoreS, TypeOK
        <3>. QED BY <2>2, <2>s, <2>a, <3>1, <1>t, <1>c DEF Excl
    <2>. QED BY <2>1, <2>2, <1>3 DEF BStore
<1>4. ASSUME NEW w \in Honest, NEW x \in Vers, NEW E \in SUBSET Certs, NEW B \in SUBSET Ids,
             BAdopt(w, x, E, B)
      PROVE  Excl' /\ Stood'
    <2>a. UNCHANGED <<signed, sb, mlog, bmlog>> BY <1>4 DEF BAdopt, HAdopt, Adopt
    <2>h. x \notin adv[w] /\ w \in Members[x] BY <1>4 DEF BAdopt, HAdopt, Adopt
    <2>l. \A y \in Vers, h \in Honest :
              /\ log'[y][h] = IF y = x /\ h = w THEN E ELSE log[y][h]
              /\ blog'[y][h] = IF y = x /\ h = w THEN B ELSE blog[y][h]
        BY <1>4, <1>t DEF BAdopt, HAdopt, Adopt, TypeOK, BTypeOK
    <2>n. \A c \in signed : ~(c[2] = x)
        <3> SUFFICES ASSUME NEW c \in signed, c[2] = x PROVE FALSE OBVIOUS
        <3>1. <<c[1], x>> \in signed /\ c[1] \in Ids BY <1>c
        <3>. QED BY <3>1, <2>h, <1>t DEF Unlogged
    <2>1. Excl' BY <2>a, <2>l, <2>n, <1>t, <1>c DEF Excl
    <2>2. Stood' BY <2>a, <1>t DEF Stood
    <2>. QED BY <2>1, <2>2
<1>5. ASSUME NEW w \in Honest, NEW x \in Vers, NEW E \in SUBSET Certs, NEW B \in SUBSET Ids,
             BStandby(w, x, E, B)
      PROVE  Excl' /\ Stood'
    <2>a. UNCHANGED <<signed, log, blog>> BY <1>5 DEF BStandby, HStandby, Standby
    <2>h. w \notin sb[x] /\ w \in Committee[x] BY <1>5 DEF BStandby, HStandby, Standby
    <2>l. \A y \in Vers, h \in Honest :
              /\ mlog'[y][h] = IF y = x /\ h = w THEN E ELSE mlog[y][h]
              /\ bmlog'[y][h] = IF y = x /\ h = w THEN B ELSE bmlog[y][h]
        BY <1>5, <1>t DEF BStandby, HStandby, Standby, TypeOK, BTypeOK
    <2>s. \A y \in Vers : sb[y] \subseteq sb'[y] BY <1>5, <1>t DEF BStandby, HStandby, Standby, TypeOK
    <2>n. \A c \in signed : ~(c[2] = x) BY <2>h, <1>t DEF Stood
    <2>1. Excl' BY <2>a, <2>l, <2>n, <1>t, <1>c DEF Excl
    <2>2. Stood' BY <2>a, <2>s, <1>t, <1>c DEF Stood
    <2>. QED BY <2>1, <2>2
<1>6. ASSUME NEW w \in Honest, NEW v \in Vers, HSeal(w, v) PROVE Excl' /\ Stood'
    <2>a. UNCHANGED <<signed, sb, log, mlog, blog, bmlog>> BY <1>6 DEF HSeal, Freeze, Fence
    <2>. QED BY <2>a, <1>t DEF Excl, Stood
<1>7. ASSUME NEW w \in Honest, NEW x \in Vers, NEW i \in Ids, HVote(w, x, i) PROVE Excl' /\ Stood'
    <2>a. UNCHANGED <<signed, sb, log, mlog, bmlog>> BY <1>7 DEF HVote, Vote
    <2>l. \A y \in Vers, h \in Honest :
              blog'[y][h] = IF y = x /\ h = w THEN blog[y][h] \cup {i} ELSE blog[y][h]
        BY <1>7, <1>t DEF HVote, BTypeOK
    <2>n. <<i, x>> \in signed => <<i, x>> \notin log[x][w]
        <3> SUFFICES ASSUME <<i, x>> \in signed, <<i, x>> \in log[x][w] PROVE FALSE OBVIOUS
        <3>c. <<i, x>>[1] = i /\ <<i, x>>[2] = x OBVIOUS
        <3>1. \A z \in Honest : <<x, z, i>> \notin votes BY <3>c, <1>t DEF Inv, Held
        <3>2. ~Sealed(x, i) BY <3>1, SealVoter
        <3>. QED BY <3>2, <1>7 DEF HVote, Vote
    <2>1. Excl'
        <3> SUFFICES ASSUME NEW c \in signed
                     PROVE  /\ \A q \in Members[c[2]] \cap Honest :
                                  c \in log[c[2]][q] => c[1] \notin blog'[c[2]][q]
                            /\ \A q \in Committee[c[2]] \cap Honest :
                                  c \in mlog[c[2]][q] => c[1] \notin bmlog[c[2]][q]
            BY <2>a DEF Excl
        <3>1. \A q \in Members[c[2]] \cap Honest : c \in log[c[2]][q] => c[1] \notin blog'[c[2]][q]
            <4> SUFFICES ASSUME NEW q \in Members[c[2]] \cap Honest, c \in log[c[2]][q],
                                c[1] \in blog'[c[2]][q]
                         PROVE  FALSE
                OBVIOUS
            <4>1. c[1] \notin blog[c[2]][q] BY <1>t DEF Excl
            <4>2. c[2] = x /\ q = w /\ c[1] = i BY <4>1, <2>l, <1>c
            <4>3. c = <<i, x>> BY <4>2, <1>c
            <4>. QED BY <4>2, <4>3, <2>n
        <3>2. \A q \in Committee[c[2]] \cap Honest : c \in mlog[c[2]][q] => c[1] \notin bmlog[c[2]][q]
            BY <1>t DEF Excl
        <3>. QED BY <3>1, <3>2
    <2>2. Stood' BY <2>a, <1>t DEF Stood
    <2>. QED BY <2>1, <2>2
<1>8. ASSUME NEW m \in Honest, NEW x \in Vers, NEW i \in Ids, BMirror(m, x, i) PROVE Excl' /\ Stood'
    <2>a. UNCHANGED <<signed, sb, log, mlog, blog>> BY <1>8 DEF BMirror, Mirror, vars
    <2>l. \A y \in Vers, h \in Honest :
              bmlog'[y][h] = IF y = x /\ h = m THEN bmlog[y][h] \cup {i} ELSE bmlog[y][h]
        BY <1>8, <1>t DEF BMirror, Mirror, BTypeOK
    <2>n. <<i, x>> \notin mlog[x][m] BY <1>8 DEF BMirror
    <2>1. Excl'
        <3> SUFFICES ASSUME NEW c \in signed
                     PROVE  /\ \A q \in Members[c[2]] \cap Honest :
                                  c \in log[c[2]][q] => c[1] \notin blog[c[2]][q]
                            /\ \A q \in Committee[c[2]] \cap Honest :
                                  c \in mlog[c[2]][q] => c[1] \notin bmlog'[c[2]][q]
            BY <2>a DEF Excl
        <3>1. \A q \in Committee[c[2]] \cap Honest : c \in mlog[c[2]][q] => c[1] \notin bmlog'[c[2]][q]
            <4> SUFFICES ASSUME NEW q \in Committee[c[2]] \cap Honest, c \in mlog[c[2]][q],
                                c[1] \in bmlog'[c[2]][q]
                         PROVE  FALSE
                OBVIOUS
            <4>1. c[1] \notin bmlog[c[2]][q] BY <1>t DEF Excl
            <4>2. c[2] = x /\ q = m /\ c[1] = i BY <4>1, <2>l, <1>c
            <4>3. c = <<i, x>> BY <4>2, <1>c
            <4>. QED BY <4>2, <4>3, <2>n
        <3>2. \A q \in Members[c[2]] \cap Honest : c \in log[c[2]][q] => c[1] \notin blog[c[2]][q]
            BY <1>t DEF Excl
        <3>. QED BY <3>1, <3>2
    <2>2. Stood' BY <2>a, <1>t DEF Stood
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF BNext

LEMMA KeptStep ==
    ASSUME BInv, NEW O, Base(O), Kept(O), [BNext]_hvars
    PROVE  Kept(O)'
<1>t. /\ HInv /\ TypeOK /\ Shape /\ BTypeOK /\ Fresh BY DEF BInv, HInv, Inv
<1>m. \A u \in Vers, i \in O : HeldAt(u, i) => HeldAt(u, i)' BY <1>t, Mono
<1>a. \A y \in Vers, i \in O : Anchored(y, i) => Anchored(y, i)' BY <1>m DEF Anchored
<1> SUFFICES ASSUME NEW y \in Vers, y >= 1 PROVE KeptAt(O, y)' BY DEF Kept
<1>k. KeptAt(O, y) BY DEF Kept
\* whoever takes part already keeps what it holds
<1>o. ASSUME NEW h \in Honest, y \in adv[h], blog[y][h] \subseteq blog'[y][h]
      PROVE  \E i \in O : i \in blog'[y][h] /\ Anchored(y, i)'
    BY <1>o, <1>k, <1>a DEF KeptAt
<1>s. ASSUME NEW q \in sb[y], bmlog[y][q] \subseteq bmlog'[y][q]
      PROVE  \E i \in O : i \in bmlog'[y][q] /\ Anchored(y, i)'
    BY <1>s, <1>k, <1>a DEF KeptAt
<1>h. \A q \in sb[y] : q \in Honest BY <1>t DEF TypeOK
\* steps that add no participant
<1>q. ASSUME UNCHANGED <<adv, sb>>,
             \A h \in Honest : blog[y][h] \subseteq blog'[y][h],
             \A h \in Honest : bmlog[y][h] \subseteq bmlog'[y][h]
      PROVE  KeptAt(O, y)'
    BY <1>q, <1>o, <1>s, <1>h DEF KeptAt
<1>1. CASE UNCHANGED hvars BY <1>1, <1>q DEF hvars, vars
<1>2. CASE \E j \in Ids, v \in Vers : HSign(j, v) BY <1>2, <1>q DEF HSign, Sign
<1>3. CASE \E c \in Certs, w \in Honest : BStore(c, w) BY <1>3, <1>q DEF BStore, Store, StoreS
<1>6. CASE \E w \in Honest, v \in Vers : HSeal(w, v) BY <1>6, <1>q DEF HSeal, Freeze, Fence
<1>7. CASE \E w \in Honest, x \in Vers, j \in Ids : HVote(w, x, j)
    <2>1. /\ UNCHANGED <<adv, sb, bmlog>>
          /\ \A h \in Honest : blog[y][h] \subseteq blog'[y][h]
        BY <1>7, <1>t DEF HVote, Vote, BTypeOK
    <2>. QED BY <2>1, <1>q
<1>8. CASE \E m \in Honest, x \in Vers, j \in Ids : BMirror(m, x, j)
    <2>1. /\ UNCHANGED <<adv, sb, blog>>
          /\ \A h \in Honest : bmlog[y][h] \subseteq bmlog'[y][h]
        BY <1>8, <1>t DEF BMirror, Mirror, BTypeOK, vars
    <2>. QED BY <2>1, <1>q
<1>4. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BAdopt(w, x, E, B)
    <2>1. PICK w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BAdopt(w, x, E, B)
        BY <1>4
    <2>2. x \notin adv[w] /\ UNCHANGED <<sb, bmlog>> BY <2>1 DEF BAdopt, HAdopt, Adopt
    <2>d. \A h \in Honest : adv'[h] = IF h = w THEN adv[h] \cup {x} ELSE adv[h]
        BY <2>1, <1>t DEF BAdopt, HAdopt, Adopt, TypeOK
    <2>l. \A h \in Honest : blog'[y][h] = IF y = x /\ h = w THEN B ELSE blog[y][h]
        BY <2>1, <1>t DEF BAdopt, HAdopt, BTypeOK
    <2>3. \A h \in Honest : y \in adv'[h] => \E i \in O : i \in blog'[y][h] /\ Anchored(y, i)'
        <3> SUFFICES ASSUME NEW h \in Honest, y \in adv'[h]
                     PROVE  \E i \in O : i \in blog'[y][h] /\ Anchored(y, i)'
            OBVIOUS
        <3>1. CASE y = x /\ h = w
            <4>1. BHandedB(x, B) BY <2>1 DEF BAdopt
            <4>2. \E i \in O : i \in B /\ Anchored(x, i) BY <4>1, BHandover
            <4>. QED BY <4>2, <3>1, <2>l, <1>a
        <3>2. CASE ~(y = x /\ h = w)
            <4>1. y \in adv[h] BY <3>2, <2>d
            <4>2. blog'[y][h] = blog[y][h] BY <3>2, <2>l
            <4>. QED BY <4>1, <4>2, <1>o
        <3>. QED BY <3>1, <3>2
    <2>4. \A q \in sb'[y] : \E i \in O : i \in bmlog'[y][q] /\ Anchored(y, i)' BY <2>2, <1>s
    <2>. QED BY <2>3, <2>4 DEF KeptAt
<1>5. CASE \E w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BStandby(w, x, E, B)
    <2>1. PICK w \in Honest, x \in Vers, E \in SUBSET Certs, B \in SUBSET Ids : BStandby(w, x, E, B)
        BY <1>5
    <2>2. w \notin sb[x] /\ UNCHANGED <<adv, blog>> BY <2>1 DEF BStandby, HStandby, Standby
    <2>s. sb'[y] = IF y = x THEN sb[y] \cup {w} ELSE sb[y]
        BY <2>1, <1>t DEF BStandby, HStandby, Standby, TypeOK
    <2>l. \A h \in Honest : bmlog'[y][h] = IF y = x /\ h = w THEN B ELSE bmlog[y][h]
        BY <2>1, <1>t DEF BStandby, HStandby, BTypeOK
    <2>3. \A h \in Honest : y \in adv'[h] => \E i \in O : i \in blog'[y][h] /\ Anchored(y, i)'
        BY <2>2, <1>o
    <2>4. \A q \in sb'[y] : \E i \in O : i \in bmlog'[y][q] /\ Anchored(y, i)'
        <3> SUFFICES ASSUME NEW q \in sb'[y] PROVE \E i \in O : i \in bmlog'[y][q] /\ Anchored(y, i)'
            OBVIOUS
        <3>n. y \in Nat BY VersType
        <3>1. CASE y = x /\ q = w
            <4>0. x # 0 BY <3>1, <3>n
            <4>1. BHandedB(x, B) BY <4>0, <2>1 DEF BStandby
            <4>2. \E i \in O : i \in B /\ Anchored(x, i) BY <4>1, BHandover
            <4>. QED BY <4>2, <3>1, <2>l, <1>a
        <3>2. CASE ~(y = x /\ q = w)
            <4>1. q \in sb[y] BY <3>2, <2>s
            <4>2. q \in Honest BY <4>1, <1>h
            <4>3. bmlog'[y][q] = bmlog[y][q] BY <3>2, <4>2, <2>l
            <4>. QED BY <4>1, <4>3, <1>s
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <2>3, <2>4 DEF KeptAt
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF BNext

THEOREM BInvAlways == BSpec => []BInv
<1>1. HInit => BInv BY BInitInv
<1>. QED BY <1>1, BInvStep, PTL DEF BSpec

THEOREM BlockerCarried ==
    ASSUME NEW O
    PROVE  BSpec /\ []Base(O) => []Kept(O)
<1>1. HInit => Kept(O) BY BInitInv
<1>2. Kept(O) /\ BInv /\ Base(O) /\ [BNext]_hvars => Kept(O)' BY KeptStep
<1>. QED BY <1>1, <1>2, BInvAlways, PTL DEF BSpec
=============================================================================
