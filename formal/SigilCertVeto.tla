--------------------------- MODULE SigilCertVeto ----------------------------
(***************************************************************************)
(* THE VETO OF RELEASE CERTIFICATES (SPEC 5.8), for every number of         *)
(* versions, members, standby members and transitions (TLAPS).             *)
(*                                                                         *)
(*   A certificate that every honest member and every honest standby member *)
(*   of its version v stored while it could still hand it over is never     *)
(*   followed by a seal of what it names, in v or any later version.        *)
(*                                                                         *)
(* A final certificate (the storage receipts of every signer) attests      *)
(* exactly that premise, so dropping the bind entries it names, the DROP    *)
(* rule, drops nothing that any such seal could rest on.  (A seal in a      *)
(* version BEFORE v would have been inherited by the members of v, who then *)
(* could not have signed; that is the inheritance theorem of the base       *)
(* proof, not this module.)                                                 *)
(*                                                                         *)
(* THE ABSTRACTION is deliberately coarse, and everything it leaves out is  *)
(* adversarial: WHAT an adopter does with bind entries is not modelled at   *)
(* all (a member may vote any transition the two guards below allow), a     *)
(* storage may be partial, late or never happen, a key may serve any number *)
(* of versions at once, and faulty members add any signed certificate to    *)
(* any handover.  The only things an honest participant does:               *)
(*   Sign    a certificate of v: every honest member serves v unfrozen and  *)
(*           has no vote for it there, every honest standby stands by       *)
(*           unfenced (CertNoMemberHolds, CertNoStandbyHolds);              *)
(*   Vote    never, without a seal, for what it signed UNHELD for in this   *)
(*           version (the authorisation had expired and it held nothing:    *)
(*           SPEC 5.1 step 4), nor for what a certificate IN ITS LOG names  *)
(*           (the veto);                                                    *)
(*   Join    (ADOPT, STANDBY) carry every certificate of the handover.      *)
(* Signatures are unforgeable.                                              *)
(***************************************************************************)
EXTENDS Naturals, TLAPS

CONSTANTS Honest, Byz, Vers, Members, Quorums, Committee, KQuorums, Ids

Witnesses == Honest \cup Byz
Certs == Ids \X Vers          \* <<i, v>>: a certificate of version v naming i = (sigil, gen, tid)

ASSUME VersType == Vers \subseteq Nat
ASSUME MembersType == Members \in [Vers -> SUBSET Witnesses]
ASSUME CommitteeType == Committee \in [Vers -> SUBSET Witnesses]
\* The fault bound, as used here: a quorum of a version, and of its committee, is a subset of it with an
\* honest key (SigilSuccProofs.tla QuorumHasHonest and KQuorumHasHonest derive this from at most
\* f = (n - 1) \div 3 faulty keys and a quorum of n - f).
ASSUME QuorumHonest ==
    \A v \in Vers : \A Q \in Quorums[v] : Q \subseteq Members[v] /\ Q \cap Honest # {}
ASSUME KQuorumHonest ==
    \A v \in Vers : \A T \in KQuorums[v] : T \subseteq Committee[v] /\ T \cap Honest # {}

VARIABLES
    signed,     \* the certificates that were signed
    adv,        \* adv[w]: the versions honest member w has served
    fr,         \* fr[v]: the honest members that froze in v
    sb,         \* sb[v]: the honest standby members that entered standby for v
    fc,         \* fc[v]: the honest standby members that fenced in v
    log,        \* log[v][w]: the certificates in w's log as a member of v
    mlog,       \* mlog[v][m]: ... in m's mirror log as a standby member of v
    votes       \* <<v, w, i>>: the honest votes

vars == <<signed, adv, fr, sb, fc, log, mlog, votes>>

Sealed(x, i) == \E Q \in Quorums[x] : \A w \in Q \cap Honest : <<x, w, i>> \in votes

Init ==
    /\ signed = {} /\ votes = {}
    /\ adv = [w \in Honest |-> IF 0 \in Vers /\ w \in Members[0] THEN {0} ELSE {}]
    /\ fr = [v \in Vers |-> {}] /\ sb = [v \in Vers |-> {}] /\ fc = [v \in Vers |-> {}]
    /\ log = [v \in Vers |-> [w \in Honest |-> {}]]
    /\ mlog = [v \in Vers |-> [w \in Honest |-> {}]]

\* UNHELD from every member and every standby member.
Sign(i, v) ==
    /\ \A w \in Members[v] \cap Honest : v \in adv[w] /\ w \notin fr[v] /\ <<v, w, i>> \notin votes
    /\ \A m \in Committee[v] \cap Honest : m \in sb[v] /\ m \notin fc[v]
    /\ signed' = signed \cup {<<i, v>>}
    /\ UNCHANGED <<adv, fr, sb, fc, log, mlog, votes>>

\* EXPIRE at one member, or one standby member, of the certificate's version.
Store(c, w) ==
    /\ c \in signed /\ w \in Members[c[2]] /\ c[2] \in adv[w] /\ w \notin fr[c[2]]
    /\ log' = [log EXCEPT ![c[2]][w] = @ \cup {c}]
    /\ UNCHANGED <<signed, adv, fr, sb, fc, mlog, votes>>
StoreS(c, m) ==
    /\ c \in signed /\ m \in Committee[c[2]] /\ m \in sb[c[2]] /\ m \notin fc[c[2]]
    /\ mlog' = [mlog EXCEPT ![c[2]][m] = @ \cup {c}]
    /\ UNCHANGED <<signed, adv, fr, sb, fc, log, votes>>

\* What a handover into x carries: the honest logs of a frozen quorum, or of a fenced committee quorum,
\* of x - 1, and any signed certificate at all that faulty members add.
Handed(x, E) ==
    /\ x \in Vers /\ x >= 1 /\ x - 1 \in Vers
    /\ \/ \E F \in Quorums[x - 1] :
             /\ F \cap Honest \subseteq fr[x - 1]
             /\ \A h \in F \cap Honest : log[x - 1][h] \subseteq E
       \/ \E T \in KQuorums[x - 1] :
             /\ T \cap Honest \subseteq fc[x - 1]
             /\ \A h \in T \cap Honest : mlog[x - 1][h] \subseteq E

Adopt(w, x, E) ==
    /\ Handed(x, E) /\ E \subseteq Certs
    /\ w \in Members[x] /\ x \notin adv[w]
    /\ adv' = [adv EXCEPT ![w] = @ \cup {x}]
    /\ log' = [log EXCEPT ![x][w] = E]
    /\ UNCHANGED <<signed, fr, sb, fc, mlog, votes>>

Standby(m, x, E) ==
    /\ \/ Handed(x, E)
       \/ x = 0 /\ x \in Vers
    /\ E \subseteq Certs
    /\ m \in Committee[x] /\ m \notin sb[x]
    /\ sb' = [sb EXCEPT ![x] = @ \cup {m}]
    /\ mlog' = [mlog EXCEPT ![x][m] = E]
    /\ UNCHANGED <<signed, adv, fr, fc, log, votes>>

Freeze(w, v) ==
    /\ w \in Members[v] /\ v \in adv[w]
    /\ fr' = [fr EXCEPT ![v] = @ \cup {w}]
    /\ UNCHANGED <<signed, adv, sb, fc, log, mlog, votes>>

Fence(m, v) ==
    /\ m \in sb[v]
    /\ fc' = [fc EXCEPT ![v] = @ \cup {m}]
    /\ UNCHANGED <<signed, adv, fr, sb, log, mlog, votes>>

Vote(w, x, i) ==
    /\ w \in Members[x] /\ x \in adv[w] /\ w \notin fr[x]
    /\ \/ Sealed(x, i)
       \/ <<i, x>> \notin signed /\ \A v \in Vers : <<i, v>> \notin log[x][w]
    /\ votes' = votes \cup {<<x, w, i>>}
    /\ UNCHANGED <<signed, adv, fr, sb, fc, log, mlog>>

Next ==
    \/ \E i \in Ids, v \in Vers : Sign(i, v)
    \/ \E c \in Certs, w \in Honest : Store(c, w) \/ StoreS(c, w)
    \/ \E w \in Honest, x \in Vers, E \in SUBSET Certs : Adopt(w, x, E) \/ Standby(w, x, E)
    \/ \E w \in Honest, v \in Vers : Freeze(w, v) \/ Fence(w, v)
    \/ \E w \in Honest, x \in Vers, i \in Ids : Vote(w, x, i)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
\* Every honest member and standby member of the certificate's version holds it (what the storage
\* receipts of a final certificate attest).
Stored(c) ==
    /\ \A w \in Members[c[2]] \cap Honest : c \in log[c[2]][w]
    /\ \A m \in Committee[c[2]] \cap Honest : c \in mlog[c[2]][m]

NeverSealed ==
    \A c \in signed : Stored(c) => \A x \in Vers : x >= c[2] => ~Sealed(x, c[1])

-----------------------------------------------------------------------------
TypeOK ==
    /\ signed \subseteq Certs
    /\ adv \in [Honest -> SUBSET Vers]
    /\ fr \in [Vers -> SUBSET Honest] /\ sb \in [Vers -> SUBSET Honest] /\ fc \in [Vers -> SUBSET Honest]
    /\ log \in [Vers -> [Honest -> SUBSET Certs]]
    /\ mlog \in [Vers -> [Honest -> SUBSET Certs]]

Shape ==
    /\ \A v \in Vers : \A w \in fr[v] : v \in adv[w] /\ w \in Members[v]
    /\ \A v \in Vers : \A m \in fc[v] : m \in sb[v]
    /\ \A v \in Vers : \A m \in sb[v] : m \in Committee[v]
    /\ \A v \in Vers, w \in Honest, i \in Ids : <<v, w, i>> \in votes => v \in adv[w] /\ w \in Members[v]

\* Nothing above v exists until v was handed over.
Left(v) == fr[v] # {} \/ fc[v] # {}
Chain ==
    \A v \in Vers, x \in Vers : x > v =>
        /\ \A w \in Honest : x \in adv[w] => Left(v)
        /\ sb[x] # {} => Left(v)

\* Some honest participant of v can no longer get the certificate into its handover.
Broken(c) ==
    \/ \E h \in Members[c[2]] \cap Honest : h \in fr[c[2]] /\ c \notin log[c[2]][h]
    \/ \E m \in Committee[c[2]] \cap Honest : m \in fc[c[2]] /\ c \notin mlog[c[2]][m]

Held(c) ==
    /\ \A w \in Honest : <<c[2], w, c[1]>> \notin votes
    /\ \/ Broken(c)
       \/ \A x \in Vers : x > c[2] =>
             /\ \A w \in Honest : x \in adv[w] => c \in log[x][w]
             /\ \A m \in sb[x] : c \in mlog[x][m]
             /\ \A w \in Honest : <<x, w, c[1]>> \notin votes

Inv == TypeOK /\ Shape /\ Chain /\ \A c \in signed : Held(c)

LEMMA InitInv == Init => Inv
<1> SUFFICES ASSUME Init PROVE Inv OBVIOUS
<1>1. TypeOK BY DEF Init, TypeOK
<1>2. Shape BY DEF Init, Shape
<1>3. Chain
    <2> SUFFICES ASSUME NEW v \in Vers, NEW x \in Vers, x > v, NEW w \in Honest, x \in adv[w]
                 PROVE  Left(v)
        BY DEF Init, Chain
    <2>1. x = 0 BY DEF Init
    <2>. QED BY <2>1, VersType
<1>. QED BY <1>1, <1>2, <1>3 DEF Inv, Init

\* A seal has an honest voter.
LEMMA SealVoter ==
    ASSUME NEW x \in Vers, NEW i, Sealed(x, i)
    PROVE  \E w \in Honest : <<x, w, i>> \in votes
BY QuorumHonest DEF Sealed

LEMMA HeldNoSeal ==
    ASSUME Inv, NEW c \in signed, NEW x \in Vers, x >= c[2], x = c[2] \/ ~Broken(c)
    PROVE  ~Sealed(x, c[1])
<1>1. c \in Certs BY DEF Inv, TypeOK
<1>2. c[2] \in Vers /\ c[2] \in Nat /\ x \in Nat BY <1>1, VersType DEF Certs
<1>3. \A w \in Honest : <<x, w, c[1]>> \notin votes
    <2>1. CASE x = c[2] BY <2>1 DEF Inv, Held
    <2>2. CASE x # c[2]
        <3>1. x > c[2] BY <2>2, <1>2
        <3>. QED BY <3>1, <2>2 DEF Inv, Held
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>3, SealVoter

\* What a handover into x > c[2] carries, when c is not broken.
LEMMA Carried ==
    ASSUME Inv, NEW c \in signed, ~Broken(c), NEW x \in Vers, x > c[2], NEW E, Handed(x, E)
    PROVE  c \in E /\ Left(c[2])
<1>1. c \in Certs /\ c[2] \in Vers BY DEF Inv, TypeOK, Certs
<1>2. x - 1 \in Vers /\ x >= 1 BY DEF Handed
<1>n. c[2] \in Nat /\ x \in Nat BY <1>1, VersType
<1>3. CASE \E F \in Quorums[x - 1] :
                /\ F \cap Honest \subseteq fr[x - 1]
                /\ \A h \in F \cap Honest : log[x - 1][h] \subseteq E
    <2>1. PICK F \in Quorums[x - 1] :
                /\ F \cap Honest \subseteq fr[x - 1]
                /\ \A h \in F \cap Honest : log[x - 1][h] \subseteq E
        BY <1>3
    <2>2. PICK h \in F : h \in Honest BY <1>2, QuorumHonest
    <2>3. h \in Members[x - 1] /\ h \in fr[x - 1] /\ x - 1 \in adv[h]
        BY <2>1, <2>2, <1>2, QuorumHonest DEF Inv, Shape
    <2>4. CASE x - 1 = c[2]
        <3>1. c \in log[c[2]][h] BY <2>4, <2>2, <2>3 DEF Broken
        <3>. QED BY <3>1, <2>1, <2>2, <2>3, <2>4 DEF Left
    <2>5. CASE x - 1 # c[2]
        <3>1. x - 1 > c[2] BY <2>5, <1>n
        <3>2. c \in log[x - 1][h] BY <3>1, <1>2, <2>2, <2>3 DEF Inv, Held
        <3>3. Left(c[2]) BY <3>1, <1>1, <1>2, <2>2, <2>3 DEF Inv, Chain
        <3>. QED BY <3>2, <3>3, <2>1, <2>2
    <2>. QED BY <2>4, <2>5
<1>4. CASE \E T \in KQuorums[x - 1] :
                /\ T \cap Honest \subseteq fc[x - 1]
                /\ \A h \in T \cap Honest : mlog[x - 1][h] \subseteq E
    <2>1. PICK T \in KQuorums[x - 1] :
                /\ T \cap Honest \subseteq fc[x - 1]
                /\ \A h \in T \cap Honest : mlog[x - 1][h] \subseteq E
        BY <1>4
    <2>2. PICK h \in T : h \in Honest BY <1>2, KQuorumHonest
    <2>3. h \in fc[x - 1] /\ h \in sb[x - 1] /\ h \in Committee[x - 1]
        BY <2>1, <2>2, <1>2 DEF Inv, Shape
    <2>4. CASE x - 1 = c[2]
        <3>1. c \in mlog[c[2]][h] BY <2>4, <2>2, <2>3 DEF Broken
        <3>. QED BY <3>1, <2>1, <2>2, <2>3, <2>4 DEF Left
    <2>5. CASE x - 1 # c[2]
        <3>1. x - 1 > c[2] BY <2>5, <1>n
        <3>2. c \in mlog[x - 1][h] BY <3>1, <1>2, <2>3 DEF Inv, Held
        <3>3. Left(c[2]) BY <3>1, <1>1, <1>2, <2>3 DEF Inv, Chain
        <3>. QED BY <3>2, <3>3, <2>1, <2>2
    <2>. QED BY <2>4, <2>5
<1>. QED BY <1>3, <1>4 DEF Handed

LEMMA NextInv == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
<1>t. TypeOK /\ Shape /\ Chain /\ \A c \in signed : Held(c) BY DEF Inv
<1>u. CASE UNCHANGED vars BY <1>u DEF vars, Inv, TypeOK, Shape, Chain, Held, Broken, Left
<1>1. ASSUME NEW i \in Ids, NEW v \in Vers, Sign(i, v) PROVE Inv'
    <2>1. TypeOK' BY <1>1, <1>t DEF Sign, TypeOK, Certs
    <2>2. Shape' BY <1>1, <1>t DEF Sign, Shape
    <2>3. Chain' BY <1>1, <1>t DEF Sign, Chain, Left
    <2>4. \A c \in signed : Held(c)' BY <1>1, <1>t DEF Sign, Held, Broken
    <2>5. Held(<<i, v>>)'
        <3>n. v \in Nat BY VersType
        <3>0. ~Left(v)
            <4> SUFFICES ASSUME Left(v) PROVE FALSE OBVIOUS
            <4>1. CASE fr[v] # {}
                <5>1. PICK h \in fr[v] : TRUE BY <4>1
                <5>2. h \in Honest BY <1>t, <5>1 DEF TypeOK
                <5>3. h \in Members[v] BY <1>t, <5>1 DEF Shape
                <5>. QED BY <1>1, <5>1, <5>2, <5>3 DEF Sign
            <4>2. CASE fc[v] # {}
                <5>1. PICK m \in fc[v] : TRUE BY <4>2
                <5>2. m \in Honest BY <1>t, <5>1 DEF TypeOK
                <5>3. m \in Committee[v] BY <1>t, <5>1 DEF Shape
                <5>. QED BY <1>1, <5>1, <5>2, <5>3 DEF Sign
            <4>. QED BY <4>1, <4>2 DEF Left
        <3>1. \A w \in Honest : <<v, w, i>> \notin votes
            <4> SUFFICES ASSUME NEW w \in Honest, <<v, w, i>> \in votes PROVE FALSE OBVIOUS
            <4>1. w \in Members[v] BY <1>t DEF Shape
            <4>. QED BY <4>1, <1>1 DEF Sign
        <3>2. \A x \in Vers : x > v =>
                  /\ \A w \in Honest : x \notin adv[w]
                  /\ sb[x] = {}
                  /\ \A w \in Honest : <<x, w, i>> \notin votes
            <4> SUFFICES ASSUME NEW x \in Vers, x > v
                         PROVE  /\ \A w \in Honest : x \notin adv[w]
                                /\ sb[x] = {}
                                /\ \A w \in Honest : <<x, w, i>> \notin votes
                OBVIOUS
            <4>1. \A w \in Honest : x \notin adv[w] BY <3>0, <1>t DEF Chain
            <4>2. sb[x] = {} BY <3>0, <1>t DEF Chain
            <4>. QED BY <4>1, <4>2, <1>t DEF Shape
        <3>. QED BY <3>1, <3>2, <1>1 DEF Sign, Held
    <2>6. \A c \in signed' : Held(c)' BY <2>4, <2>5, <1>1 DEF Sign
    <2>. QED BY <2>1, <2>2, <2>3, <2>6 DEF Inv
<1>2. ASSUME NEW d \in Certs, NEW w \in Honest, Store(d, w) PROVE Inv'
    <2>0. d[2] \in Vers BY DEF Certs
    <2>f. w \notin fr[d[2]] BY <1>2 DEF Store
    <2>l. \A y \in Vers, h \in Honest :
              log'[y][h] = IF y = d[2] /\ h = w THEN log[y][h] \cup {d} ELSE log[y][h]
        BY <1>2, <1>t, <2>0 DEF Store, TypeOK
    <2>1. TypeOK' BY <1>2, <1>t, <2>0 DEF Store, TypeOK
    <2>2. Shape' BY <1>2, <1>t DEF Store, Shape
    <2>3. Chain' BY <1>2, <1>t DEF Store, Chain, Left
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c \in Certs /\ c[2] \in Vers BY <1>t DEF TypeOK, Certs
        <3>1. Broken(c)' <=> Broken(c)
            <4>1. \A h \in Members[c[2]] \cap Honest : h \in fr[c[2]] => (c \in log'[c[2]][h] <=> c \in log[c[2]][h])
                BY <2>f, <2>l, <3>0
            <4>. QED BY <4>1, <1>2 DEF Store, Broken
        <3>2. \A y \in Vers, h \in Honest : c \in log[y][h] => c \in log'[y][h] BY <2>l
        <3>3. Held(c) BY <1>t
        <3>4. UNCHANGED <<adv, sb, mlog, votes>> BY <1>2 DEF Store
        <3>5. \A x \in Vers : \A m \in sb[x] : m \in Honest BY <1>t DEF TypeOK
        <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5 DEF Held
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>2 DEF Inv, Store
<1>3. ASSUME NEW d \in Certs, NEW w \in Honest, StoreS(d, w) PROVE Inv'
    <2>0. d[2] \in Vers BY DEF Certs
    <2>f. w \notin fc[d[2]] BY <1>3 DEF StoreS
    <2>l. \A y \in Vers, h \in Honest :
              mlog'[y][h] = IF y = d[2] /\ h = w THEN mlog[y][h] \cup {d} ELSE mlog[y][h]
        BY <1>3, <1>t, <2>0 DEF StoreS, TypeOK
    <2>1. TypeOK' BY <1>3, <1>t, <2>0 DEF StoreS, TypeOK
    <2>2. Shape' BY <1>3, <1>t DEF StoreS, Shape
    <2>3. Chain' BY <1>3, <1>t DEF StoreS, Chain, Left
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c \in Certs /\ c[2] \in Vers BY <1>t DEF TypeOK, Certs
        <3>1. Broken(c)' <=> Broken(c)
            <4>1. \A h \in Committee[c[2]] \cap Honest : h \in fc[c[2]] => (c \in mlog'[c[2]][h] <=> c \in mlog[c[2]][h])
                BY <2>f, <2>l, <3>0
            <4>. QED BY <4>1, <1>3 DEF StoreS, Broken
        <3>2. \A y \in Vers, h \in Honest : c \in mlog[y][h] => c \in mlog'[y][h] BY <2>l
        <3>3. Held(c) BY <1>t
        <3>4. UNCHANGED <<adv, sb, log, votes>> BY <1>3 DEF StoreS
        <3>5. \A x \in Vers : \A m \in sb[x] : m \in Honest BY <1>t DEF TypeOK
        <3>. QED BY <3>1, <3>2, <3>3, <3>4, <3>5 DEF Held
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>3 DEF Inv, StoreS
<1>4. ASSUME NEW w \in Honest, NEW x \in Vers, NEW E \in SUBSET Certs, Adopt(w, x, E) PROVE Inv'
    <2>h. Handed(x, E) /\ x \notin adv[w] /\ w \in Members[x] BY <1>4 DEF Adopt
    <2>f. w \notin fr[x] BY <2>h, <1>t DEF Shape
    <2>a. \A h \in Honest : adv'[h] = IF h = w THEN adv[h] \cup {x} ELSE adv[h]
        BY <1>4, <1>t DEF Adopt, TypeOK
    <2>l. \A y \in Vers, h \in Honest :
              log'[y][h] = IF y = x /\ h = w THEN E ELSE log[y][h]
        <3>1. log' = [log EXCEPT ![x][w] = E] BY <1>4 DEF Adopt
        <3>2. log \in [Vers -> [Honest -> SUBSET Certs]] BY <1>t DEF TypeOK
        <3>. QED BY <3>1, <3>2, <1>4
    <2>1. TypeOK' BY <1>4, <1>t DEF Adopt, TypeOK
    <2>2. Shape'
        <3>1. UNCHANGED <<fr, fc, sb, votes>> BY <1>4 DEF Adopt
        <3>2. \A h \in Honest : adv[h] \subseteq adv'[h] BY <2>a
        <3>3. \A v \in Vers : fr[v] \subseteq Honest BY <1>t DEF TypeOK
        <3>4. \A v \in Vers : \A h \in fr[v] : v \in adv'[h] /\ h \in Members[v]
            BY <3>2, <3>3, <1>t DEF Shape
        <3>5. \A v \in Vers, h \in Honest, i \in Ids :
                  <<v, h, i>> \in votes => v \in adv'[h] /\ h \in Members[v]
            BY <3>2, <1>t DEF Shape
        <3>. QED BY <3>1, <3>4, <3>5, <1>t DEF Shape
    <2>3. Chain'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW y \in Vers, y > v
                     PROVE  /\ \A h \in Honest : y \in adv'[h] => Left(v)'
                            /\ sb'[y] # {} => Left(v)'
            BY DEF Chain
        <3>0. Left(v)' <=> Left(v) BY <1>4 DEF Adopt, Left
        <3>1. \A h \in Honest : y \in adv[h] => Left(v) BY <1>t DEF Chain
        <3>2. sb[y] # {} => Left(v) BY <1>t DEF Chain
        <3>3. y = x => Left(v)
            <4> SUFFICES ASSUME y = x PROVE Left(v) OBVIOUS
            <4>n. v \in Nat /\ x \in Nat BY VersType
            <4>1. x - 1 \in Vers /\ x >= 1 BY <2>h DEF Handed
            <4>2. CASE x - 1 = v
                <5>1. CASE \E F \in Quorums[x - 1] : F \cap Honest \subseteq fr[x - 1]
                    BY <5>1, <4>1, <4>2, QuorumHonest DEF Left
                <5>2. CASE \E T \in KQuorums[x - 1] : T \cap Honest \subseteq fc[x - 1]
                    BY <5>2, <4>1, <4>2, KQuorumHonest DEF Left
                <5>. QED BY <5>1, <5>2, <2>h DEF Handed
            <4>3. CASE x - 1 # v
                <5>1. x - 1 > v BY <4>3, <4>n
                <5>2. CASE \E F \in Quorums[x - 1] : F \cap Honest \subseteq fr[x - 1]
                    <6>1. PICK F \in Quorums[x - 1] : F \cap Honest \subseteq fr[x - 1] BY <5>2
                    <6>2. PICK h \in F : h \in Honest BY <4>1, QuorumHonest
                    <6>3. x - 1 \in adv[h] BY <6>1, <6>2, <4>1, <1>t DEF Shape
                    <6>. QED BY <6>2, <6>3, <5>1, <4>1, <1>t DEF Chain
                <5>3. CASE \E T \in KQuorums[x - 1] : T \cap Honest \subseteq fc[x - 1]
                    <6>1. PICK T \in KQuorums[x - 1] : T \cap Honest \subseteq fc[x - 1] BY <5>3
                    <6>2. PICK h \in T : h \in Honest BY <4>1, KQuorumHonest
                    <6>3. h \in sb[x - 1] BY <6>1, <6>2, <4>1, <1>t DEF Shape
                    <6>. QED BY <6>3, <5>1, <4>1, <1>t DEF Chain
                <5>. QED BY <5>2, <5>3, <2>h DEF Handed
            <4>. QED BY <4>2, <4>3
        <3>4. sb' = sb BY <1>4 DEF Adopt
        <3>. QED BY <3>0, <3>1, <3>2, <3>3, <3>4, <2>a
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c \in Certs /\ c[2] \in Vers BY <1>t DEF TypeOK, Certs
        <3>1. Held(c) BY <1>t
        <3>2. Broken(c)' <=> Broken(c)
            <4>1. \A h \in Members[c[2]] \cap Honest : h \in fr[c[2]] => log'[c[2]][h] = log[c[2]][h]
                BY <2>f, <2>l, <3>0
            <4>. QED BY <4>1, <1>4 DEF Adopt, Broken
        <3>3. UNCHANGED <<votes, mlog, sb>> BY <1>4 DEF Adopt
        <3>4. CASE Broken(c) BY <3>1, <3>2, <3>3, <3>4 DEF Held
        <3>5. CASE ~Broken(c)
            <4>1. \A y \in Vers : y > c[2] =>
                      \A h \in Honest : y \in adv'[h] => c \in log'[y][h]
                <5> SUFFICES ASSUME NEW y \in Vers, y > c[2], NEW h \in Honest, y \in adv'[h]
                             PROVE  c \in log'[y][h]
                    OBVIOUS
                <5>1. CASE y = x /\ h = w
                    <6>1. c \in E BY <5>1, <3>5, <2>h, Carried
                    <6>. QED BY <6>1, <5>1, <2>l
                <5>2. CASE ~(y = x /\ h = w)
                    <6>1. y \in adv[h] BY <5>2, <2>a
                    <6>2. c \in log[y][h] BY <6>1, <3>1, <3>5 DEF Held
                    <6>. QED BY <6>2, <5>2, <2>l
                <5>. QED BY <5>1, <5>2
            <4>. QED BY <3>1, <3>3, <3>5, <4>1 DEF Held
        <3>. QED BY <3>4, <3>5
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>4 DEF Inv, Adopt
<1>5. ASSUME NEW w \in Honest, NEW x \in Vers, NEW E \in SUBSET Certs, Standby(w, x, E) PROVE Inv'
    <2>h. w \notin sb[x] /\ w \in Committee[x] BY <1>5 DEF Standby
    <2>f. w \notin fc[x] BY <2>h, <1>t DEF Shape
    <2>s. \A y \in Vers : sb'[y] = IF y = x THEN sb[y] \cup {w} ELSE sb[y]
        BY <1>5, <1>t DEF Standby, TypeOK
    <2>l. \A y \in Vers, h \in Honest :
              mlog'[y][h] = IF y = x /\ h = w THEN E ELSE mlog[y][h]
        BY <1>5, <1>t DEF Standby, TypeOK
    <2>n. x \in Nat BY VersType
    <2>1. TypeOK' BY <1>5, <1>t DEF Standby, TypeOK
    <2>2. Shape' BY <1>5, <1>t, <2>s DEF Standby, Shape
    <2>3. Chain'
        <3> SUFFICES ASSUME NEW v \in Vers, NEW y \in Vers, y > v
                     PROVE  /\ \A h \in Honest : y \in adv'[h] => Left(v)'
                            /\ sb'[y] # {} => Left(v)'
            BY DEF Chain
        <3>0. Left(v)' <=> Left(v) BY <1>5 DEF Standby, Left
        <3>1. \A h \in Honest : y \in adv[h] => Left(v) BY <1>t DEF Chain
        <3>2. sb[y] # {} => Left(v) BY <1>t DEF Chain
        <3>3. y = x => Left(v)
            <4> SUFFICES ASSUME y = x PROVE Left(v) OBVIOUS
            <4>n. v \in Nat BY VersType
            <4>0. Handed(x, E) BY <2>n, <4>n, <1>5 DEF Standby
            <4>1. x - 1 \in Vers /\ x >= 1 BY <4>0 DEF Handed
            <4>2. CASE x - 1 = v
                <5>1. CASE \E F \in Quorums[x - 1] : F \cap Honest \subseteq fr[x - 1]
                    BY <5>1, <4>1, <4>2, QuorumHonest DEF Left
                <5>2. CASE \E T \in KQuorums[x - 1] : T \cap Honest \subseteq fc[x - 1]
                    BY <5>2, <4>1, <4>2, KQuorumHonest DEF Left
                <5>. QED BY <5>1, <5>2, <4>0 DEF Handed
            <4>3. CASE x - 1 # v
                <5>1. x - 1 > v BY <4>3, <4>n, <2>n
                <5>2. CASE \E F \in Quorums[x - 1] : F \cap Honest \subseteq fr[x - 1]
                    <6>1. PICK F \in Quorums[x - 1] : F \cap Honest \subseteq fr[x - 1] BY <5>2
                    <6>2. PICK h \in F : h \in Honest BY <4>1, QuorumHonest
                    <6>3. x - 1 \in adv[h] BY <6>1, <6>2, <4>1, <1>t DEF Shape
                    <6>. QED BY <6>2, <6>3, <5>1, <4>1, <1>t DEF Chain
                <5>3. CASE \E T \in KQuorums[x - 1] : T \cap Honest \subseteq fc[x - 1]
                    <6>1. PICK T \in KQuorums[x - 1] : T \cap Honest \subseteq fc[x - 1] BY <5>3
                    <6>2. PICK h \in T : h \in Honest BY <4>1, KQuorumHonest
                    <6>3. h \in sb[x - 1] BY <6>1, <6>2, <4>1, <1>t DEF Shape
                    <6>. QED BY <6>3, <5>1, <4>1, <1>t DEF Chain
                <5>. QED BY <5>2, <5>3, <4>0 DEF Handed
            <4>. QED BY <4>2, <4>3
        <3>4. adv' = adv BY <1>5 DEF Standby
        <3>. QED BY <3>0, <3>1, <3>2, <3>3, <3>4, <2>s
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c \in Certs /\ c[2] \in Vers BY <1>t DEF TypeOK, Certs
        <3>1. Held(c) BY <1>t
        <3>2. Broken(c)' <=> Broken(c)
            <4>1. \A h \in Committee[c[2]] \cap Honest : h \in fc[c[2]] => mlog'[c[2]][h] = mlog[c[2]][h]
                BY <2>f, <2>l, <3>0
            <4>. QED BY <4>1, <1>5 DEF Standby, Broken
        <3>3. UNCHANGED <<votes, log, adv>> BY <1>5 DEF Standby
        <3>4. CASE Broken(c) BY <3>1, <3>2, <3>3, <3>4 DEF Held
        <3>5. CASE ~Broken(c)
            <4>1. \A y \in Vers : y > c[2] => \A m \in sb'[y] : c \in mlog'[y][m]
                <5> SUFFICES ASSUME NEW y \in Vers, y > c[2], NEW m \in sb'[y] PROVE c \in mlog'[y][m]
                    OBVIOUS
                <5>n. c[2] \in Nat /\ y \in Nat BY <3>0, VersType
                <5>1. CASE y = x /\ m = w
                    <6>1. Handed(x, E) BY <5>1, <5>n, <1>5 DEF Standby
                    <6>2. c \in E BY <6>1, <5>1, <3>5, Carried
                    <6>. QED BY <6>2, <5>1, <2>l
                <5>2. CASE ~(y = x /\ m = w)
                    <6>1. m \in sb[y] BY <5>2, <2>s
                    <6>2. m \in Honest BY <6>1, <1>t DEF TypeOK
                    <6>3. c \in mlog[y][m] BY <6>1, <3>1, <3>5 DEF Held
                    <6>. QED BY <6>2, <6>3, <5>2, <2>l
                <5>. QED BY <5>1, <5>2
            <4>. QED BY <3>1, <3>3, <3>5, <4>1 DEF Held
        <3>. QED BY <3>4, <3>5
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>5 DEF Inv, Standby
<1>6. ASSUME NEW w \in Honest, NEW v \in Vers, Freeze(w, v) PROVE Inv'
    <2>a. \A y \in Vers : fr'[y] = IF y = v THEN fr[y] \cup {w} ELSE fr[y]
        BY <1>6, <1>t DEF Freeze, TypeOK
    <2>1. TypeOK' BY <1>6, <1>t DEF Freeze, TypeOK
    <2>2. Shape' BY <1>6, <1>t, <2>a DEF Freeze, Shape
    <2>3. Chain' BY <1>6, <1>t, <2>a DEF Freeze, Chain, Left
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c[2] \in Vers BY <1>t DEF TypeOK, Certs
        <3>1. Broken(c) => Broken(c)' BY <2>a, <3>0, <1>6 DEF Freeze, Broken
        <3>. QED BY <3>1, <1>t, <1>6 DEF Freeze, Held
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>6 DEF Inv, Freeze
<1>7. ASSUME NEW w \in Honest, NEW v \in Vers, Fence(w, v) PROVE Inv'
    <2>a. \A y \in Vers : fc'[y] = IF y = v THEN fc[y] \cup {w} ELSE fc[y]
        BY <1>7, <1>t DEF Fence, TypeOK
    <2>1. TypeOK' BY <1>7, <1>t DEF Fence, TypeOK
    <2>2. Shape' BY <1>7, <1>t, <2>a DEF Fence, Shape
    <2>3. Chain' BY <1>7, <1>t, <2>a DEF Fence, Chain, Left
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c[2] \in Vers BY <1>t DEF TypeOK, Certs
        <3>1. Broken(c) => Broken(c)' BY <2>a, <3>0, <1>7 DEF Fence, Broken
        <3>. QED BY <3>1, <1>t, <1>7 DEF Fence, Held
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>7 DEF Inv, Fence
<1>8. ASSUME NEW w \in Honest, NEW x \in Vers, NEW i \in Ids, Vote(w, x, i) PROVE Inv'
    <2>v. votes' = votes \cup {<<x, w, i>>} BY <1>8 DEF Vote
    <2>g. w \in Members[x] /\ x \in adv[w] /\ w \notin fr[x] BY <1>8 DEF Vote
    <2>1. TypeOK' BY <1>8, <1>t DEF Vote, TypeOK
    <2>2. Shape' BY <1>8, <1>t, <2>g DEF Vote, Shape
    <2>3. Chain' BY <1>8, <1>t DEF Vote, Chain, Left
    <2>4. ASSUME NEW c \in signed PROVE Held(c)'
        <3>0. c \in Certs /\ c[2] \in Vers /\ c = <<c[1], c[2]>> BY <1>t DEF TypeOK, Certs
        <3>1. Held(c) BY <1>t
        <3>2. Broken(c)' <=> Broken(c) BY <1>8 DEF Vote, Broken
        <3>3. UNCHANGED <<adv, sb, log, mlog>> BY <1>8 DEF Vote
        <3>4. ASSUME c[1] = i, x >= c[2], x = c[2] \/ ~Broken(c) PROVE FALSE
            <4>1. ~Sealed(x, i) BY <3>4, HeldNoSeal
            <4>2. <<i, x>> \notin signed /\ \A v \in Vers : <<i, v>> \notin log[x][w]
                BY <4>1, <1>8 DEF Vote
            <4>3. CASE x = c[2] BY <4>3, <4>2, <3>4, <3>0
            <4>4. CASE x # c[2]
                <5>n. c[2] \in Nat /\ x \in Nat BY <3>0, VersType
                <5>1. x > c[2] BY <4>4, <3>4, <5>n
                <5>2. c \in log[x][w] BY <5>1, <4>4, <3>4, <3>1, <2>g DEF Held
                <5>. QED BY <5>2, <4>2, <3>4, <3>0
            <4>. QED BY <4>3, <4>4
        <3>n. c[2] \in Nat /\ x \in Nat BY <3>0, VersType
        <3>5. \A h \in Honest : <<c[2], h, c[1]>> \notin votes'
            <4> SUFFICES ASSUME NEW h \in Honest, <<c[2], h, c[1]>> \in votes' PROVE FALSE OBVIOUS
            <4>1. <<c[2], h, c[1]>> \notin votes BY <3>1 DEF Held
            <4>2. c[2] = x /\ c[1] = i BY <4>1, <2>v
            <4>. QED BY <4>2, <3>n, <3>4
        <3>6. CASE Broken(c) BY <3>2, <3>5, <3>6 DEF Held
        <3>7. CASE ~Broken(c)
            <4>1. \A y \in Vers : y > c[2] => \A h \in Honest : <<y, h, c[1]>> \notin votes'
                <5> SUFFICES ASSUME NEW y \in Vers, y > c[2], NEW h \in Honest, <<y, h, c[1]>> \in votes'
                             PROVE  FALSE
                    OBVIOUS
                <5>n. y \in Nat BY VersType
                <5>1. <<y, h, c[1]>> \notin votes BY <3>1, <3>7 DEF Held
                <5>2. y = x /\ c[1] = i BY <5>1, <2>v
                <5>. QED BY <5>2, <5>n, <3>n, <3>4, <3>7
            <4>. QED BY <3>1, <3>3, <3>5, <3>7, <4>1 DEF Held
        <3>. QED BY <3>6, <3>7
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>8 DEF Inv, Vote
<1>. QED BY <1>u, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF Next

THEOREM InvAlways == Spec => []Inv
BY InitInv, NextInv, PTL DEF Spec

LEMMA InvNeverSealed == Inv => NeverSealed
<1> SUFFICES ASSUME Inv, NEW c \in signed, Stored(c), NEW x \in Vers, x >= c[2]
             PROVE  ~Sealed(x, c[1])
    BY DEF NeverSealed
<1>1. ~Broken(c) BY DEF Stored, Broken
<1>. QED BY <1>1, HeldNoSeal

THEOREM VetoNeverSealed == Spec => []NeverSealed
BY InvAlways, InvNeverSealed, PTL
=============================================================================
