------------------------------ MODULE SigilWalletRot ------------------------------
(* Pledge release (SPEC 4 rule 3) by a wallet whose view of its home may be  *)
(* one charter version behind (issue #81).                                   *)
(*                                                                           *)
(* SigilWallet.tla checks the wallet against a home of fixed membership.     *)
(* Here the home rotates once (SPEC 5.4): honest members of version 0 FREEZE *)
(* one by one; once a quorum of version 0 signed (the frozen honest members  *)
(* plus the Byzantine ones), version 1 is installed and its honest members   *)
(* ADOPT the union of the frozen members' records (a lone binding is         *)
(* inherited; two different ones make the record contested, which never     *)
(* votes).  The wallet learns version 1 at some point, or never ("view").    *)
(*                                                                           *)
(* Every authorisation the wallet signed is in flight forever: anybody (the  *)
(* wallet's own retry, a swap coordinator with a fresher view, any relay)    *)
(* may deliver it to any honest witness of either version at any time.  An  *)
(* honest witness newly binds only while now <= expires (SPEC 5.1); an       *)
(* existing binding (also an inherited one) re-votes at any time.  Frozen    *)
(* members never vote, but still answer STATUS from their records, as the    *)
(* code does.  Byzantine members vote for anything and answer every STATUS   *)
(* with "unbound" (and "unfrozen, at your version").                         *)
(*                                                                           *)
(* Unpledge is Wallet.unpledge_if_unbound: past the expiry, every honest     *)
(* member of the version the wallet knows answers with no binding or vote    *)
(* for the pledged tid.  With CheckVersion (the fix) at most F members may   *)
(* report frozen (the version check itself is implicit: every member of the  *)
(* wallet's version answers at it); FALSE is the code before the fix         *)
(* (MC_walletrot_stale_mutant reproduces #81).  Version 0                    *)
(* has a committee: a new vote needs its mirror acks, the rotation hands its *)
(* mirror logs to version 1, and rule 3 asks it too.  MirrorExpiry (the fix  *)
(* of the review) refuses to newly MIRROR an expired authorisation; FALSE    *)
(* lets a late MIRROR revive a released pledge (MC_walletrot_mirror_mutant). *)
(*                                                                           *)
(* Abstractions: one sigil, one generation, two transitions the wallet may   *)
(* sign (t, and u after releasing t), one global clock (skew: SigilExpiry),  *)
(* the STATUS sweep is atomic (the real one is not, but the facts it reads   *)
(* are monotone once expired: frozen stays frozen, no new binding appears),  *)
(* and ADOPT takes evidence from honest frozen members only: a Byzantine     *)
(* member can always hide its own binding from STATUS and hand it over at    *)
(* FREEZE, the documented residual of rule 3 trusting STATUS (VERIFICATION   *)
(* 4b, W9, and the red-team Finding 2).  Succession (a takeover fences the   *)
(* committee instead of freezing members) has the same shape and is covered  *)
(* by tests/test_stale_registry_release.py, as are fenced standby members.  *)
EXTENDS Integers, FiniteSets

CONSTANTS
    H0, B0,         \* honest and Byzantine members of version 0
    H1, B1,         \* honest and Byzantine members of version 1 (fresh keys)
    Q,              \* quorum of each version (both have n = 4 here)
    F,              \* f of each version: rule 3 tolerates up to F members reporting frozen
    K0, QK,         \* version 0's successor committee (honest standby members) and its quorum
    Tids,           \* transitions the wallet may sign for its sigil
    TTL, MAXT,
    CheckVersion,   \* the fix: STATUS counts only from members of the version checked, and
                    \* more than F of them reporting frozen keeps the pledge
    MirrorExpiry    \* the fix: MIRROR never newly stores a binding on an expired authorisation

ASSUME H0 \cap B0 = {} /\ H1 \cap B1 = {} /\ (H0 \cup B0) \cap (H1 \cup B1) = {}
ASSUME Cardinality(B0) < Q /\ Cardinality(B1) < Q
ASSUME Cardinality(B0) <= F /\ Q = Cardinality(H0 \cup B0) - F
ASSUME QK \in 1..Cardinality(K0)

W0 == H0 \cup B0
W1 == H1 \cup B1
FOREVER == MAXT + TTL + 1
NoTid == "none"
Contested == "contested"
ASSUME NoTid \notin Tids /\ Contested \notin Tids

VARIABLES
    now,
    pledge,     \* Wallet.pledged[s]: a tid or NoTid
    exp,        \* exp[t]: latest expires the wallet signed for t (-1: never)
    relU,       \* ghost: tids whose pledge Unpledge dropped (and not re-signed since)
    view,       \* the latest version the wallet's registry and directory know
    installed,  \* version 1 exists
    frozen,     \* frozen[w], w \in H0
    bound0,     \* honest version-0 records: a tid or NoTid
    bound1,     \* honest version-1 records: a tid, NoTid or Contested
    votes,      \* every vote on s: <<w, t>>
    relView,    \* ghost: the views at which Unpledge released a pledge
    mirror0     \* mirror0[k]: the tids standby member k of version 0 stored (SPEC 5.5)

vars == <<now, pledge, exp, relU, view, installed, frozen, bound0, bound1, votes, relView, mirror0>>

Max(a, b) == IF a > b THEN a ELSE b
Voters(W, t) == { w \in W : <<w, t>> \in votes }
Sealed(t) == Cardinality(Voters(W0, t)) >= Q \/ (installed /\ Cardinality(Voters(W1, t)) >= Q)

TypeOK ==
    /\ now \in 0..MAXT \cup {FOREVER}
    /\ pledge \in Tids \cup {NoTid}
    /\ exp \in [Tids -> -1..(MAXT + TTL)]
    /\ relU \subseteq Tids
    /\ view \in {0, 1} /\ installed \in BOOLEAN
    /\ frozen \in [H0 -> BOOLEAN]
    /\ bound0 \in [H0 -> Tids \cup {NoTid}]
    /\ bound1 \in [H1 -> Tids \cup {NoTid, Contested}]
    /\ votes \subseteq (W0 \cup W1) \X Tids
    /\ relView \subseteq {0, 1}
    /\ mirror0 \in [K0 -> SUBSET Tids]

Init ==
    /\ now = 0 /\ pledge = NoTid /\ exp = [t \in Tids |-> -1] /\ relU = {}
    /\ view = 0 /\ installed = FALSE
    /\ frozen = [w \in H0 |-> FALSE]
    /\ bound0 = [w \in H0 |-> NoTid]
    /\ bound1 = [w \in H1 |-> NoTid]
    /\ votes = (B0 \cup B1) \X Tids
    /\ relView = {}
    /\ mirror0 = [k \in K0 |-> {}]

Tick == now # FOREVER /\ now' = (IF now < MAXT THEN now + 1 ELSE FOREVER)
        /\ UNCHANGED <<pledge, exp, relU, view, installed, frozen, bound0, bound1, votes, relView, mirror0>>

\* Wallet.authorise: never a second tid while a pledge is live (rule 1).
Authorise(t) ==
    /\ now # FOREVER
    /\ pledge \in {NoTid, t}
    /\ exp' = [exp EXCEPT ![t] = Max(@, now + TTL)]
    /\ pledge' = t
    /\ relU' = relU \ {t}
    /\ UNCHANGED <<now, view, installed, frozen, bound0, bound1, votes, relView, mirror0>>

\* Mirror before vote (SPEC 5.5): a new vote needs acks from a committee quorum.
Spend0(w, t) ==
    /\ ~frozen[w] /\ exp[t] # -1
    /\ bound0[w] \in {NoTid, t}
    /\ bound0[w] = NoTid => now <= exp[t] /\ Cardinality({ k \in K0 : t \in mirror0[k] }) >= QK
    /\ bound0' = [bound0 EXCEPT ![w] = t]
    /\ votes' = votes \cup {<<w, t>>}
    /\ UNCHANGED <<now, pledge, exp, relU, view, installed, frozen, bound1, relView, mirror0>>

Spend1(w, t) ==
    /\ installed /\ exp[t] # -1
    /\ bound1[w] \in {NoTid, t}
    /\ bound1[w] = NoTid => now <= exp[t]
    /\ bound1' = [bound1 EXCEPT ![w] = t]
    /\ votes' = votes \cup {<<w, t>>}
    /\ UNCHANGED <<now, pledge, exp, relU, view, installed, frozen, bound0, relView, mirror0>>

\* MIRROR of any authorisation the wallet signed, delivered at any time (a delayed or
\* replayed request).  Before the fix it stores the binding whatever the time.
Mirror(k, t) ==
    /\ exp[t] # -1 /\ t \notin mirror0[k]
    /\ MirrorExpiry => now <= exp[t]
    /\ mirror0' = [mirror0 EXCEPT ![k] = @ \cup {t}]
    /\ UNCHANGED <<now, pledge, exp, relU, view, installed, frozen, bound0, bound1, votes, relView>>

\* FREEZE (irreversible), at any time, while the rotation has not completed.
Freeze(w) ==
    /\ ~installed /\ ~frozen[w]
    /\ frozen' = [frozen EXCEPT ![w] = TRUE]
    /\ UNCHANGED <<now, pledge, exp, relU, view, installed, bound0, bound1, votes, relView, mirror0>>

\* Install version 1 once a quorum of version 0 signed (with its committee, which hands
\* over its mirror logs, SPEC 5.4/5.5); ADOPT the frozen records and the mirror logs.
Install ==
    LET Fz == { w \in H0 : frozen[w] }
        S == ({ bound0[w] : w \in Fz } \ {NoTid}) \cup UNION { mirror0[k] : k \in K0 }
        rec == IF S = {} THEN NoTid ELSE IF Cardinality(S) = 1 THEN CHOOSE x \in S : TRUE ELSE Contested
    IN
    /\ ~installed
    /\ Cardinality(Fz) + Cardinality(B0) >= Q
    /\ installed' = TRUE
    /\ bound1' = [w \in H1 |-> rec]
    /\ UNCHANGED <<now, pledge, exp, relU, view, frozen, bound0, votes, relView, mirror0>>

\* The wallet learns version 1 (the operator published it; or never).
Learn == installed /\ view = 0 /\ view' = 1
         /\ UNCHANGED <<now, pledge, exp, relU, installed, frozen, bound0, bound1, votes, relView, mirror0>>

\* Wallet.unpledge_if_unbound (SPEC 4 rule 3) against the version the wallet knows.  Every
\* member and standby member answers; Byzantine members say "unbound, not frozen".  A frozen
\* member still answers from its record.  With the fix, more than F members reporting frozen
\* keep the pledge (a successor needs a quorum of signers).  A contested record may hold t
\* (issue #85): it does not count as clean.
Clean0(w, t) == bound0[w] # t /\ <<w, t>> \notin votes
Clean1(w, t) == bound1[w] \notin {t, Contested} /\ <<w, t>> \notin votes
Sweep0(t) == /\ \A w \in H0 : Clean0(w, t)
             /\ \A k \in K0 : t \notin mirror0[k]
             /\ CheckVersion => Cardinality({ w \in H0 : frozen[w] }) <= F
Unpledge ==
    /\ pledge # NoTid
    /\ LET t == pledge IN
       /\ now > exp[t]
       /\ IF view = 0 THEN Sweep0(t) ELSE \A w \in H1 : Clean1(w, t)
       /\ pledge' = NoTid
       /\ relU' = relU \cup {t}
       /\ relView' = relView \cup {view}
    /\ UNCHANGED <<now, exp, view, installed, frozen, bound0, bound1, votes, mirror0>>

Next ==
    \/ Tick \/ Install \/ Learn \/ Unpledge
    \/ \E t \in Tids : Authorise(t)
    \/ \E w \in H0, t \in Tids : Spend0(w, t)
    \/ \E w \in H1, t \in Tids : Spend1(w, t)
    \/ \E w \in H0 : Freeze(w)
    \/ \E k \in K0, t \in Tids : Mirror(k, t)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
\* (b) of SigilWallet: a pledge released on expiry is never sealed, at any version.
UnpledgeSound == \A t \in relU : ~Sealed(t)
\* Two tids the wallet signed include one it released.
NoSelfEquiv == \A t1, t2 \in Tids : (t1 # t2 /\ exp[t1] # -1 /\ exp[t2] # -1) => (t1 \in relU \/ t2 \in relU)
\* Witness safety across the rotation (sanity): one tid sealed at most.
OneSealed == \A t1, t2 \in Tids : (Sealed(t1) /\ Sealed(t2)) => t1 = t2

\* Non-vacuity (MC_walletrot_witness*.cfg, EXPECTED to be violated): the fixed
\* wallet still releases a dead pledge after a rotation it has learned, and
\* (before any rotation) on its version-0 view.
NoReleaseAfterRotation == 1 \notin relView
NoStaleViewRelease     == 0 \notin relView
================================================================================
