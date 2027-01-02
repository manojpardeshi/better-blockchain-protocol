------------------------------- MODULE MC_lrotz ------------------------------
(* A RELEASE WHILE A ROTATION OR SUCCESSION IS INCOMPLETE (SPEC 4 rule 3,   *)
(* 5.8), TLC only (configs MC_lrotz*.cfg), on MC_lrotc.tla.                   *)
(*                                                                         *)
(* A FROZEN member (FREEZE) or FENCED standby member (SUCCEED) may sign     *)
(* UNHELD: its history rule is as good as anyone's, and it will never vote  *)
(* in this version.  It stores no certificate: its snapshot may already be  *)
(* in a driver's hands.  So a certificate that some of them do not hold is  *)
(* never final (nothing in MC_lrotc changes there: StoreM and StoreS still  *)
(* want an unfrozen, unfenced signer), and the holder releases on the BARE  *)
(* certificate only if                                                     *)
(*   - every honest member and standby member that does not hold it is      *)
(*     frozen (fenced), and                                                *)
(*   - they are at most f members and at most f_k standby members.          *)
(* Then every freezing quorum, and every signing quorum of the committee,   *)
(* has an honest participant that stored it BEFORE it froze, whose snapshot *)
(* therefore carries it whenever it was taken: the veto reaches every later *)
(* version, and what was released is never sealed (FrzReleasedNeverSealed,     *)
(* FrzReleasedNoHonestVote).  The rotation may complete at any later time,     *)
(* with any quorum, or never.                                              *)
(*                                                                         *)
(* Mutants override one of the definitions below.                           *)
(***************************************************************************)
EXTENDS MC_lrotc

VARIABLE rel        \* <<t, s, v, A>>: a certificate the holder released on

fvars == <<cvars, rel>>

F(n) == (n - 1) \div 3
MemberBound(v)  == F(Cardinality(Members[v]))       \* non-storers the holder accepts
StandbyBound(v) == F(Cardinality(Committee[v]))

FrozenSignerOK(w, v, s, t) ==                       \* SignerOK without ~frz[w]
    /\ act[w] /\ kv[w] = v
    /\ ~Holds(w, s, GenOf(t, s), t)
    /\ HistoryOK(w, s, <<GenOf(t, s), t>>)

FencedSignerOK(m, v, s, t) ==                       \* StandbySignerOK without m \notin fz[v]
    /\ m \in sa[v]
    /\ <<GenOf(t, s), t>> \notin mir[v][m][s]

(* ---- mutations ---------------------------------------------------------- *)
AnyNumber(v) == 100                                  \* however many froze (fenced)
OneMore(v) == F(Cardinality(Members[v])) + 1
OneMoreStandby(v) == F(Cardinality(Committee[v])) + 1
BlindFrozen(w, v, s, t) ==                           \* a frozen member signs without looking
    /\ act[w] /\ kv[w] = v /\ (frz[w] \/ SignerOK(w, v, s, t))
BlindFenced(m, v, s, t) == m \in sa[v] /\ (m \in fz[v] \/ StandbySignerOK(m, v, s, t))

FCertify(t, s, v, S, A) ==
    /\ s \in SigilsOf(t) /\ Expired(t)
    /\ \A c \in certs : <<c[1], c[2], c[3]>> # <<t, s, v>>
    /\ S \in MemberSigners(v)
    /\ \A w \in S \cap Honest : FrozenSignerOK(w, v, s, t)
    /\ IF HasSucc(v)
       THEN /\ A \in StandbySigners(v)
            /\ \A m \in A \cap Honest : FencedSignerOK(m, v, s, t)
       ELSE A = {}
    /\ certs' = certs \cup {<<t, s, v, A>>}
    /\ UNCHANGED <<lvars2, tb, tbm, voided, rel>>

\* The holder forgets its pledge.
Release_(c) ==
    LET x == <<c[1], c[2], c[3]>>
        v == c[3]
        N == { w \in Members[v] \cap Honest : x \notin tb[v][w] }
        M == { m \in c[4] \cap Honest : x \notin tbm[v][m] }
    IN  /\ c \notin rel
        /\ \A w \in N : frz[w]
        /\ \A m \in M : m \in fz[v]
        /\ Cardinality(N) <= MemberBound(v)
        /\ HasSucc(v) => Cardinality(M) <= StandbyBound(v)
        /\ rel' = rel \cup {c}
        /\ UNCHANGED cvars

FStore == \E c \in certs : \E w \in Honest : StoreM(c, w) \/ StoreS(c, w)

FNext ==
    \/ (CPlain \/ CAdopt \/ CAdoptS \/ CStandby \/ FStore) /\ UNCHANGED rel
    \/ \E t \in Tids, s \in Sigils, v \in Vers :
       \E S \in SUBSET Members[v], A \in SUBSET Committee[v] : FCertify(t, s, v, S, A)
    \/ \E c \in certs : Release_(c)
FInit == CInit /\ rel = {}
FSpec == FInit /\ [][FNext]_fvars

(* ---- what must hold (with MC_lrotc's invariants) ------------------------ *)
FrzReleasedNeverSealed == \A c \in rel : ~Sealed(c[2], GenOf(c[1], c[2]), c[1])

FrzReleasedNoHonestVote ==
    \A c \in rel : \A x \in Vers, w \in Honest :
        x >= c[3] => ~HV(x, w, c[2], GenOf(c[1], c[2]), c[1])

\* ---- probes: each must be VIOLATED (the situation is reached) ----
\* released while a member was frozen, and version 1 runs afterwards
NoFrozenRelease ==
    ~(\E c \in rel : /\ \E w \in Members[c[3]] \cap Honest : <<c[1], c[2], c[3]>> \notin tb[c[3]][w]
                     /\ \E w \in Honest : act[w] /\ kv[w] = 1)
NoFencedRelease ==
    ~(\E c \in rel : /\ \E m \in c[4] \cap Honest : <<c[1], c[2], c[3]>> \notin tbm[c[3]][m]
                     /\ \E w \in Honest : act[w] /\ kv[w] = 1)
\* the released coin is then spent by the rival in the next version
NoRivalSealedAfter ==
    ~\E c \in rel : c[1] = "Ta" /\ Sealed("s", 0, "Tb")
=============================================================================
