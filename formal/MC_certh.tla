------------------------------ MODULE MC_certh -------------------------------
(* TLC instance of SigilCertHistory.tla (configs MC_certh*.cfg): one id,     *)
(* v0 = {h1} -> v1 = {h2} with committee {m} -> v2 = {h3}.  It shows the     *)
(* proved statements are not vacuous, and that without the signers' history *)
(* condition (NoHistory <- AnyHistory) a final certificate names a sealed   *)
(* transition.                                                             *)
EXTENDS SigilCertHistory

CONSTANTS h1, h2, h3, m, i

MCVers      == {0, 1, 2}
MCMembers   == [v \in MCVers |-> CASE v = 0 -> {h1} [] v = 1 -> {h2} [] v = 2 -> {h3}]
MCQuorums   == [v \in MCVers |-> {MCMembers[v]}]
MCCommittee == [v \in MCVers |-> IF v = 1 THEN {m} ELSE {}]
MCKQuorums  == [v \in MCVers |-> IF v = 1 THEN {{m}} ELSE {}]
MCIds       == {i}

AnyHistory(x, v) == TRUE                       \* MUTATION: the rule before

\* probe: must be VIOLATED (a final certificate exists, in a run that reached the last version)
NoStoredCert == ~(\E c \in signed : Stored(c) /\ 2 \in adv[h3])
\* probe: must be VIOLATED (a seal exists and v2 was joined)
NoSealedCarried == ~(Sealed(0, i) /\ 2 \in adv[h3])
=============================================================================
