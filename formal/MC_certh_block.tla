------------------------------ MODULE MC_certh_block -------------------------------
(* TLC instance of SigilCertBlock.tla (configs MC_certh_block*.cfg): it shows the  *)
(* proved statement is not vacuous, and that under SigilCertHistory.tla's    *)
(* handovers, which drop under a final certificate of ANY version, it fails. *)
(*   v0 = {a,b,c,z} -> v1 = {h2}, committee {m} -> v2 = {h3}; a holds i and  *)
(*   b holds j, so every handover out of v0 holds one of O = {i, j}.         *)
(* Narrowed to what TLC can enumerate: a handover keeps exactly what it may  *)
(* not drop, from a quorum's honest logs, and carries every signed           *)
(* certificate; certificates of v1 and v2 only.                              *)
EXTENDS SigilCertBlock, FiniteSets

CONSTANTS a, b, c, z, h2, h3, m, i, j

MCVers      == {0, 1, 2}
MCMembers   == [v \in MCVers |-> CASE v = 0 -> {a, b, c, z} [] v = 1 -> {h2} [] v = 2 -> {h3}]
MCQuorums   == [v \in MCVers |->
                  IF v = 0 THEN {Q \in SUBSET {a, b, c, z} : Cardinality(Q) = 3} ELSE {MCMembers[v]}]
MCCommittee == [v \in MCVers |-> IF v = 1 THEN {m} ELSE {}]
MCKQuorums  == [v \in MCVers |-> IF v = 1 THEN {{m}} ELSE {}]
MCIds       == {i, j}
O == {i, j}

\* what a handover into x from the quorum or committee quorum F must keep under the drop Drop(x, _)
Keep(x, F, L(_), Drop(_, _)) == {t \in UNION {L(h) : h \in F \cap Honest} : ~Drop(x, t)}
AnyDrop(x, t) == Droppable(t)
V0Log(h)  == blog[0][h]
Log(x, h) == blog[x][h]

Adopting(w, x, Drop(_, _)) ==
    \E E \in {signed} :
    \/ \E F \in Quorums[x - 1] :
         LET L(h) == blog[x - 1][h] IN
         /\ F \cap Honest \subseteq fr[x - 1]
         /\ HAdopt(w, x, E, Keep(x, F, L, Drop))
    \/ \E T \in KQuorums[x - 1] :
         LET L(h) == bmlog[x - 1][h] IN
         /\ T \cap Honest \subseteq fc[x - 1]
         /\ HAdopt(w, x, E, Keep(x, T, L, Drop))
Standing(w, x, Drop(_, _)) ==
    \E E \in {signed}, F \in Quorums[x - 1] :
        LET L(h) == blog[x - 1][h] IN
        /\ F \cap Honest \subseteq fr[x - 1]
        /\ HStandby(w, x, E, Keep(x, F, L, Drop))

MCNext(Drop(_, _)) ==
    \/ \E t \in Ids, v \in {1, 2} : HSign(t, v)     \* none of v0 : i and j are held there
    \/ \E k \in signed, w \in Honest : BStore(k, w)
    \/ HVote(a, 0, i) \/ HVote(b, 0, j)
    \/ \E w \in Honest : HSeal(w, 0)
    \/ Standing(m, 1, Drop)
    \/ HSeal(m, 1)
    \/ Adopting(h2, 1, Drop)
    \/ Adopting(h3, 2, Drop)

MCSpec    == HInit /\ [][MCNext(DropBelow)]_hvars     \* the rule
MCSpecAny == HInit /\ [][MCNext(AnyDrop)]_hvars       \* MUTATION: any final certificate drops
InBNext   == [][BNext]_hvars                          \* each step of MCSpec is one of BSpec

BlockerKept == Base(O) => Kept(O)
\* probe: must be VIOLATED (v2 joined, a final certificate of v2 exists, and a member of v1 adopted)
NoLate == ~(Base(O) /\ 1 \in adv[h2] /\ \E k \in signed : k[2] = 2 /\ Stored(k))
=============================================================================
