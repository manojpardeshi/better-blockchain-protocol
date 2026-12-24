------------------------------- MODULE MC_late -------------------------------
(* Model-checking instances for SigilLate.tla (MC_late*.cfg). See README.md. *)
EXTENDS SigilLate, TLC

\* One home of N = 4 (3 honest + 1 Byzantine), q = 3, f = 1, one or two sigils, generations 0..1.
QuorumNFL ==
    [c \in Cons |-> Cardinality(Members[c]) - (Cardinality(Members[c]) - 1) \div 3]
OneConsL    == {"C"}
OneMembersL == [c \in OneConsL |-> Honest \cup Byz]
AllHomeCL   == [s \in Sigils |-> "C"]

\* The conflict shapes that matter: t1, t2 at (a, 0) (two transitions of one coin: Lemma 1, a late bind of the
\* second on the seal of the first); t3 = a at generation 1 (release, then the next generation).
LSigils == {"a", "b"}
LTids   == {"t1", "t2", "t3"}
LHeader ==
    [t \in LTids |->
        CASE t = "t1" -> {<<"a", 0>>, <<"b", 0>>}
          [] t = "t2" -> {<<"a", 0>>}
          [] t = "t3" -> {<<"a", 1>>}]
LHeaders == {LHeader}

\* One coin, three transitions of it at generation 0 (every shape of Lemma 1 and the late-bind guard).
OneSigil == {"a"}
STids    == {"t1", "t2", "t3"}
SHeader  == [t \in STids |-> {<<"a", 0>>}]
SHeaders == {SHeader}

SymHonestL == Permutations(Honest)
===============================================================================
