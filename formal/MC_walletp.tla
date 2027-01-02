------------------------------- MODULE MC_walletp -------------------------------
(* Non-vacuity cross-check and mutation tests for the TLAPS proof in        *)
(* SigilWalletProofs.tla (the wallet guard for arbitrary n and f).          *)
(*                                                                          *)
(* TLC runs the SAME machine the proof is about on a concrete home (3       *)
(* honest + 1 Byzantine, n = 4, q = 3, f = 1): it evaluates every ASSUME of  *)
(* the proof module, checks the proved invariant and, as action properties, *)
(* the two guard theorems at every guarded signing.  The mutants replace    *)
(* the guard (Passes) by one with a clause removed or weakened; each must   *)
(* violate a theorem, so no clause of the proved guard is idle.             *)
EXTENDS SigilWalletProofs, TLC

SymH == Permutations(Honest)

\* The proved guard theorems, as properties of every guarded signing.
GuardedSound ==
    [][\A t \in Tids : GuardedSign(t) =>
         \A u \in Tids \ {t} : Cardinality(hold[u]) <= F /\ ~Sealed(u)]_vars
GuardedNoLive ==
    [][\A t \in Tids : GuardedSign(t) =>
         \A u \in Tids \ {t} : \A w \in hold[u] : u \in released]_vars

\* The same, with silent members allowed to hold (GuardNoLive is about the answering ones).
GuardedNoLiveAnswered ==
    [][\A t \in Tids : \A S \in SUBSET Members : \A Rep \in [Members -> SUBSET (Tids \ {t})] :
         \A Kind \in [PairsOf(Rep) -> Kinds] :
           (Sign(t) /\ Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind)) =>
             \A u \in Tids \ {t} : \A w \in hold[u] \ S : u \in released]_vars

NoSign   == signed = {}              \* reachability probes: must be violated
NoRelease == released = {}
NoReport == ~(\E t \in Tids : \E S \in SUBSET Members : \E Rep \in [Members -> SUBSET (Tids \ {t})] :
                 \E Kind \in [PairsOf(Rep) -> Kinds] :
                    Faithful(t, S, Rep, Kind) /\ Passes(S, Rep, Kind) /\ Reporters(S, Rep, Kind) # {})

\* ---- mutants of the late-bind evidence LateOK (SPEC 5.1 step 4a)
\* A Byzantine vote is evidence (fewer than a quorum would do, here: a single Byzantine vote).
MutLateByz(u) == bvote[u] # {}
\* No evidence at all.
MutLateAny(u) == TRUE

\* ---- mutants of the guard Passes ------------------------------------------------------------
\* Margin f+1 instead of f.
MutMargin(S, Rep, Kind) ==
    \/ Reporters(S, Rep, Kind) = {}
    \/ /\ \A m \in Members \ S : \A u \in Rp(S, Rep, Kind, m) : Kind[<<m, u>>] = "U" \/ u \in released
       /\ Cardinality(Reporters(S, Rep, Kind)) + Cardinality(S) <= F + 1
\* The silent members are not counted.
MutNoSilent(S, Rep, Kind) ==
    \/ Reporters(S, Rep, Kind) = {}
    \/ /\ \A m \in Members \ S : \A u \in Rp(S, Rep, Kind, m) : Kind[<<m, u>>] = "U" \/ u \in released
       /\ Cardinality(Reporters(S, Rep, Kind)) <= F
\* A valid report of a transition that was not released is set aside (rule 3a's "only released").
MutNotReleased(S, Rep, Kind) ==
    \/ Reporters(S, Rep, Kind) = {}
    \/ Cardinality(Reporters(S, Rep, Kind)) + Cardinality(S) <= F
\* Evidence-less reports are set aside but not counted (rule 3b's count).
MutUncounted(S, Rep, Kind) ==
    LET Counted == {m \in Reporters(S, Rep, Kind) : \E u \in Rp(S, Rep, Kind, m) : Kind[<<m, u>>] # "U"}
    IN \/ Reporters(S, Rep, Kind) = {}
       \/ /\ \A m \in Members \ S : \A u \in Rp(S, Rep, Kind, m) : Kind[<<m, u>>] = "U" \/ u \in released
          /\ Cardinality(Counted) + Cardinality(S) <= F
================================================================================
