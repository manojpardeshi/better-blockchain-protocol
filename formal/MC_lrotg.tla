------------------------------ MODULE MC_lrotg -------------------------------
(* RELEASE CERTIFICATES: THE STUCK COIN AND THE OWNER SIGNING AGAIN         *)
(* (SPEC 5.8 "What it does not do" 3), configs MC_lrotg*.cfg.               *)
(*                                                                         *)
(* MC_lrotd.tla's v0 -> v1.  A certificate of (s, 0, Ta) is stored but never *)
(* becomes final (a handover came first, or a receipt is missing), and the  *)
(* faulty key z replays the expired authorisation into version 1's evidence. *)
(* Every honest member of version 1 then holds Ta bound and vetoes it: the  *)
(* sigil is stuck (Stuck).  `again`: the owner signs Ta once more; the      *)
(* certificate does not cover the later authorisation, so no veto applies   *)
(* to it, and the members' re-vote seals Ta.                                *)
(* Modelled: Ta only (Tb is bound by no member of a stuck home).  A later   *)
(* authorisation versus a FINAL certificate is not modelled here (a final   *)
(* certificate drops only authorisations it covers).                        *)
(***************************************************************************)
EXTENDS MC_lrotd

VARIABLE again
gvars == <<cvars, again>>

NeverFinal(x) == FALSE
V1h == {d, e, g}
Holders == { w \in V1h : kv[w] = 1 /\ bnd[w]["s"] = ta }
Vetoes(w) == ~again /\ Vetoed(tb[kv[w]][w], "s", ta)
Stuck == /\ Holders = V1h
         /\ \A w \in V1h : Vetoed(tb[1][w], "s", ta)
         /\ ~Sealed("s", 0, ta)

Vote_(w) == /\ ~Vetoes(w) /\ SpendL(w, "s", ta)
            /\ UNCHANGED <<rd, tb, tbm, certs, voided, again>>

GNextS ==
    \/ /\ Certify(ta, "s", 0, M0, {}) /\ UNCHANGED again
    \/ /\ \E w \in M0 \cap Honest : <<ta, "s", 0>> \notin tb[0][w] /\ \E x \in certs : StoreM(x, w)
       /\ UNCHANGED again
    \/ /\ \E w \in M0 \cap Honest : Freeze(w)
       /\ UNCHANGED <<live, released, rd, tb, tbm, certs, voided, again>>
    \/ /\ \E w \in V1h : FAdopt(w, 1)
       /\ UNCHANGED again
    \/ \E w \in V1h : Vote_(w)
    \* the owner signs Ta again: a live authorisation, later than every certificate
    \/ /\ ~again /\ again' = TRUE /\ live' = live \cup {ta}
       /\ UNCHANGED <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, mir, fz, sa,
                      released, rd, tb, tbm, certs, voided>>

GInit == FInit /\ again = FALSE
GSpecS == GInit /\ [][GNextS]_gvars /\ \A w \in V1h : WF_gvars(Vote_(w))

\* as long as the owner does not sign again, no member of a stuck home can vote
StuckIsStuck == Stuck /\ ~again => \A w \in V1h : ~ENABLED Vote_(w)
\* once it signs again, every member of the stuck home can
SigningAgainEnables == Stuck /\ again => \A w \in V1h : ENABLED Vote_(w)
\* ... and (members keep taking requests) Ta is sealed
Unsticks == (Stuck /\ again) ~> Sealed("s", 0, ta)
\* the stuck state never clears by itself
StaysStuck == [][Stuck /\ ~again' => Stuck']_gvars

\* ---- probe: must be VIOLATED (the stuck coin is reachable) ----
NotStuck == ~Stuck
=============================================================================
