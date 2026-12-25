------------------------------ MODULE MC_lrotpw ------------------------------
(* Non-vacuity probes for SigilLateRotAll.tla (MC_lrotp_witness*.cfg): each  *)
(* config names one probe as an invariant, and TLC must report it VIOLATED,  *)
(* i.e. the restricted machine really reaches that situation.  The ghost     *)
(* variable ev records which kinds of step happened; nothing reads it.       *)
(***************************************************************************)
EXTENDS MC_lrotp

VARIABLE ev

Events ==
    \* a member of a committee enters standby for the version that released a pledge, after the release
    (IF \E x \in Vers, m \in Honest : m \in sa'[x] /\ m \notin sa[x]
                                      /\ \E r \in released : r[3] = x
     THEN {"late_standby"} ELSE {})
    \* a member adopts version 2 after a pledge was released in version 1
    \cup (IF \E w \in Honest : kv'[w] = 2 /\ kv[w] # 2 /\ (\E r \in released : r[3] = 1)
        THEN {"v2_after_release_in_v1"} ELSE {})
    \* a member adopts version 1 after a pledge was released in version 0
    \cup (IF \E w \in Honest : kv'[w] = 1 /\ kv[w] # 1 /\ (\E r \in released : r[3] = 0)
        THEN {"v1_after_release_in_v0"} ELSE {})

MCSpecW == MCInit /\ ev = {} /\ [][MCNext /\ ev' = ev \cup Events]_<<lvars2, ev>>

NoLateStandby          == "late_standby" \notin ev
NoV2AfterReleaseInV1   == "v2_after_release_in_v1" \notin ev
NoV1AfterReleaseInV0   == "v1_after_release_in_v0" \notin ev
=============================================================================
