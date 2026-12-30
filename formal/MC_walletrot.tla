----------------------------- MODULE MC_walletrot -----------------------------
(* Model-checking instances for SigilWalletRot.tla (MC_walletrot*.cfg).     *)
(* Each version: 3 honest members + 1 Byzantine, n = 4, q = 3, f = 1, with  *)
(* fresh keys at version 1.  Two transitions, TTL 2, time 0..4.              *)
EXTENDS SigilWalletRot, TLC

RTids == {"t", "u"}
SymRot == Permutations(H0) \cup Permutations(H1) \cup Permutations(K0)
================================================================================
