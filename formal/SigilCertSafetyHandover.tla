------------------------------ MODULE SigilCertSafetyHandover ------------------------------
(* SigilCertSafety.tla, proof part 2 of 3: FREEZE, ADOPT, MIRROR, FENCE,   *)
(* STANDBY and Byzantine votes keep the base conjuncts.                    *)
EXTENDS SigilCertSafetyVotes

LEMMA CFreezeInv ==
    ASSUME BaseC, NEW w0 \in Honest, Freeze(w0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE v0 == kv[w0]
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. act[w0] /\ ~frz[w0] BY DEF Freeze
<1>post. /\ frz' = [frz EXCEPT ![w0] = TRUE]
         /\ fr'  = [fr  EXCEPT ![v0] = @ \cup {w0}]
         /\ sb'  = [sb  EXCEPT ![v0][w0] = lg[w0]]
         /\ sd'  = [sd  EXCEPT ![v0][w0] = ld[w0]]
         /\ UNCHANGED <<votes, act, kv, adv, gen, bnd, cand, abst, lg, ld, hev, mir, fz, sa>>
    BY DEF Freeze
<1>v0. v0 \in Vers /\ v0 \in adv[w0] BY <1>a, <1>i DEF TypeOK, AdvShape
<1>nf. w0 \notin fr[v0] BY <1>a, <1>i DEF FrozenStays
<1>fr. \A v \in Vers : fr'[v] = IF v = v0 THEN fr[v] \cup {w0} ELSE fr[v]
    BY <1>i, <1>post, <1>v0 DEF TypeOK
<1>sb. \A v \in Vers, h \in Honest : sb'[v][h] = IF v = v0 /\ h = w0 THEN lg[w0] ELSE sb[v][h]
    BY <1>i, <1>post, <1>v0 DEF TypeOK
<1>sd. \A v \in Vers, h \in Honest : sd'[v][h] = IF v = v0 /\ h = w0 THEN ld[w0] ELSE sd[v][h]
    BY <1>i, <1>post, <1>v0 DEF TypeOK
<1>frz. \A w \in Honest : frz'[w] = IF w = w0 THEN TRUE ELSE frz[w] BY <1>i, <1>post DEF TypeOK
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>post DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>ns. \A s, g, t : NSealedS(s, g, t)' <=> NSealedS(s, g, t) BY <1>post, <1>cx DEF NSealedS
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
    BY <1>post, <1>cx DEF NormalVoteS
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>post DEF Sealed
(* Freezing adds w0's snapshot; what any evidence covers is unchanged.     *)
<1>cf. \A E1, x : (x - 1 \in Vers /\ StepCovers(E1, x)) => StepCoversV(E1, x, fr', sb', fz', mir', rc', rs')
    <2> SUFFICES ASSUME NEW E, NEW x, x - 1 \in Vers, StepCoversV(E, x, fr, sb, fz, mir, rc, rs)
                 PROVE  StepCoversV(E, x, fr', sb', fz', mir', rc', rs')
        BY DEF StepCovers
    <2>1. fr[x - 1] \subseteq fr'[x - 1] BY <1>fr
    <2>2. \A h \in Honest : h \in fr[x - 1] => \A s \in Sigils : sb'[x - 1][h][s] = sb[x - 1][h][s] BY <1>sb, <1>nf
    <2>3. fz[x - 1] \subseteq fz'[x - 1] BY <1>post
    <2>4. \A m \in Honest : m \in fz[x - 1] => \A s \in Sigils : mir'[x - 1][m][s] = mir[x - 1][m][s] BY <1>post
    <2>5. rc \subseteq rc' /\ rs \subseteq rs' BY <1>cx
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, StepFrame
<1>T. TypeOK'
    <2>1. frz' \in [Honest -> BOOLEAN] BY <1>i, <1>post DEF TypeOK
    <2>2. fr' \in [Vers -> SUBSET Honest] BY <1>i, <1>post, <1>v0 DEF TypeOK
    <2>3. sb' \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]] BY <1>i, <1>post, <1>v0 DEF TypeOK
    <2>4. sd' \in [Vers -> [Honest -> [Sigils -> SUBSET Tids]]] BY <1>i, <1>post, <1>v0 DEF TypeOK
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape' BY <1>i, <1>post DEF VotesShape
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent' BY <1>i, <1>post, <1>hv DEF ContestedSilent
<1>AB. AbstBound' BY <1>i, <1>post DEF AbstBound
<1>OV. OldVotes' BY <1>i, <1>post, <1>hv DEF OldVotes
<1>CV. CurVote' BY <1>i, <1>post, <1>hv, <1>dp DEF CurVote
<1>RD. RelDisc' BY <1>i, <1>hv, <1>dp DEF RelDisc
<1>LO. LogOKC' BY <1>i, <1>post, <1>dp, <1>ns, <1>vd DEF LogOKC
<1>LD. LogDead' BY <1>i, <1>post, <1>dp DEF LogDead
<1>SD. SnapDead'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW s \in Sigils, NEW t \in sd'[v][h][s]
                 PROVE  DeathProof(t)'
        BY DEF SnapDead
    <2>1. CASE v = v0 /\ h = w0 BY <2>1, <1>sd, <1>a, <1>dp, <1>i DEF LogDead
    <2>2. CASE ~(v = v0 /\ h = w0) BY <2>2, <1>sd, <1>dp, <1>i DEF SnapDead
    <2>. QED BY <2>1, <2>2
<1>VL. VoteLogged' BY <1>i, <1>post, <1>hv DEF VoteLogged
<1>FA. FrozenAdv'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, h \in fr'[v] PROVE v \in adv'[h]
        BY DEF FrozenAdv
    <2>1. CASE v = v0 /\ h = w0 BY <2>1, <1>v0, <1>post
    <2>2. CASE ~(v = v0 /\ h = w0) BY <2>2, <1>fr, <1>i, <1>post DEF FrozenAdv
    <2>. QED BY <2>1, <2>2
<1>FS. FrozenStays'
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], w \in fr'[kv'[w]] PROVE frz'[w]
        BY DEF FrozenStays
    <2>1. CASE w = w0 BY <2>1, <1>frz
    <2>2. CASE w # w0
        <3>1. kv[w] \in Vers BY <1>i DEF TypeOK
        <3>2. w \in fr[kv[w]] BY <2>2, <3>1, <1>fr, <1>post
        <3>. QED BY <3>2, <2>2, <1>frz, <1>i, <1>post DEF FrozenStays
    <2>. QED BY <2>1, <2>2
<1>SV. SnapVotes'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW s \in Sigils, NEW g \in Nat,
                        NEW t \in Tids, h \in fr'[v], HV(v, h, s, g, t)'
                 PROVE  <<g, t>> \in sb'[v][h][s]
        BY DEF SnapVotes
    <2>0. HV(v, h, s, g, t) BY <1>hv
    <2>1. CASE v = v0 /\ h = w0
        <3>1. <<g, t>> \in lg[w0][s] BY <2>0, <2>1, <1>a, <1>i DEF VoteLogged
        <3>. QED BY <3>1, <2>1, <1>sb
    <2>2. CASE ~(v = v0 /\ h = w0)
        <3>1. h \in fr[v] BY <2>2, <1>fr
        <3>. QED BY <3>1, <2>0, <2>2, <1>sb, <1>i DEF SnapVotes
    <2>. QED BY <2>1, <2>2
<1>EL. EvLogged' BY <1>i, <1>post DEF EvLogged
<1>SE. SnapEv'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW s \in Sigils, h \in fr'[v]
                 PROVE  hev'[v][h][s] \subseteq sb'[v][h][s]
        BY DEF SnapEv
    <2>1. CASE v = v0 /\ h = w0 BY <2>1, <1>sb, <1>a, <1>i, <1>post DEF EvLogged
    <2>2. CASE ~(v = v0 /\ h = w0)
        <3>1. h \in fr[v] BY <2>2, <1>fr
        <3>. QED BY <3>1, <2>2, <1>sb, <1>i, <1>post DEF SnapEv
    <2>. QED BY <2>1, <2>2
<1>LI. Lin'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in Vers, x \in adv'[w], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(hev'[x][w], x, fr', sb', fz', mir', rc', rs')
        BY DEF Lin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(hev[x][w], x) BY <1>i, <1>post DEF Lin
    <2>. QED BY <2>1, <1>cf, <1>post
<1>VJ. VoteJustC' BY <1>i, <1>hv, <1>nm, <1>ns DEF VoteJustC
<1>SN. SealedNormalC' BY <1>i, <1>sl, <1>ns DEF SealedNormalC
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin'
    <2> SUFFICES ASSUME NEW m \in Honest, NEW x \in Vers, m \in sa'[x], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(mir'[x][m], x, fr', sb', fz', mir', rc', rs')
        BY DEF SLin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(mir[x][m], x) BY <1>i, <1>post DEF SLin
    <2>2. StepCoversV(mir[x][m], x, fr', sb', fz', mir', rc', rs') BY <2>1, <1>cf
    <2>3. \A s \in Sigils : mir[x][m][s] \subseteq mir'[x][m][s] BY <1>post
    <2>. QED BY <2>1, <2>2, <2>3, StepMono
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CAdoptCoreInv ==
    ASSUME BaseC, NEW w0 \in Honest, NEW v0, NEW EBf, NEW EDf, NEW XS, NEW NG,
           AdoptCore(w0, v0, EBf, EDf, XS, NG),
           EBf \in [Sigils -> SUBSET (Nat \X Tids)],
           EDf \in [Sigils -> SUBSET Tids],
           \A s \in Sigils : \A t \in EDf[s] : DeathProof(t),
           StepCovers(EBf, v0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE EB(s) == EBf[s]
           ED(s) == EDf[s]
           O(s)  == Own(w0, s)
           R(s)  == NewRec(EB(s), ED(s), XS[s], O(s), NG[s])
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. /\ v0 \in Vers /\ v0 >= 1 /\ v0 - 1 \in Vers
      /\ w0 \in Members[v0]
      /\ act[w0] => kv[w0] < v0
      /\ XS \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ \A s \in Sigils : \A b \in XS[s] : Sealed(s, b[1], b[2])
      /\ NG \in [Sigils -> Nat]
      /\ \A s \in Sigils : GenOK(EB(s), ED(s), O(s), NG[s])
    BY DEF AdoptCore
<1>post. /\ gen'  = [gen  EXCEPT ![w0] = [s \in Sigils |-> R(s).g]]
         /\ bnd'  = [bnd  EXCEPT ![w0] = [s \in Sigils |-> R(s).t]]
         /\ cand' = [cand EXCEPT ![w0] = [s \in Sigils |-> R(s).c]]
         /\ abst' = [abst EXCEPT ![w0] = [s \in Sigils |-> R(s).a]]
         /\ lg'   = [lg   EXCEPT ![w0] = EBf]
         /\ ld'   = [ld   EXCEPT ![w0] = EDf]
         /\ hev'  = [hev  EXCEPT ![v0][w0] = EBf]
         /\ act'  = [act  EXCEPT ![w0] = TRUE]
         /\ kv'   = [kv   EXCEPT ![w0] = v0]
         /\ adv'  = [adv  EXCEPT ![w0] = @ \cup {v0}]
         /\ frz'  = [frz  EXCEPT ![w0] = FALSE]
         /\ UNCHANGED <<votes, fr, sb, sd, mir, fz, sa>>
    BY DEF AdoptCore
<1>vn. v0 \in Nat BY <1>a, VersType
<1>k1. v0 \notin adv[w0]
    <2>1. CASE act[w0] BY <2>1, <1>a, <1>i, <1>vn, VersType DEF AdvShape, TypeOK
    <2>2. CASE ~act[w0] BY <2>2, <1>i DEF AdvShape
    <2>. QED BY <2>1, <2>2
<1>k2. \A s, g, t : ~HV(v0, w0, s, g, t)
    <2> SUFFICES ASSUME NEW s, NEW g, NEW t, HV(v0, w0, s, g, t) PROVE FALSE OBVIOUS
    <2>1. v0 \in adv[w0] BY VoteFields, <1>i DEF VotesShape, HV
    <2>. QED BY <2>1, <1>k1
<1>k3. w0 \notin fr[v0] BY <1>k1, <1>a, <1>i DEF FrozenAdv
<1>k4. \A s \in Sigils : /\ EB(s) \subseteq Nat \X Tids
                         /\ ED(s) \subseteq Tids
                         /\ O(s) \subseteq Nat \X Tids
    BY <1>i, OwnType
<1>k5. \A s \in Sigils : \A t \in ED(s) : DeathProof(t) OBVIOUS
<1>nr. \A s \in Sigils :
          /\ R(s).g \in Nat
          /\ R(s).t \in Tids \cup {NoTid, Contested}
          /\ R(s).c \in SUBSET (Nat \X Tids)
          /\ R(s).a \in BOOLEAN
          /\ R(s).a => R(s).t \in Tids
          /\ \A b \in EB(s) : \/ b[2] \in ED(s) /\ b[1] < R(s).g
                              \/ b[1] = R(s).g /\ R(s).t = b[2]
                              \/ R(s).t = Contested /\ b \in R(s).c /\ b[1] <= R(s).g
                              \/ /\ b[1] = R(s).g /\ R(s).t \in Tids /\ b[2] \in ED(s)
                                 /\ <<R(s).g, R(s).t>> \in XS[s]
          /\ \A o \in O(s) : \/ R(s).t = Contested
                             \/ o[1] < R(s).g
                             \/ o[1] = R(s).g /\ R(s).t \in Tids /\ (R(s).t = o[2] \/ R(s).a)
    <2> SUFFICES ASSUME NEW s \in Sigils
                 PROVE  /\ R(s).g \in Nat
                        /\ R(s).t \in Tids \cup {NoTid, Contested}
                        /\ R(s).c \in SUBSET (Nat \X Tids)
                        /\ R(s).a \in BOOLEAN
                        /\ R(s).a => R(s).t \in Tids
                        /\ \A b \in EB(s) : \/ b[2] \in ED(s) /\ b[1] < R(s).g
                                            \/ b[1] = R(s).g /\ R(s).t = b[2]
                                            \/ R(s).t = Contested /\ b \in R(s).c /\ b[1] <= R(s).g
                                            \/ /\ b[1] = R(s).g /\ R(s).t \in Tids /\ b[2] \in ED(s)
                                               /\ <<R(s).g, R(s).t>> \in XS[s]
                        /\ \A o \in O(s) : \/ R(s).t = Contested
                                           \/ o[1] < R(s).g
                                           \/ o[1] = R(s).g /\ R(s).t \in Tids /\ (R(s).t = o[2] \/ R(s).a)
        OBVIOUS
    <2>1. EB(s) \in SUBSET (Nat \X Tids) /\ ED(s) \in SUBSET Tids /\ O(s) \in SUBSET (Nat \X Tids)
        BY <1>k4
    <2>2. NG[s] \in Nat /\ GenOK(EB(s), ED(s), O(s), NG[s]) BY <1>a
    <2>. QED BY <2>1, <2>2, NewRecSpec
<1>gen. \A w \in Honest, s \in Sigils : gen'[w][s] = IF w = w0 THEN R(s).g ELSE gen[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>bnd. \A w \in Honest, s \in Sigils : bnd'[w][s] = IF w = w0 THEN R(s).t ELSE bnd[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>cand. \A w \in Honest, s \in Sigils : cand'[w][s] = IF w = w0 THEN R(s).c ELSE cand[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>abst. \A w \in Honest, s \in Sigils : abst'[w][s] = IF w = w0 THEN R(s).a ELSE abst[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>lg. \A w \in Honest, s \in Sigils : lg'[w][s] = IF w = w0 THEN EB(s) ELSE lg[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>ld. \A w \in Honest, s \in Sigils : ld'[w][s] = IF w = w0 THEN ED(s) ELSE ld[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>hev. \A v \in Vers, w \in Honest, s \in Sigils :
           hev'[v][w][s] = IF v = v0 /\ w = w0 THEN EB(s) ELSE hev[v][w][s]
    BY <1>i, <1>post, <1>a DEF TypeOK
<1>act. \A w \in Honest : act'[w] = IF w = w0 THEN TRUE ELSE act[w] BY <1>i, <1>post DEF TypeOK
<1>kv. \A w \in Honest : kv'[w] = IF w = w0 THEN v0 ELSE kv[w] BY <1>i, <1>post DEF TypeOK
<1>adv. \A w \in Honest : adv'[w] = IF w = w0 THEN adv[w0] \cup {v0} ELSE adv[w] BY <1>i, <1>post DEF TypeOK
<1>frz. \A w \in Honest : frz'[w] = IF w = w0 THEN FALSE ELSE frz[w] BY <1>i, <1>post DEF TypeOK
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>post DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>post DEF Sealed
(* Evidence changed only for w0 in v0, where w0 has not voted.              *)
<1>hvo. \A vv \in Vers, xx \in Honest, ss \in Sigils : \A gg, tt :
           Vote(vv, xx, ss, gg, tt) \in votes => hev'[vv][xx][ss] = hev[vv][xx][ss]
    <2> SUFFICES ASSUME NEW vv \in Vers, NEW xx \in Honest, NEW ss \in Sigils, NEW gg, NEW tt,
                        Vote(vv, xx, ss, gg, tt) \in votes
                 PROVE  hev'[vv][xx][ss] = hev[vv][xx][ss]
        OBVIOUS
    <2>1. ~(vv = v0 /\ xx = w0) BY <1>k2 DEF HV
    <2>. QED BY <2>1, <1>hev
<1>nsm. \A s \in Sigils : \A g, t : NSealedS(s, g, t) => NSealedS(s, g, t)'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g, NEW t, NSealedS(s, g, t)
                 PROVE  NSealedS(s, g, t)'
        OBVIOUS
    <2>1. votes \subseteq votes' BY <1>post
    <2>. QED BY <2>1, <1>hvo, NSealedMonoC DEF NSealedS
<1>nmv. \A v \in Vers, w \in Honest, s \in Sigils : \A g, t :
           HV(v, w, s, g, t) => (NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t))
    <2> SUFFICES ASSUME NEW v \in Vers, NEW w \in Honest, NEW s \in Sigils, NEW g, NEW t,
                        HV(v, w, s, g, t)
                 PROVE  NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
        OBVIOUS
    <2>1. hev'[v][w][s] = hev[v][w][s] BY <1>hvo DEF HV
    <2>. QED BY <2>1, <1>post DEF NormalVoteS, NormalVoteC

<1>T. TypeOK'
    <2>1. gen' \in [Honest -> [Sigils -> Nat]] BY <1>i, <1>post, <1>nr DEF TypeOK
    <2>2. bnd' \in [Honest -> [Sigils -> Tids \cup {NoTid, Contested}]] BY <1>i, <1>post, <1>nr DEF TypeOK
    <2>3. cand' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]] BY <1>i, <1>post, <1>nr DEF TypeOK
    <2>4. abst' \in [Honest -> [Sigils -> BOOLEAN]] BY <1>i, <1>post, <1>nr DEF TypeOK
    <2>5. lg' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]] BY <1>i, <1>post, <1>k4 DEF TypeOK
    <2>6. ld' \in [Honest -> [Sigils -> SUBSET Tids]] BY <1>i, <1>post, <1>k4 DEF TypeOK
    <2>7. hev' \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]] BY <1>i, <1>post, <1>k4, <1>a DEF TypeOK
    <2>8. /\ act' \in [Honest -> BOOLEAN]
          /\ kv' \in [Honest -> Vers]
          /\ adv' \in [Honest -> SUBSET Vers]
          /\ frz' \in [Honest -> BOOLEAN]
        BY <1>i, <1>post, <1>a DEF TypeOK
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape'
    <2> SUFFICES ASSUME NEW x \in votes', x.wit \in Honest
                 PROVE  act'[x.wit] /\ x.ver \in adv'[x.wit] /\ x.wit \in Members[x.ver]
        BY DEF VotesShape
    <2>1. x \in votes BY <1>post
    <2>2. act[x.wit] /\ x.ver \in adv[x.wit] /\ x.wit \in Members[x.ver] BY <2>1, <1>i DEF VotesShape
    <2>. QED BY <2>2, <1>act, <1>adv
<1>AS. AdvShape'
    <2> SUFFICES ASSUME NEW w \in Honest
                 PROVE  /\ act'[w] => /\ kv'[w] \in adv'[w]
                                      /\ \A v \in adv'[w] : v <= kv'[w]
                                      /\ w \in Members[kv'[w]]
                        /\ ~act'[w] => adv'[w] = {}
        BY DEF AdvShape
    <2>1. CASE w = w0
        <3>1. \A v \in adv[w0] : v <= v0
            <4>1. CASE act[w0] BY <4>1, <1>a, <1>i, VersType DEF AdvShape, TypeOK
            <4>2. CASE ~act[w0] BY <4>2, <1>i DEF AdvShape
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <2>1, <3>1, <1>act, <1>kv, <1>adv, <1>a, <1>vn
    <2>2. CASE w # w0 BY <2>2, <1>act, <1>kv, <1>adv, <1>i DEF AdvShape
    <2>. QED BY <2>1, <2>2
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], bnd'[w][s] = Contested
                 PROVE  \A g \in Nat, t \in Tids : ~HV(kv[w], w, s, g, t)'
        BY DEF ContestedSilent
    <2>1. CASE w = w0 BY <2>1, <1>kv, <1>hv, <1>k2
    <2>2. CASE w # w0 BY <2>2, <1>act, <1>kv, <1>bnd, <1>hv, <1>i DEF ContestedSilent
    <2>. QED BY <2>1, <2>2
<1>AB. AbstBound'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], abst'[w][s]
                 PROVE  bnd'[w][s] \in Tids
        BY DEF AbstBound
    <2>1. CASE w = w0 BY <2>1, <1>abst, <1>bnd, <1>nr
    <2>2. CASE w # w0 BY <2>2, <1>act, <1>abst, <1>bnd, <1>i DEF AbstBound
    <2>. QED BY <2>1, <2>2
<1>OV. OldVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, act'[w], HV(v, w, s, g, t)', v < kv'[w]
                 PROVE  \/ bnd'[w][s] = Contested
                        \/ g < gen'[w][s]
                        \/ g = gen'[w][s] /\ bnd'[w][s] \in Tids /\ (bnd'[w][s] = t \/ abst'[w][s])
        BY DEF OldVotes
    <2>0. HV(v, w, s, g, t) BY <1>hv
    <2>1. CASE w = w0
        <3>1. <<g, t>> \in O(s) BY <2>0, <2>1, OwnHV DEF HV
        <3>2. \/ R(s).t = Contested
              \/ <<g, t>>[1] < R(s).g
              \/ <<g, t>>[1] = R(s).g /\ R(s).t \in Tids /\ (R(s).t = <<g, t>>[2] \/ R(s).a)
            BY <3>1, <1>nr
        <3>. QED BY <3>2, <2>1, <1>gen, <1>bnd, <1>abst
    <2>2. CASE w # w0 BY <2>0, <2>2, <1>act, <1>kv, <1>gen, <1>bnd, <1>abst, <1>i DEF OldVotes
    <2>. QED BY <2>1, <2>2
<1>CV. CurVote'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  \/ g < gen'[w][s] /\ DeathProof(t)'
                        \/ g = gen'[w][s] /\ bnd'[w][s] = t
        BY DEF CurVote
    <2>1. CASE w = w0 BY <2>1, <1>kv, <1>hv, <1>k2
    <2>2. CASE w # w0
        <3>1. act[w] /\ HV(kv[w], w, s, g, t) BY <2>2, <1>act, <1>kv, <1>hv
        <3>2. \/ g < gen[w][s] /\ DeathProof(t)
              \/ g = gen[w][s] /\ bnd[w][s] = t
            BY <3>1, <1>i DEF CurVote
        <3>. QED BY <3>2, <2>2, <1>gen, <1>bnd, <1>dp
    <2>. QED BY <2>1, <2>2
<1>RD. RelDisc' BY <1>i, <1>hv, <1>dp DEF RelDisc
<1>LO. LogOKC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW b \in lg'[w][s]
                 PROVE  \/ DeathProof(b[2])' /\ b[1] < gen'[w][s]
                        \/ b[1] = gen'[w][s] /\ bnd'[w][s] = b[2]
                        \/ bnd'[w][s] = Contested /\ b \in cand'[w][s] /\ b[1] <= gen'[w][s]
                        \/ /\ b[1] = gen'[w][s] /\ bnd'[w][s] \in Tids /\ DeathProof(b[2])'
                           /\ NSealedS(s, gen[w][s], bnd[w][s])'
                        \/ Void(kv[w], s, b)'
        BY DEF LogOKC
    <2>1. CASE w = w0
        <3>1. b \in EB(s) BY <2>1, <1>lg
        <3>2. \/ b[2] \in ED(s) /\ b[1] < R(s).g
              \/ b[1] = R(s).g /\ R(s).t = b[2]
              \/ R(s).t = Contested /\ b \in R(s).c /\ b[1] <= R(s).g
              \/ /\ b[1] = R(s).g /\ R(s).t \in Tids /\ b[2] \in ED(s)
                 /\ <<R(s).g, R(s).t>> \in XS[s]
            BY <3>1, <1>nr
        <3>3. b[2] \in ED(s) => DeathProof(b[2])' BY <1>k5, <1>dp
        <3>g. gen'[w0][s] = R(s).g /\ bnd'[w0][s] = R(s).t /\ cand'[w0][s] = R(s).c
            BY <1>gen, <1>bnd, <1>cand
        <3>4. CASE /\ b[1] = R(s).g /\ R(s).t \in Tids /\ b[2] \in ED(s)
                   /\ <<R(s).g, R(s).t>> \in XS[s]
            <4>1. Sealed(s, R(s).g, R(s).t) BY <3>4, <1>a
            <4>2. R(s).g \in Nat BY <1>nr
            <4>3. NSealedS(s, R(s).g, R(s).t) BY <4>1, <4>2, <3>4, <1>i DEF SealedNormalC
            <4>4. NSealedC(votes', hev', rc', rs', s, R(s).g, R(s).t) BY <4>3, <1>nsm DEF NSealedS
            <4>5. NSealedS(s, gen[w0][s], bnd[w0][s])' BY <4>4, <3>g DEF NSealedS
            <4>. QED BY <3>4, <3>3, <3>g, <4>5, <2>1
        <3>. QED BY <3>2, <3>3, <3>4, <3>g, <2>1
    <2>2. CASE w # w0
        <3>1. b \in lg[w][s] /\ act[w] BY <2>2, <1>lg, <1>act
        <3>2. \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
              \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
              \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
              \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
                 /\ NSealedS(s, gen[w][s], bnd[w][s])
              \/ Void(kv[w], s, b)
            BY <3>1, <1>i DEF LogOKC
        <3>3. gen'[w][s] = gen[w][s] /\ bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s]
            BY <2>2, <1>gen, <1>bnd, <1>cand
        <3>4. gen[w][s] \in Nat BY <1>i DEF TypeOK
        <3>5. NSealedS(s, gen[w][s], bnd[w][s]) => NSealedS(s, gen[w][s], bnd[w][s])'
            <4>1. NSealedS(s, gen[w][s], bnd[w][s]) => NSealedC(votes', hev', rc', rs', s, gen[w][s], bnd[w][s])
                BY <1>nsm DEF NSealedS
            <4>. QED BY <4>1, <3>3 DEF NSealedS
        <3>. QED BY <3>2, <3>3, <3>5, <1>dp, <1>vd, <1>kv, <2>2
    <2>. QED BY <2>1, <2>2
<1>LD. LogDead'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW t \in ld'[w][s]
                 PROVE  DeathProof(t)'
        BY DEF LogDead
    <2>1. CASE w = w0 BY <2>1, <1>ld, <1>k5, <1>dp
    <2>2. CASE w # w0 BY <2>2, <1>ld, <1>act, <1>dp, <1>i DEF LogDead
    <2>. QED BY <2>1, <2>2
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  <<g, t>> \in lg'[w][s]
        BY DEF VoteLogged
    <2>1. CASE w = w0 BY <2>1, <1>kv, <1>hv, <1>k2
    <2>2. CASE w # w0 BY <2>2, <1>act, <1>kv, <1>lg, <1>hv, <1>i DEF VoteLogged
    <2>. QED BY <2>1, <2>2
<1>FA. FrozenAdv'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, h \in fr'[v] PROVE v \in adv'[h]
        BY DEF FrozenAdv
    <2>1. v \in adv[h] BY <1>post, <1>i DEF FrozenAdv
    <2>. QED BY <2>1, <1>adv
<1>FS. FrozenStays'
    <2> SUFFICES ASSUME NEW w \in Honest, act'[w], w \in fr'[kv'[w]] PROVE frz'[w]
        BY DEF FrozenStays
    <2>1. CASE w = w0 BY <2>1, <1>kv, <1>post, <1>k3
    <2>2. CASE w # w0 BY <2>2, <1>act, <1>kv, <1>frz, <1>post, <1>i DEF FrozenStays
    <2>. QED BY <2>1, <2>2
<1>SV. SnapVotes' BY <1>i, <1>post, <1>hv DEF SnapVotes
<1>EL. EvLogged'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w]
                 PROVE  hev'[kv'[w]][w][s] \subseteq lg'[w][s]
        BY DEF EvLogged
    <2>1. CASE w = w0 BY <2>1, <1>kv, <1>hev, <1>lg, <1>a
    <2>2. CASE w # w0
        <3>1. kv[w] \in Vers /\ act[w] BY <2>2, <1>act, <1>i DEF TypeOK
        <3>2. hev'[kv[w]][w][s] = hev[kv[w]][w][s] BY <3>1, <2>2, <1>hev
        <3>. QED BY <3>1, <3>2, <2>2, <1>kv, <1>lg, <1>i DEF EvLogged
    <2>. QED BY <2>1, <2>2
<1>SE. SnapEv'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW s \in Sigils, h \in fr'[v]
                 PROVE  hev'[v][h][s] \subseteq sb'[v][h][s]
        BY DEF SnapEv
    <2>1. h \in fr[v] /\ sb'[v][h][s] = sb[v][h][s] BY <1>post
    <2>2. ~(v = v0 /\ h = w0) BY <2>1, <1>k3
    <2>. QED BY <2>1, <2>2, <1>hev, <1>i DEF SnapEv
<1>LI. Lin'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in Vers, x \in adv'[w], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(hev'[x][w], x, fr', sb', fz', mir', rc', rs')
        BY DEF Lin, StepCovers
    <2>fr. fr' = fr /\ sb' = sb /\ fz' = fz /\ mir' = mir BY <1>post
    <2>1. CASE w = w0 /\ x = v0
        <3>1. hev'[v0][w0] = EBf BY <1>post, <1>a, <1>i DEF TypeOK
        <3>. QED BY <2>1, <3>1, <2>fr, <1>a, <1>cx DEF StepCovers
    <2>2. CASE ~(w = w0 /\ x = v0)
        <3>1. x \in adv[w] BY <2>2, <1>adv
        <3>2. hev'[x][w] = hev[x][w] BY <2>2, <1>post, <1>a, <1>i DEF TypeOK
        <3>3. x - 1 \in Vers /\ StepCoversV(hev[x][w], x, fr, sb, fz, mir, rc, rs)
            BY <3>1, <1>i DEF Lin, StepCovers
        <3>. QED BY <3>2, <3>3, <2>fr, <1>cx
    <2>. QED BY <2>1, <2>2
<1>VJ. VoteJustC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, HV(v, w, s, g, t)'
                 PROVE  NormalVoteS(v, w, s, g, t)' \/ NSealedS(s, g, t)'
        BY DEF VoteJustC
    <2>1. HV(v, w, s, g, t) BY <1>hv
    <2>2. NormalVoteS(v, w, s, g, t) \/ NSealedS(s, g, t) BY <2>1, <1>i DEF VoteJustC
    <2>. QED BY <2>1, <2>2, <1>nmv, <1>nsm
<1>SN. SealedNormalC'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids, Sealed(s, g, t)'
                 PROVE  NSealedS(s, g, t)'
        BY DEF SealedNormalC
    <2>1. NSealedS(s, g, t) BY <1>sl, <1>i DEF SealedNormalC
    <2>. QED BY <2>1, <1>nsm
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA COldFrame ==
    ASSUME BaseC, rc' = rc, rs' = rs, UNCHANGED <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev>>
    PROVE  /\ VotesShape' /\ AdvShape' /\ NoEquiv' /\ ContestedSilent' /\ AbstBound'
           /\ OldVotes' /\ CurVote' /\ RelDisc' /\ LogOKC' /\ LogDead' /\ SnapDead'
           /\ VoteLogged' /\ FrozenAdv' /\ FrozenStays' /\ SnapVotes' /\ EvLogged'
           /\ SnapEv' /\ VoteJustC' /\ SealedNormalC'
<1>1. /\ votes' = votes /\ act' = act /\ kv' = kv /\ adv' = adv /\ frz' = frz
      /\ gen' = gen /\ bnd' = bnd /\ cand' = cand /\ abst' = abst /\ lg' = lg /\ ld' = ld
      /\ fr' = fr /\ sb' = sb /\ sd' = sd /\ hev' = hev
    OBVIOUS
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv
      /\ VoteJustC /\ SealedNormalC
    BY DEF BaseC
<1>c. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, b : Void(x, s, b)' <=> Void(x, s, b) BY <1>c DEF Void, VoidR, FinalR
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>1 DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>1 DEF HV
<1>ns. \A s, g, t : NSealedS(s, g, t)' <=> NSealedS(s, g, t) BY <1>1, <1>c DEF NSealedS
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
    BY <1>1, <1>c DEF NormalVoteS
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>1 DEF Sealed
<1>VS. VotesShape' BY <1>1, <1>i DEF VotesShape
<1>AS. AdvShape' BY <1>1, <1>i DEF AdvShape
<1>NE. NoEquiv' BY <1>hv, <1>i DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent' BY <1>1, <1>hv, <1>i DEF ContestedSilent
<1>AB. AbstBound' BY <1>1, <1>i DEF AbstBound
<1>OV. OldVotes' BY <1>1, <1>hv, <1>i DEF OldVotes
<1>CV. CurVote' BY <1>1, <1>hv, <1>dp, <1>i DEF CurVote
<1>RD. RelDisc' BY <1>hv, <1>dp, <1>i DEF RelDisc
<1>LO. LogOKC' BY <1>1, <1>dp, <1>ns, <1>vd, <1>i DEF LogOKC
<1>LD. LogDead' BY <1>1, <1>dp, <1>i DEF LogDead
<1>SD. SnapDead' BY <1>1, <1>dp, <1>i DEF SnapDead
<1>VL. VoteLogged' BY <1>1, <1>hv, <1>i DEF VoteLogged
<1>FA. FrozenAdv' BY <1>1, <1>i DEF FrozenAdv
<1>FS. FrozenStays' BY <1>1, <1>i DEF FrozenStays
<1>SV. SnapVotes' BY <1>1, <1>hv, <1>i DEF SnapVotes
<1>EL. EvLogged' BY <1>1, <1>i DEF EvLogged
<1>SE. SnapEv' BY <1>1, <1>i DEF SnapEv
<1>VJ. VoteJustC' BY <1>hv, <1>nm, <1>ns, <1>i DEF VoteJustC
<1>SN. SealedNormalC' BY <1>sl, <1>ns, <1>i DEF SealedNormalC
<1>. QED BY <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD, <1>SD,
            <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>VJ, <1>SN

LEMMA CMirrorAckInv ==
    ASSUME BaseC, NEW m0 \in Honest, NEW v0 \in Vers, NEW s0 \in Sigils, NEW b0 \in Nat \X Tids,
           MirrorAck(m0, v0, s0, b0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1>i. /\ TypeOK /\ Lin /\ FenceShape /\ MirVotes /\ SLin BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. m0 \in Committee[v0] /\ m0 \notin fz[v0] BY DEF MirrorAck
<1>post. /\ mir' = [mir EXCEPT ![v0][m0][s0] = @ \cup {b0}]
         /\ UNCHANGED <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, fz, sa>>
    BY DEF MirrorAck
<1>mir. \A v \in Vers, m \in Honest, s \in Sigils :
          mir'[v][m][s] = IF v = v0 /\ m = m0 /\ s = s0 THEN mir[v][m][s] \cup {b0} ELSE mir[v][m][s]
    BY <1>i, <1>post DEF TypeOK
<1>grow. \A v \in Vers, m \in Honest, s \in Sigils : mir[v][m][s] \subseteq mir'[v][m][s] BY <1>mir
<1>cf. \A E1, x : (x - 1 \in Vers /\ StepCovers(E1, x)) => StepCoversV(E1, x, fr', sb', fz', mir', rc', rs')
    <2> SUFFICES ASSUME NEW E, NEW x, x - 1 \in Vers, StepCoversV(E, x, fr, sb, fz, mir, rc, rs)
                 PROVE  StepCoversV(E, x, fr', sb', fz', mir', rc', rs')
        BY DEF StepCovers
    <2>1. fr[x - 1] \subseteq fr'[x - 1] BY <1>post
    <2>2. \A h \in Honest : h \in fr[x - 1] => \A s \in Sigils : sb'[x - 1][h][s] = sb[x - 1][h][s] BY <1>post
    <2>3. fz[x - 1] \subseteq fz'[x - 1] BY <1>post
    <2>4. \A m \in Honest : m \in fz[x - 1] => \A s \in Sigils : mir'[x - 1][m][s] = mir[x - 1][m][s] BY <1>mir, <1>a
    <2>5. rc \subseteq rc' /\ rs \subseteq rs' BY <1>cx
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, StepFrame
<1>old. /\ VotesShape' /\ AdvShape' /\ NoEquiv' /\ ContestedSilent' /\ AbstBound'
        /\ OldVotes' /\ CurVote' /\ RelDisc' /\ LogOKC' /\ LogDead' /\ SnapDead'
        /\ VoteLogged' /\ FrozenAdv' /\ FrozenStays' /\ SnapVotes' /\ EvLogged'
        /\ SnapEv' /\ VoteJustC' /\ SealedNormalC'
    BY <1>post, <1>cx, COldFrame
<1>T. TypeOK'
    <2>1. mir' \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]]
        <3>1. mir \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]] BY <1>i DEF TypeOK
        <3>2. mir[v0][m0][s0] \cup {b0} \in SUBSET (Nat \X Tids) BY <3>1
        <3>3. mir' = [mir EXCEPT ![v0][m0][s0] = mir[v0][m0][s0] \cup {b0}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except3
    <2>. QED BY <2>1, <1>i, <1>post DEF TypeOK
<1>LI. Lin'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in Vers, x \in adv'[w], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(hev'[x][w], x, fr', sb', fz', mir', rc', rs')
        BY DEF Lin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(hev[x][w], x) BY <1>i, <1>post DEF Lin
    <2>. QED BY <2>1, <1>cf, <1>post
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW v \in Vers, NEW s \in Sigils, NEW g \in Nat,
                        NEW t \in Tids, HV(v, w, s, g, t)', HasSucc(v)
                 PROVE  MirQV(mir', v, s, g, t)
        BY DEF MirVotes, MirQ
    <2>1. MirQV(mir, v, s, g, t) BY <1>i, <1>post DEF MirVotes, MirQ, HV
    <2>2. \A m \in Honest : <<g, t>> \in mir[v][m][s] => <<g, t>> \in mir'[v][m][s] BY <1>grow
    <2>. QED BY <2>1, <2>2, MirQMono
<1>SY. SLin'
    <2> SUFFICES ASSUME NEW m \in Honest, NEW x \in Vers, m \in sa'[x], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(mir'[x][m], x, fr', sb', fz', mir', rc', rs')
        BY DEF SLin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(mir[x][m], x) BY <1>i, <1>post DEF SLin
    <2>2. StepCoversV(mir[x][m], x, fr', sb', fz', mir', rc', rs') BY <2>1, <1>cf
    <2>3. \A s \in Sigils : mir[x][m][s] \subseteq mir'[x][m][s] BY <1>grow
    <2>. QED BY <2>1, <2>2, <2>3, StepMono
<1>. QED BY <1>old, <1>T, <1>LI, <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CFenceInv ==
    ASSUME BaseC, NEW m0 \in Honest, NEW v0 \in Vers, Fence(m0, v0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1>i. /\ TypeOK /\ Lin /\ FenceShape /\ MirVotes /\ SLin BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. m0 \in Committee[v0] /\ m0 \in sa[v0] BY DEF Fence
<1>post. /\ fz' = [fz EXCEPT ![v0] = @ \cup {m0}]
         /\ UNCHANGED <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, mir, sa>>
    BY DEF Fence
<1>fz. \A v \in Vers : fz'[v] = IF v = v0 THEN fz[v] \cup {m0} ELSE fz[v] BY <1>i, <1>post DEF TypeOK
<1>cf. \A E1, x : (x - 1 \in Vers /\ StepCovers(E1, x)) => StepCoversV(E1, x, fr', sb', fz', mir', rc', rs')
    <2> SUFFICES ASSUME NEW E, NEW x, x - 1 \in Vers, StepCoversV(E, x, fr, sb, fz, mir, rc, rs)
                 PROVE  StepCoversV(E, x, fr', sb', fz', mir', rc', rs')
        BY DEF StepCovers
    <2>1. fr[x - 1] \subseteq fr'[x - 1] BY <1>post
    <2>2. \A h \in Honest : h \in fr[x - 1] => \A s \in Sigils : sb'[x - 1][h][s] = sb[x - 1][h][s] BY <1>post
    <2>3. fz[x - 1] \subseteq fz'[x - 1] BY <1>fz
    <2>4. \A m \in Honest : m \in fz[x - 1] => \A s \in Sigils : mir'[x - 1][m][s] = mir[x - 1][m][s] BY <1>post
    <2>5. rc \subseteq rc' /\ rs \subseteq rs' BY <1>cx
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, StepFrame
<1>old. /\ VotesShape' /\ AdvShape' /\ NoEquiv' /\ ContestedSilent' /\ AbstBound'
        /\ OldVotes' /\ CurVote' /\ RelDisc' /\ LogOKC' /\ LogDead' /\ SnapDead'
        /\ VoteLogged' /\ FrozenAdv' /\ FrozenStays' /\ SnapVotes' /\ EvLogged'
        /\ SnapEv' /\ VoteJustC' /\ SealedNormalC'
    BY <1>post, <1>cx, COldFrame
<1>T. TypeOK'
    <2>1. fz' \in [Vers -> SUBSET Honest] BY <1>i, <1>post DEF TypeOK
    <2>. QED BY <2>1, <1>i, <1>post DEF TypeOK
<1>LI. Lin'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in Vers, x \in adv'[w], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(hev'[x][w], x, fr', sb', fz', mir', rc', rs')
        BY DEF Lin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(hev[x][w], x) BY <1>i, <1>post DEF Lin
    <2>. QED BY <2>1, <1>cf, <1>post
<1>FN. FenceShape'
    <2> SUFFICES ASSUME NEW v \in Vers PROVE fz'[v] \subseteq sa'[v] BY DEF FenceShape
    <2>. QED BY <1>fz, <1>a, <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>post DEF MirVotes, MirQ, HV
<1>SY. SLin'
    <2> SUFFICES ASSUME NEW m \in Honest, NEW x \in Vers, m \in sa'[x], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(mir'[x][m], x, fr', sb', fz', mir', rc', rs')
        BY DEF SLin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(mir[x][m], x) BY <1>i, <1>post DEF SLin
    <2>2. StepCoversV(mir[x][m], x, fr', sb', fz', mir', rc', rs') BY <2>1, <1>cf
    <2>3. \A s \in Sigils : mir[x][m][s] \subseteq mir'[x][m][s] BY <1>post
    <2>. QED BY <2>1, <2>2, <2>3, StepMono
<1>. QED BY <1>old, <1>T, <1>LI, <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CStandbyCoreInv ==
    ASSUME BaseC, NEW m0 \in Honest, NEW v0 \in Vers, NEW E, StandbyCore(m0, v0, E),
           E \in [Sigils -> SUBSET (Nat \X Tids)],
           v0 # 0 => v0 - 1 \in Vers /\ StepCovers(E, v0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1>i. /\ TypeOK /\ Lin /\ FenceShape /\ MirVotes /\ SLin BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. m0 \in Committee[v0] /\ m0 \notin sa[v0] BY DEF StandbyCore
<1>post. /\ mir' = [mir EXCEPT ![v0][m0] = [s \in Sigils |-> mir[v0][m0][s] \cup E[s]]]
         /\ sa'  = [sa  EXCEPT ![v0] = @ \cup {m0}]
         /\ UNCHANGED <<votes, act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, fz>>
    BY DEF StandbyCore
<1>nf. m0 \notin fz[v0] BY <1>a, <1>i DEF FenceShape
<1>mir. \A v \in Vers, m \in Honest, s \in Sigils :
          mir'[v][m][s] = IF v = v0 /\ m = m0 THEN mir[v][m][s] \cup E[s] ELSE mir[v][m][s]
    BY <1>i, <1>post DEF TypeOK
<1>sa. \A v \in Vers : sa'[v] = IF v = v0 THEN sa[v] \cup {m0} ELSE sa[v] BY <1>i, <1>post DEF TypeOK
<1>grow. \A v \in Vers, m \in Honest, s \in Sigils : mir[v][m][s] \subseteq mir'[v][m][s] BY <1>mir
<1>cf. \A E1, x : (x - 1 \in Vers /\ StepCovers(E1, x)) => StepCoversV(E1, x, fr', sb', fz', mir', rc', rs')
    <2> SUFFICES ASSUME NEW E1, NEW x, x - 1 \in Vers, StepCoversV(E1, x, fr, sb, fz, mir, rc, rs)
                 PROVE  StepCoversV(E1, x, fr', sb', fz', mir', rc', rs')
        BY DEF StepCovers
    <2>1. fr[x - 1] \subseteq fr'[x - 1] BY <1>post
    <2>2. \A h \in Honest : h \in fr[x - 1] => \A s \in Sigils : sb'[x - 1][h][s] = sb[x - 1][h][s] BY <1>post
    <2>3. fz[x - 1] \subseteq fz'[x - 1] BY <1>post
    <2>4. \A m \in Honest : m \in fz[x - 1] => \A s \in Sigils : mir'[x - 1][m][s] = mir[x - 1][m][s] BY <1>mir, <1>nf
    <2>5. rc \subseteq rc' /\ rs \subseteq rs' BY <1>cx
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, StepFrame
<1>old. /\ VotesShape' /\ AdvShape' /\ NoEquiv' /\ ContestedSilent' /\ AbstBound'
        /\ OldVotes' /\ CurVote' /\ RelDisc' /\ LogOKC' /\ LogDead' /\ SnapDead'
        /\ VoteLogged' /\ FrozenAdv' /\ FrozenStays' /\ SnapVotes' /\ EvLogged'
        /\ SnapEv' /\ VoteJustC' /\ SealedNormalC'
    BY <1>post, <1>cx, COldFrame
<1>T. TypeOK'
    <2>1. mir' \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]]
        <3> DEFINE nm == [s \in Sigils |-> mir[v0][m0][s] \cup E[s]]
        <3>1. mir \in [Vers -> [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]] BY <1>i DEF TypeOK
        <3>2. nm \in [Sigils -> SUBSET (Nat \X Tids)] BY <3>1
        <3>3. mir' = [mir EXCEPT ![v0][m0] = nm] BY <1>post
        <3> HIDE DEF nm
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>2. sa' \in [Vers -> SUBSET Honest] BY <1>i, <1>post DEF TypeOK
    <2>. QED BY <2>1, <2>2, <1>i, <1>post DEF TypeOK
<1>LI. Lin'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in Vers, x \in adv'[w], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(hev'[x][w], x, fr', sb', fz', mir', rc', rs')
        BY DEF Lin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(hev[x][w], x) BY <1>i, <1>post DEF Lin
    <2>. QED BY <2>1, <1>cf, <1>post
<1>FN. FenceShape' BY <1>sa, <1>i, <1>post DEF FenceShape
<1>MV. MirVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW v \in Vers, NEW s \in Sigils, NEW g \in Nat,
                        NEW t \in Tids, HV(v, w, s, g, t)', HasSucc(v)
                 PROVE  MirQV(mir', v, s, g, t)
        BY DEF MirVotes, MirQ
    <2>1. MirQV(mir, v, s, g, t) BY <1>i, <1>post DEF MirVotes, MirQ, HV
    <2>2. \A m \in Honest : <<g, t>> \in mir[v][m][s] => <<g, t>> \in mir'[v][m][s] BY <1>grow
    <2>. QED BY <2>1, <2>2, MirQMono
<1>SY. SLin'
    <2> SUFFICES ASSUME NEW m \in Honest, NEW x \in Vers, m \in sa'[x], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(mir'[x][m], x, fr', sb', fz', mir', rc', rs')
        BY DEF SLin, StepCovers
    <2>1. CASE x = v0 /\ m = m0
        <3>1. x - 1 \in Vers /\ StepCovers(E, x) BY <2>1
        <3>2. StepCoversV(E, x, fr', sb', fz', mir', rc', rs') BY <3>1, <1>cf
        <3>3. \A s \in Sigils : E[s] \subseteq mir'[x][m][s] BY <2>1, <1>mir
        <3>. QED BY <3>1, <3>2, <3>3, StepMono
    <2>2. CASE ~(x = v0 /\ m = m0)
        <3>0. m \in sa[x] BY <2>2, <1>sa
        <3>1. x - 1 \in Vers /\ StepCovers(mir[x][m], x) BY <3>0, <1>i DEF SLin
        <3>2. StepCoversV(mir[x][m], x, fr', sb', fz', mir', rc', rs') BY <3>1, <1>cf
        <3>3. \A s \in Sigils : mir[x][m][s] \subseteq mir'[x][m][s] BY <1>grow
        <3>. QED BY <3>1, <3>2, <3>3, StepMono
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>old, <1>T, <1>LI, <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CByzVoteInv ==
    ASSUME BaseC, NEW b \in Byz, NEW v1 \in Vers, NEW s1 \in Sigils, NEW g1 \in Nat, NEW t1 \in Tids,
           ByzVote(b, v1, s1, g1, t1),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE bv == Vote(v1, b, s1, g1, t1)
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>post. /\ votes' = votes \cup {bv}
         /\ UNCHANGED <<act, kv, adv, frz, gen, bnd, cand, abst, lg, ld, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF ByzVote
<1>nb. b \notin Honest BY HonestByzDisjoint
<1>hv. \A v, w, s, g, t : w \in Honest => (HV(v, w, s, g, t)' <=> HV(v, w, s, g, t))
    <2> SUFFICES ASSUME NEW v, NEW w, NEW s, NEW g, NEW t, w \in Honest
                 PROVE  HV(v, w, s, g, t)' <=> HV(v, w, s, g, t)
        OBVIOUS
    <2>1. Vote(v, w, s, g, t) # bv BY <1>nb, VoteEq
    <2>. QED BY <2>1, <1>post DEF HV
<1>sub. votes \subseteq votes' BY <1>post
<1>dp. \A t : DeathProof(t) => DeathProof(t)' BY <1>sub, DeathMonotone DEF DeathProof
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t) => NormalVoteS(v, w, s, g, t)'
    BY <1>post, <1>cx, <1>dp DEF NormalVoteS, NormalVoteC, DeathProof, VoidR, FinalR
<1>nsm. \A s \in Sigils : \A g, t : NSealedS(s, g, t) => NSealedS(s, g, t)'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g, NEW t, NSealedS(s, g, t)
                 PROVE  NSealedS(s, g, t)'
        OBVIOUS
    <2>1. \A vv \in Vers, xx \in Honest, ss \in Sigils : \A gg, tt :
             Vote(vv, xx, ss, gg, tt) \in votes => hev'[vv][xx][ss] = hev[vv][xx][ss]
        BY <1>post
    <2>. QED BY <2>1, <1>sub, NSealedMonoC DEF NSealedS
<1>T. TypeOK'
    <2>1. bv \in [ver : Vers, wit : Witnesses, sgl : Sigils, gnr : Nat, trn : Tids]
        BY DEF Vote, Witnesses
    <2>. QED BY <2>1, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape'
    <2> SUFFICES ASSUME NEW x \in votes', x.wit \in Honest
                 PROVE  act'[x.wit] /\ x.ver \in adv'[x.wit] /\ x.wit \in Members[x.ver]
        BY DEF VotesShape
    <2>1. x # bv BY <1>nb, VoteFields
    <2>. QED BY <2>1, <1>i, <1>post DEF VotesShape
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent' BY <1>i, <1>post, <1>hv DEF ContestedSilent
<1>AB. AbstBound' BY <1>i, <1>post DEF AbstBound
<1>OV. OldVotes' BY <1>i, <1>post, <1>hv DEF OldVotes
<1>CV. CurVote' BY <1>i, <1>post, <1>hv, <1>dp DEF CurVote
<1>RD. RelDisc' BY <1>i, <1>hv, <1>dp DEF RelDisc
<1>LO. LogOKC' BY <1>i, <1>post, <1>dp, <1>nsm, <1>vd DEF LogOKC, TypeOK
<1>LD. LogDead' BY <1>i, <1>post, <1>dp DEF LogDead
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged' BY <1>i, <1>post, <1>hv DEF VoteLogged
<1>FA. FrozenAdv' BY <1>i, <1>post DEF FrozenAdv
<1>FS. FrozenStays' BY <1>i, <1>post DEF FrozenStays
<1>SV. SnapVotes' BY <1>i, <1>post, <1>hv DEF SnapVotes
<1>EL. EvLogged' BY <1>i, <1>post DEF EvLogged
<1>SE. SnapEv' BY <1>i, <1>post DEF SnapEv
<1>LI. Lin' BY <1>i, <1>post, <1>cx DEF Lin, StepCovers
<1>VJ. VoteJustC' BY <1>i, <1>hv, <1>nm, <1>nsm DEF VoteJustC
<1>SN. SealedNormalC'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids, Sealed(s, g, t)'
                 PROVE  NSealedS(s, g, t)'
        BY DEF SealedNormalC
    <2>1. CASE NSealedS(s, g, t) BY <2>1, <1>nsm
    <2>2. CASE ~NSealedS(s, g, t)
        <3>1. PICK v \in Vers : SealedInV(votes', v, s, g, t) BY DEF Sealed, SealedV
        <3> DEFINE Q == VotersV(votes', v, s, g, t)
        <3>2. Q \subseteq Members[v] /\ Cardinality(Q) >= Quorum[v] BY <3>1 DEF VotersV, SealedInV
        <3>3. \A x \in Q : Vote(v, x, s, g, t) \in votes' BY DEF VotersV
        <3>4. \A x \in Q : x \in Honest => NormalVoteC(votes', hev', rc', rs', v, x, s, g, t)
            <4> SUFFICES ASSUME NEW x \in Q, x \in Honest
                         PROVE  NormalVoteC(votes', hev', rc', rs', v, x, s, g, t)
                OBVIOUS
            <4>1. HV(v, x, s, g, t) BY <3>3, <1>hv DEF HV
            <4>2. NormalVoteS(v, x, s, g, t) \/ NSealedS(s, g, t) BY <4>1, <1>i DEF VoteJustC
            <4>. QED BY <4>2, <2>2, <1>nm DEF NormalVoteS
        <3>5. NormalQuorumC(votes', hev', rc', rs', v, Q, s, g, t) BY <3>2, <3>3, <3>4 DEF NormalQuorumC
        <3>. QED BY <3>5, <3>2 DEF NSealedS, NSealedC
    <2>. QED BY <2>1, <2>2
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CVoteAdv ==
    ASSUME BaseC, NEW v, NEW w \in Honest, NEW s, NEW g, NEW t, HV(v, w, s, g, t)
    PROVE  v \in adv[w]
BY VoteFields DEF BaseC, VotesShape, HV
(* ==============  evidence, ADOPT and STANDBY of the base state  ========= *)
(* The evidence of a rotation covers the version before: it is the quorum's *)
(* snapshots, less entries that are Void.                                   *)
LEMMA EvBStep ==
    ASSUME NEW v0 \in Vers, v0 - 1 \in Vers, NEW F0, NEW XB, NEW D,
           F0 \subseteq Members[v0 - 1], Cardinality(F0) >= Quorum[v0 - 1],
           F0 \cap Honest \subseteq fr[v0 - 1], DropOK(v0, D)
    PROVE  StepCovers([s \in Sigils |-> EvB(v0 - 1, F0, XB, s) \ D[s]], v0)
<1> DEFINE E == [s \in Sigils |-> EvB(v0 - 1, F0, XB, s) \ D[s]]
<1>1. \A h \in F0 \cap Honest, s \in Sigils : \A b \in sb[v0 - 1][h][s] :
          b \in E[s] \/ VoidR(rc, rs, v0, s, b)
    <2> SUFFICES ASSUME NEW h \in F0 \cap Honest, NEW s \in Sigils, NEW b \in sb[v0 - 1][h][s]
                 PROVE  b \in E[s] \/ VoidR(rc, rs, v0, s, b)
        OBVIOUS
    <2>1. b \in EvB(v0 - 1, F0, XB, s) BY DEF EvB
    <2>2. CASE b \in D[s] BY <2>2 DEF DropOK, Void
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1 DEF StepCovers, StepCoversV

LEMMA EvMStep ==
    ASSUME NEW v0 \in Vers, v0 - 1 \in Vers, NEW T0, NEW XB, NEW D,
           HasSucc(v0 - 1), T0 \subseteq Committee[v0 - 1], Cardinality(T0) >= KQuorum[v0 - 1],
           T0 \cap Honest \subseteq fz[v0 - 1], DropOK(v0, D)
    PROVE  StepCovers([s \in Sigils |-> EvM(v0 - 1, T0, XB, s) \ D[s]], v0)
<1> DEFINE E == [s \in Sigils |-> EvM(v0 - 1, T0, XB, s) \ D[s]]
<1>1. \A m \in T0 \cap Honest, s \in Sigils : \A b \in mir[v0 - 1][m][s] :
          b \in E[s] \/ VoidR(rc, rs, v0, s, b)
    <2> SUFFICES ASSUME NEW m \in T0 \cap Honest, NEW s \in Sigils, NEW b \in mir[v0 - 1][m][s]
                 PROVE  b \in E[s] \/ VoidR(rc, rs, v0, s, b)
        OBVIOUS
    <2>1. b \in EvM(v0 - 1, T0, XB, s) BY DEF EvM
    <2>2. CASE b \in D[s] BY <2>2 DEF DropOK, Void
    <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1 DEF StepCovers, StepCoversV

LEMMA AdoptBase ==
    ASSUME BaseC, NEW w0 \in Honest, NEW v0, NEW F0, NEW XB, NEW XD, NEW XS, NEW NG, NEW D, NEW E,
           CAdopt(w0, v0, F0, XB, XD, XS, NG, D, E)
    PROVE  BaseC'
<1> DEFINE EBf == [s \in Sigils |-> EvB(v0 - 1, F0, XB, s) \ D[s]]
           EDf == [s \in Sigils |-> EvD(v0 - 1, F0, XD, s)]
<1>a. /\ v0 \in Vers /\ v0 >= 1 /\ v0 - 1 \in Vers
      /\ F0 \subseteq Members[v0 - 1]
      /\ Cardinality(F0) >= Quorum[v0 - 1]
      /\ F0 \cap Honest \subseteq fr[v0 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ XD \in [Sigils -> SUBSET Tids]
      /\ \A s \in Sigils : \A t \in XD[s] : DeathProof(t)
      /\ DropOK(v0, D)
      /\ AdoptCore(w0, v0, EBf, EDf, XS, NG)
      /\ rc' = rc /\ rs' = rs
    BY DEF CAdopt
<1>0. [s \in Sigils |-> EvB(v0 - 1, F0, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
    BY <1>a, CEvBType
<1>1. EBf \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>0
<1>2. /\ EDf \in [Sigils -> SUBSET Tids]
      /\ \A s \in Sigils : \A t \in EvD(v0 - 1, F0, XD, s) : t \in Tids /\ DeathProof(t)
    BY <1>a, CEvDType
<1>3. \A s \in Sigils : \A t \in EDf[s] : DeathProof(t) BY <1>2
<1>4. StepCovers(EBf, v0) BY <1>a, EvBStep
<1>. QED BY <1>a, <1>1, <1>2, <1>3, <1>4, CAdoptCoreInv

LEMMA AdoptSBase ==
    ASSUME BaseC, NEW w0 \in Honest, NEW v0, NEW T0, NEW XB, NEW XD, NEW XS, NEW NG, NEW D, NEW E,
           CAdoptS(w0, v0, T0, XB, XD, XS, NG, D, E)
    PROVE  BaseC'
<1> DEFINE EMf == [s \in Sigils |-> EvM(v0 - 1, T0, XB, s) \ D[s]]
<1>a. /\ v0 \in Vers /\ v0 >= 1 /\ v0 - 1 \in Vers
      /\ HasSucc(v0 - 1)
      /\ T0 \subseteq Committee[v0 - 1]
      /\ Cardinality(T0) >= KQuorum[v0 - 1]
      /\ T0 \cap Honest \subseteq fz[v0 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ XD \in [Sigils -> SUBSET Tids]
      /\ \A s \in Sigils : \A t \in XD[s] : DeathProof(t)
      /\ DropOK(v0, D)
      /\ AdoptCore(w0, v0, EMf, XD, XS, NG)
      /\ rc' = rc /\ rs' = rs
    BY DEF CAdoptS
<1>0. [s \in Sigils |-> EvM(v0 - 1, T0, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
    BY <1>a, CEvMType
<1>1. EMf \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>0
<1>2. StepCovers(EMf, v0) BY <1>a, EvMStep
<1>. QED BY <1>a, <1>1, <1>2, CAdoptCoreInv

LEMMA Standby0Base ==
    ASSUME BaseC, NEW m0 \in Honest, NEW XB, CStandby0(m0, XB)
    PROVE  BaseC'
<1>a. 0 \in Vers /\ XB \in [Sigils -> SUBSET (Nat \X Tids)] /\ StandbyCore(m0, 0, XB)
      /\ rc' = rc /\ rs' = rs
    BY DEF CStandby0, Standby0, cx
<1>. QED BY <1>a, CStandbyCoreInv

LEMMA StandbyRBase ==
    ASSUME BaseC, NEW m0 \in Honest, NEW v0, NEW F0, NEW XB, NEW D, NEW E,
           CStandbyR(m0, v0, F0, XB, D, E)
    PROVE  BaseC'
<1> DEFINE EBf == [s \in Sigils |-> EvB(v0 - 1, F0, XB, s) \ D[s]]
<1>a. /\ v0 \in Vers /\ v0 >= 1 /\ v0 - 1 \in Vers
      /\ F0 \subseteq Members[v0 - 1]
      /\ Cardinality(F0) >= Quorum[v0 - 1]
      /\ F0 \cap Honest \subseteq fr[v0 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ DropOK(v0, D)
      /\ StandbyCore(m0, v0, EBf)
      /\ rc' = rc /\ rs' = rs
    BY DEF CStandbyR
<1>0. [s \in Sigils |-> EvB(v0 - 1, F0, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
    BY <1>a, CEvBType
<1>1. EBf \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>0
<1>2. StepCovers(EBf, v0) BY <1>a, EvBStep
<1>. QED BY <1>a, <1>1, <1>2, CStandbyCoreInv

LEMMA StandbySBase ==
    ASSUME BaseC, NEW m0 \in Honest, NEW v0, NEW T0, NEW XB, NEW D, NEW E,
           CStandbyS(m0, v0, T0, XB, D, E)
    PROVE  BaseC'
<1> DEFINE EMf == [s \in Sigils |-> EvM(v0 - 1, T0, XB, s) \ D[s]]
<1>a. /\ v0 \in Vers /\ v0 >= 1 /\ v0 - 1 \in Vers
      /\ HasSucc(v0 - 1)
      /\ T0 \subseteq Committee[v0 - 1]
      /\ Cardinality(T0) >= KQuorum[v0 - 1]
      /\ T0 \cap Honest \subseteq fz[v0 - 1]
      /\ XB \in [Sigils -> SUBSET (Nat \X Tids)]
      /\ DropOK(v0, D)
      /\ StandbyCore(m0, v0, EMf)
      /\ rc' = rc /\ rs' = rs
    BY DEF CStandbyS
<1>0. [s \in Sigils |-> EvM(v0 - 1, T0, XB, s)] \in [Sigils -> SUBSET (Nat \X Tids)]
    BY <1>a, CEvMType
<1>1. EMf \in [Sigils -> SUBSET (Nat \X Tids)] BY <1>0
<1>2. StepCovers(EMf, v0) BY <1>a, EvMStep
<1>. QED BY <1>a, <1>1, <1>2, CStandbyCoreInv

(* Only receipts may be added (Store, Receipt) -- or nothing at all.        *)
LEMMA GrowInv ==
    ASSUME BaseC, UNCHANGED vars, rc \subseteq rc', rs \subseteq rs'
    PROVE  BaseC'
<1>1. /\ votes' = votes /\ act' = act /\ kv' = kv /\ adv' = adv /\ frz' = frz
      /\ gen' = gen /\ bnd' = bnd /\ cand' = cand /\ abst' = abst /\ lg' = lg /\ ld' = ld
      /\ fr' = fr /\ sb' = sb /\ sd' = sd /\ hev' = hev
      /\ mir' = mir /\ fz' = fz /\ sa' = sa
    BY DEF vars
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>1 DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>1 DEF HV
<1>vd. \A x, s, b : Void(x, s, b) => Void(x, s, b)' BY DEF Void, VoidR, FinalR
<1>ns. \A s \in Sigils : \A g, t : NSealedS(s, g, t) => NSealedS(s, g, t)'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g, NEW t, NSealedC(votes, hev, rc, rs, s, g, t)
                 PROVE  NSealedC(votes', hev', rc', rs', s, g, t)
        BY DEF NSealedS
    <2>1. \A vv \in Vers, xx \in Honest, ss \in Sigils : \A gg, tt :
             Vote(vv, xx, ss, gg, tt) \in votes => hev'[vv][xx][ss] = hev[vv][xx][ss]
        BY <1>1
    <2>2. votes \subseteq votes' BY <1>1
    <2>. QED BY <2>1, <2>2, NSealedMonoC
<1>vr. \A x, s, b : VoidR(rc, rs, x, s, b) => VoidR(rc', rs', x, s, b) BY DEF VoidR, FinalR
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t) => NormalVoteS(v, w, s, g, t)'
    <2> SUFFICES ASSUME NEW v, NEW w, NEW s, NEW g, NEW t, NormalVoteC(votes, hev, rc, rs, v, w, s, g, t)
                 PROVE  NormalVoteC(votes', hev', rc', rs', v, w, s, g, t)
        BY DEF NormalVoteS
    <2>1. votes' = votes /\ hev' = hev BY <1>1
    <2>. QED BY <2>1, <1>vr DEF NormalVoteC
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>1 DEF Sealed
<1>T. TypeOK' BY <1>1, <1>i DEF TypeOK
<1>VS. VotesShape' BY <1>1, <1>i DEF VotesShape
<1>AS. AdvShape' BY <1>1, <1>i DEF AdvShape
<1>NE. NoEquiv' BY <1>hv, <1>i DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent' BY <1>1, <1>hv, <1>i DEF ContestedSilent
<1>AB. AbstBound' BY <1>1, <1>i DEF AbstBound
<1>OV. OldVotes' BY <1>1, <1>hv, <1>i DEF OldVotes
<1>CV. CurVote' BY <1>1, <1>hv, <1>dp, <1>i DEF CurVote
<1>RD. RelDisc' BY <1>hv, <1>dp, <1>i DEF RelDisc
<1>LO. LogOKC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW b \in lg'[w][s]
                 PROVE  \/ DeathProof(b[2])' /\ b[1] < gen'[w][s]
                        \/ b[1] = gen'[w][s] /\ bnd'[w][s] = b[2]
                        \/ bnd'[w][s] = Contested /\ b \in cand'[w][s] /\ b[1] <= gen'[w][s]
                        \/ /\ b[1] = gen'[w][s] /\ bnd'[w][s] \in Tids /\ DeathProof(b[2])'
                           /\ NSealedS(s, gen[w][s], bnd[w][s])'
                        \/ Void(kv[w], s, b)'
        BY DEF LogOKC
    <2>1. \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
          \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
          \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
          \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
             /\ NSealedS(s, gen[w][s], bnd[w][s])
          \/ Void(kv[w], s, b)
        BY <1>1, <1>i DEF LogOKC
    <2>. QED BY <2>1, <1>1, <1>dp, <1>vd, <1>ns
<1>LD. LogDead' BY <1>1, <1>dp, <1>i DEF LogDead
<1>SD. SnapDead' BY <1>1, <1>dp, <1>i DEF SnapDead
<1>VL. VoteLogged' BY <1>1, <1>hv, <1>i DEF VoteLogged
<1>FA. FrozenAdv' BY <1>1, <1>i DEF FrozenAdv
<1>FS. FrozenStays' BY <1>1, <1>i DEF FrozenStays
<1>SV. SnapVotes' BY <1>1, <1>hv, <1>i DEF SnapVotes
<1>EL. EvLogged' BY <1>1, <1>i DEF EvLogged
<1>SE. SnapEv' BY <1>1, <1>i DEF SnapEv
<1>cf. \A E, x : StepCovers(E, x) => StepCoversV(E, x, fr', sb', fz', mir', rc', rs')
    <2> SUFFICES ASSUME NEW E, NEW x, StepCoversV(E, x, fr, sb, fz, mir, rc, rs)
                 PROVE  StepCoversV(E, x, fr', sb', fz', mir', rc', rs')
        BY DEF StepCovers
    <2>1. fr[x - 1] \subseteq fr'[x - 1] BY <1>1
    <2>2. \A h \in Honest : h \in fr[x - 1] => \A s \in Sigils : sb'[x - 1][h][s] = sb[x - 1][h][s]
        BY <1>1
    <2>3. fz[x - 1] \subseteq fz'[x - 1] BY <1>1
    <2>4. \A m \in Honest : m \in fz[x - 1] => \A s \in Sigils : mir'[x - 1][m][s] = mir[x - 1][m][s]
        BY <1>1
    <2>5. rc \subseteq rc' /\ rs \subseteq rs' OBVIOUS
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, StepFrame
<1>LI. Lin'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW x \in Vers, x \in adv'[w], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(hev'[x][w], x, fr', sb', fz', mir', rc', rs')
        BY DEF Lin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(hev[x][w], x) BY <1>i, <1>1 DEF Lin
    <2>. QED BY <2>1, <1>cf, <1>1
<1>SY. SLin'
    <2> SUFFICES ASSUME NEW m \in Honest, NEW x \in Vers, m \in sa'[x], x # 0
                 PROVE  x - 1 \in Vers /\ StepCoversV(mir'[x][m], x, fr', sb', fz', mir', rc', rs')
        BY DEF SLin, StepCovers
    <2>1. x - 1 \in Vers /\ StepCovers(mir[x][m], x) BY <1>i, <1>1 DEF SLin
    <2>. QED BY <2>1, <1>cf, <1>1
<1>VJ. VoteJustC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, HV(v, w, s, g, t)'
                 PROVE  NormalVoteS(v, w, s, g, t)' \/ NSealedS(s, g, t)'
        BY DEF VoteJustC
    <2>1. NormalVoteS(v, w, s, g, t) \/ NSealedS(s, g, t) BY <1>hv, <1>i DEF VoteJustC
    <2>. QED BY <2>1, <1>nm, <1>ns
<1>SN. SealedNormalC'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids, Sealed(s, g, t)'
                 PROVE  NSealedS(s, g, t)'
        BY DEF SealedNormalC
    <2>1. NSealedS(s, g, t) BY <1>sl, <1>i DEF SealedNormalC
    <2>. QED BY <2>1, <1>ns
<1>FN. FenceShape' BY <1>1, <1>i DEF FenceShape
<1>MV. MirVotes' BY <1>1, <1>hv, <1>i DEF MirVotes, MirQ
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC
=============================================================================
