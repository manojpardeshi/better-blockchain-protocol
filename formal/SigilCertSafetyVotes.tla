------------------------------ MODULE SigilCertSafetyVotes ------------------------------
(* SigilCertSafety.tla, proof part 1 of 3: CInv's base conjuncts are kept by *)
(* SPEND, RELEASE and the contested record's steps.  Split only so that    *)
(* tlapm stays within memory; check.sh checks every part.                  *)
EXTENDS SigilCertSafety

LEMMA CSpendInv ==
    ASSUME BaseC, NEW w0 \in Honest, NEW s0 \in Sigils, NEW t0 \in Tids, Spend(w0, s0, t0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE g0 == GenOf(t0, s0)
           v0 == kv[w0]
           nv == Vote(v0, w0, s0, g0, t0)
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. act[w0] /\ ~frz[w0] /\ s0 \in SigilsOf(t0) BY DEF Spend
<1>g. g0 \in Nat /\ <<s0, g0>> \in Header[t0] BY <1>a, GenOfSpec
<1>pre. \/ g0 >= gen[w0][s0] /\ bnd[w0][s0] = NoTid
        \/ g0 = gen[w0][s0] /\ bnd[w0][s0] = t0 /\ ~abst[w0][s0]
    BY DEF Spend
<1>post. /\ gen' = [gen EXCEPT ![w0][s0] = g0]
         /\ bnd' = [bnd EXCEPT ![w0][s0] = t0]
         /\ lg' = [lg EXCEPT ![w0][s0] = @ \cup {<<g0, t0>>}]
         /\ votes' = votes \cup {nv}
         /\ UNCHANGED <<act, kv, adv, frz, cand, abst, ld, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF Spend
<1>mq. HasSucc(v0) => MirQ(v0, s0, g0, t0) BY DEF Spend
<1>gn. gen[w0][s0] \in Nat /\ g0 >= gen[w0][s0] BY <1>i, <1>g, <1>pre DEF TypeOK
<1>v0. v0 \in Vers /\ v0 \in adv[w0] /\ w0 \in Members[v0] BY <1>a, <1>i DEF TypeOK, AdvShape
<1>gen. \A w \in Honest, s \in Sigils : gen'[w][s] = IF w = w0 /\ s = s0 THEN g0 ELSE gen[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>bnd. \A w \in Honest, s \in Sigils : bnd'[w][s] = IF w = w0 /\ s = s0 THEN t0 ELSE bnd[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>lg. \A w \in Honest, s \in Sigils :
         lg'[w][s] = IF w = w0 /\ s = s0 THEN lg[w][s] \cup {<<g0, t0>>} ELSE lg[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=>
          (HV(v, w, s, g, t) \/ (v = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0))
    BY <1>post, VoteEq DEF HV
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
<1>ndc. bnd[w0][s0] # Contested BY <1>pre, ContestedFresh
<1>cur. \A g \in Nat, t \in Tids : HV(v0, w0, s0, g, t) =>
          \/ g < gen[w0][s0] /\ DeathProof(t)
          \/ g = gen[w0][s0] /\ bnd[w0][s0] = t
    BY <1>a, <1>i DEF CurVote
<1>old. \A v \in Vers, g \in Nat, t \in Tids : (HV(v, w0, s0, g, t) /\ v < v0) =>
          \/ bnd[w0][s0] = Contested
          \/ g < gen[w0][s0]
          \/ g = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ (bnd[w0][s0] = t \/ abst[w0][s0])
    BY <1>a, <1>i DEF OldVotes
<1>vle. \A v \in Vers, g \in Nat, t \in Tids : HV(v, w0, s0, g, t) => v <= v0
    <2> SUFFICES ASSUME NEW v \in Vers, NEW g \in Nat, NEW t \in Tids, HV(v, w0, s0, g, t)
                 PROVE  v <= v0
        OBVIOUS
    <2>1. v \in adv[w0] BY VoteFields, <1>i DEF VotesShape, HV
    <2>. QED BY <2>1, <1>a, <1>i DEF AdvShape
(* Every earlier vote of w0 on s0 at g0 is for t0.                         *)
<1>same. \A v \in Vers, u \in Tids : HV(v, w0, s0, g0, u) => u = t0
    <2> SUFFICES ASSUME NEW v \in Vers, NEW u \in Tids, HV(v, w0, s0, g0, u) PROVE u = t0
        OBVIOUS
    <2>0. v \in Nat /\ v0 \in Nat BY <1>v0, VersType
    <2>1. v <= v0 BY <1>vle, <1>g
    <2>2. CASE v = v0
        <3>1. \/ g0 < gen[w0][s0] /\ DeathProof(u)
              \/ g0 = gen[w0][s0] /\ bnd[w0][s0] = u
            BY <2>2, <1>cur, <1>g
        <3>2. g0 = gen[w0][s0] /\ bnd[w0][s0] = u BY <3>1, <1>gn, <1>g
        <3>. QED BY <3>2, <1>pre, TidsNoTid
    <2>3. CASE v < v0
        <3>1. \/ bnd[w0][s0] = Contested
              \/ g0 < gen[w0][s0]
              \/ g0 = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ (bnd[w0][s0] = u \/ abst[w0][s0])
            BY <2>3, <1>old, <1>g
        <3>2. g0 = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ (bnd[w0][s0] = u \/ abst[w0][s0])
            BY <3>1, <1>ndc, <1>gn, <1>g
        <3>3. bnd[w0][s0] = t0 /\ ~abst[w0][s0] BY <3>2, <1>pre, TidsNoTid
        <3>. QED BY <3>2, <3>3
    <2>. QED BY <2>0, <2>1, <2>2, <2>3
(* The new vote is normal, unless t0 is already normally sealed at (s0,g0). *)
<1>nv. ~NSealedS(s0, g0, t0) => NormalVoteC(votes', hev', rc', rs', v0, w0, s0, g0, t0)
    <2> SUFFICES ASSUME ~NSealedS(s0, g0, t0), NEW b \in hev'[v0][w0][s0],
                        ~Void(kv[w0], s0, b)
                 PROVE  (b[1] = g0 /\ b[2] = t0) \/ (b[1] < g0 /\ DeathProofV(votes', b[2]))
        BY <1>cx DEF NormalVoteC, Void
    <2>nvd. ~Void(kv[w0], s0, b) OBVIOUS
    <2>1. b \in hev[v0][w0][s0] BY <1>post
    <2>2. b \in lg[w0][s0] BY <2>1, <1>a, <1>i DEF EvLogged
    <2>3. \/ DeathProof(b[2]) /\ b[1] < gen[w0][s0]
          \/ b[1] = gen[w0][s0] /\ bnd[w0][s0] = b[2]
          \/ bnd[w0][s0] = Contested /\ b \in cand[w0][s0] /\ b[1] <= gen[w0][s0]
          \/ /\ b[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b[2])
             /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
        BY <2>2, <2>nvd, <1>a, <1>i DEF LogOKC
    <2>4. b[1] \in Nat /\ b[2] \in Tids BY <2>2, <1>i DEF TypeOK
    <2>5. CASE DeathProof(b[2]) /\ b[1] < gen[w0][s0]
        <3>1. b[1] < g0 BY <2>5, <2>4, <1>gn, <1>g
        <3>2. DeathProofV(votes', b[2]) BY <2>5, <1>dp DEF DeathProof
        <3>. QED BY <3>1, <3>2
    <2>6. CASE b[1] = gen[w0][s0] /\ bnd[w0][s0] = b[2]
        <3>1. bnd[w0][s0] = t0 /\ g0 = gen[w0][s0] BY <2>6, <2>4, <1>pre, TidsNoTid
        <3>. QED BY <2>6, <3>1
    <2>7. CASE /\ b[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b[2])
               /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
        <3>1. bnd[w0][s0] = t0 /\ g0 = gen[w0][s0] BY <2>7, <1>pre, TidsNoTid
        <3>. QED BY <2>7, <3>1
    <2>. QED BY <2>3, <2>5, <2>6, <2>7, <1>ndc

<1>T. TypeOK'
    <2>1. nv \in [ver : Vers, wit : Witnesses, sgl : Sigils, gnr : Nat, trn : Tids]
        BY <1>v0, <1>g DEF Vote, Witnesses
    <2>2. votes' \subseteq [ver : Vers, wit : Witnesses, sgl : Sigils, gnr : Nat, trn : Tids]
        BY <2>1, <1>post, <1>i DEF TypeOK
    <2>3. gen' \in [Honest -> [Sigils -> Nat]] BY <1>i, <1>post, <1>g DEF TypeOK
    <2>4. bnd' \in [Honest -> [Sigils -> Tids \cup {NoTid, Contested}]] BY <1>i, <1>post DEF TypeOK
    <2>5. lg' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]
        <3>1. lg \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]] BY <1>i DEF TypeOK
        <3>2. lg[w0][s0] \cup {<<g0, t0>>} \in SUBSET (Nat \X Tids) BY <3>1, <1>g
        <3>3. lg' = [lg EXCEPT ![w0][s0] = lg[w0][s0] \cup {<<g0, t0>>}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>. QED BY <2>2, <2>3, <2>4, <2>5, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape'
    <2> SUFFICES ASSUME NEW x \in votes', x.wit \in Honest
                 PROVE  act'[x.wit] /\ x.ver \in adv'[x.wit] /\ x.wit \in Members[x.ver]
        BY DEF VotesShape
    <2>1. CASE x \in votes BY <2>1, <1>i, <1>post DEF VotesShape
    <2>2. CASE x = nv
        <3>1. x.wit = w0 /\ x.ver = v0 BY <2>2, VoteFields
        <3>. QED BY <3>1, <1>a, <1>v0, <1>post
    <2>. QED BY <2>1, <2>2, <1>post
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat,
                        NEW v1 \in Vers, NEW v2 \in Vers, NEW t1 \in Tids, NEW t2 \in Tids,
                        HV(v1, w, s, g, t1)', HV(v2, w, s, g, t2)'
                 PROVE  t1 = t2
        BY DEF NoEquiv, HonestNoEquiv
    <2>1. HV(v1, w, s, g, t1) \/ (v1 = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t1 = t0) BY <1>hv
    <2>2. HV(v2, w, s, g, t2) \/ (v2 = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t2 = t0) BY <1>hv
    <2>3. CASE HV(v1, w, s, g, t1) /\ HV(v2, w, s, g, t2)
        BY <2>3, <1>i DEF NoEquiv, HonestNoEquiv
    <2>4. CASE (v1 = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t1 = t0) /\ HV(v2, w, s, g, t2)
        BY <2>4, <1>same
    <2>5. CASE HV(v1, w, s, g, t1) /\ (v2 = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t2 = t0)
        BY <2>5, <1>same
    <2>6. CASE (v1 = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t1 = t0)
               /\ (v2 = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t2 = t0)
        BY <2>6
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6
<1>CS. ContestedSilent'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], bnd'[w][s] = Contested,
                        NEW g \in Nat, NEW t \in Tids, HV(kv[w], w, s, g, t)'
                 PROVE  FALSE
        BY DEF ContestedSilent
    <2>1. ~(w = w0 /\ s = s0) BY <1>bnd, ContestedFresh
    <2>2. bnd[w][s] = Contested BY <2>1, <1>bnd
    <2>3. HV(kv[w], w, s, g, t) BY <2>1, <1>hv, <1>post
    <2>. QED BY <2>2, <2>3, <1>i, <1>post DEF ContestedSilent
<1>AB. AbstBound'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], abst'[w][s]
                 PROVE  bnd'[w][s] \in Tids
        BY DEF AbstBound
    <2>1. CASE w = w0 /\ s = s0 BY <2>1, <1>bnd
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>2, <1>bnd, <1>i, <1>post DEF AbstBound
    <2>. QED BY <2>1, <2>2
<1>OV. OldVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, act'[w], HV(v, w, s, g, t)', v < kv'[w]
                 PROVE  \/ bnd'[w][s] = Contested
                        \/ g < gen'[w][s]
                        \/ g = gen'[w][s] /\ bnd'[w][s] \in Tids /\ (bnd'[w][s] = t \/ abst'[w][s])
        BY DEF OldVotes
    <2>0. HV(v, w, s, g, t) /\ act[w] /\ v < kv[w] BY <1>hv, <1>post, <1>v0, VersType
    <2>1. CASE w = w0 /\ s = s0
        <3>1. \/ bnd[w0][s0] = Contested
              \/ g < gen[w0][s0]
              \/ g = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ (bnd[w0][s0] = t \/ abst[w0][s0])
            BY <2>0, <2>1, <1>old
        <3>3. CASE g < gen[w0][s0] BY <3>3, <2>1, <1>gen, <1>gn, <1>g
        <3>4. CASE g = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ (bnd[w0][s0] = t \/ abst[w0][s0])
            <4>1. g0 = gen[w0][s0] /\ bnd[w0][s0] = t0 /\ ~abst[w0][s0] BY <3>4, <1>pre, TidsNoTid
            <4>2. t0 = t BY <3>4, <4>1
            <4>. QED BY <2>1, <3>4, <4>1, <4>2, <1>gen, <1>bnd
        <3>. QED BY <3>1, <1>ndc, <3>3, <3>4
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>0, <2>2, <1>gen, <1>bnd, <1>i, <1>post DEF OldVotes
    <2>. QED BY <2>1, <2>2
<1>CV. CurVote'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  \/ g < gen'[w][s] /\ DeathProof(t)'
                        \/ g = gen'[w][s] /\ bnd'[w][s] = t
        BY DEF CurVote
    <2>0. act[w] BY <1>post
    <2>1. CASE kv[w] = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0 BY <2>1, <1>gen, <1>bnd
    <2>2. CASE HV(kv[w], w, s, g, t)
        <3>1. \/ g < gen[w][s] /\ DeathProof(t)
              \/ g = gen[w][s] /\ bnd[w][s] = t
            BY <2>0, <2>2, <1>i DEF CurVote
        <3>2. CASE w = w0 /\ s = s0
            <4>1. CASE g < gen[w0][s0] /\ DeathProof(t) BY <4>1, <3>2, <1>gen, <1>gn, <1>g, <1>dp
            <4>2. CASE g = gen[w0][s0] /\ bnd[w0][s0] = t
                <5>1. bnd[w0][s0] = t0 /\ g0 = gen[w0][s0] BY <4>2, <1>pre, TidsNoTid
                <5>. QED BY <4>2, <5>1, <3>2, <1>gen, <1>bnd
            <4>. QED BY <3>1, <3>2, <4>1, <4>2
        <3>3. CASE ~(w = w0 /\ s = s0) BY <3>1, <3>3, <1>gen, <1>bnd, <1>dp
        <3>. QED BY <3>2, <3>3
    <2>. QED BY <1>hv, <1>post, <2>1, <2>2
<1>RD. RelDisc'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers,
                        NEW g1 \in Nat, NEW g2 \in Nat, NEW t1 \in Tids, NEW t2 \in Tids,
                        HV(v, w, s, g1, t1)', HV(v, w, s, g2, t2)', g1 < g2
                 PROVE  DeathProof(t1)'
        BY DEF RelDisc
    <2>1. CASE HV(v, w, s, g1, t1) /\ HV(v, w, s, g2, t2) BY <2>1, <1>i, <1>dp DEF RelDisc
    <2>2. CASE (v = v0 /\ w = w0 /\ s = s0 /\ g2 = g0 /\ t2 = t0) /\ HV(v, w, s, g1, t1)
        <3>1. \/ g1 < gen[w0][s0] /\ DeathProof(t1)
              \/ g1 = gen[w0][s0] /\ bnd[w0][s0] = t1
            BY <2>2, <1>cur
        <3>2. CASE g1 < gen[w0][s0] /\ DeathProof(t1) BY <3>2, <1>dp
        <3>3. CASE g1 = gen[w0][s0] /\ bnd[w0][s0] = t1
            <4>1. g0 > gen[w0][s0] BY <3>3, <2>2
            <4>2. bnd[w0][s0] = NoTid BY <4>1, <1>pre
            <4>. QED BY <4>2, <3>3, TidsNoTid
        <3>. QED BY <3>1, <3>2, <3>3
    <2>3. CASE HV(v, w, s, g2, t2) /\ (v = v0 /\ w = w0 /\ s = s0 /\ g1 = g0 /\ t1 = t0)
        <3>1. \/ g2 < gen[w0][s0] /\ DeathProof(t2)
              \/ g2 = gen[w0][s0] /\ bnd[w0][s0] = t2
            BY <2>3, <1>cur
        <3>2. g2 <= gen[w0][s0] BY <3>1, <1>gn
        <3>. QED BY <3>2, <2>3, <1>gn
    <2>4. CASE (v = v0 /\ w = w0 /\ s = s0 /\ g1 = g0 /\ t1 = t0)
               /\ (v = v0 /\ w = w0 /\ s = s0 /\ g2 = g0 /\ t2 = t0)
        BY <2>4
    <2>. QED BY <1>hv, <2>1, <2>2, <2>3, <2>4
<1>LO. LogOKC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW b \in lg'[w][s]
                 PROVE  \/ DeathProof(b[2])' /\ b[1] < gen'[w][s]
                        \/ b[1] = gen'[w][s] /\ bnd'[w][s] = b[2]
                        \/ bnd'[w][s] = Contested /\ b \in cand'[w][s] /\ b[1] <= gen'[w][s]
                        \/ /\ b[1] = gen'[w][s] /\ bnd'[w][s] \in Tids /\ DeathProof(b[2])'
                           /\ NSealedS(s, gen[w][s], bnd[w][s])'
                        \/ Void(kv[w], s, b)'
        BY DEF LogOKC
    <2>1. CASE w = w0 /\ s = s0
        <3>1. CASE b = <<g0, t0>> BY <3>1, <2>1, <1>gen, <1>bnd
        <3>v. CASE Void(kv[w0], s0, b) BY <3>v, <2>1, <1>vd, <1>post
        <3>2. CASE b \in lg[w0][s0] /\ ~Void(kv[w0], s0, b)
            <4>1. \/ DeathProof(b[2]) /\ b[1] < gen[w0][s0]
                  \/ b[1] = gen[w0][s0] /\ bnd[w0][s0] = b[2]
                  \/ bnd[w0][s0] = Contested /\ b \in cand[w0][s0] /\ b[1] <= gen[w0][s0]
                  \/ /\ b[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b[2])
                     /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
                BY <3>2, <1>a, <1>i DEF LogOKC
            <4>2. b[1] \in Nat /\ b[2] \in Tids BY <3>2, <1>i DEF TypeOK
            <4>3. CASE DeathProof(b[2]) /\ b[1] < gen[w0][s0]
                BY <4>3, <4>2, <2>1, <1>gen, <1>gn, <1>g, <1>dp
            <4>4. CASE b[1] = gen[w0][s0] /\ bnd[w0][s0] = b[2]
                <5>1. bnd[w0][s0] = t0 /\ g0 = gen[w0][s0] BY <4>4, <4>2, <1>pre, TidsNoTid
                <5>. QED BY <4>4, <5>1, <2>1, <1>gen, <1>bnd
            <4>5. CASE /\ b[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b[2])
                       /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
                <5>1. bnd[w0][s0] = t0 /\ g0 = gen[w0][s0] BY <4>5, <1>pre, TidsNoTid
                <5>2. NSealedS(s0, g0, t0)' BY <4>5, <5>1, <1>nsm, <1>g
                <5>3. gen'[w0][s0] = g0 /\ bnd'[w0][s0] = t0 BY <1>gen, <1>bnd
                <5>. QED BY <4>5, <5>1, <5>2, <5>3, <2>1, <1>dp
            <4>. QED BY <4>1, <4>3, <4>4, <4>5, <1>ndc
        <3>. QED BY <3>1, <3>v, <3>2, <2>1, <1>lg
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>0. act[w] BY <1>post
        <3>1. b \in lg[w][s] BY <2>2, <1>lg
        <3>2. \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
              \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
              \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
              \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
                 /\ NSealedS(s, gen[w][s], bnd[w][s])
              \/ Void(kv[w], s, b)
            BY <3>0, <3>1, <1>i DEF LogOKC
        <3>3. gen'[w][s] = gen[w][s] /\ bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s]
            BY <2>2, <1>gen, <1>bnd, <1>post
        <3>4. gen[w][s] \in Nat /\ bnd[w][s] \in Tids \cup {NoTid, Contested} BY <1>i DEF TypeOK
        <3>5. NSealedS(s, gen[w][s], bnd[w][s]) => NSealedS(s, gen[w][s], bnd[w][s])'
            <4>1. NSealedS(s, gen[w][s], bnd[w][s]) => NSealedC(votes', hev', rc', rs', s, gen[w][s], bnd[w][s])
                BY <1>nsm DEF NSealedS
            <4>. QED BY <4>1, <3>3 DEF NSealedS
        <3>. QED BY <3>2, <3>3, <3>5, <1>dp, <1>vd, <1>post
    <2>. QED BY <2>1, <2>2
<1>LD. LogDead' BY <1>i, <1>post, <1>dp DEF LogDead
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  <<g, t>> \in lg'[w][s]
        BY DEF VoteLogged
    <2>1. CASE kv[w] = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0 BY <2>1, <1>lg
    <2>2. CASE HV(kv[w], w, s, g, t)
        <3>1. <<g, t>> \in lg[w][s] BY <2>2, <1>i, <1>post DEF VoteLogged
        <3>. QED BY <3>1, <1>lg
    <2>. QED BY <1>hv, <1>post, <2>1, <2>2
<1>FA. FrozenAdv' BY <1>i, <1>post DEF FrozenAdv
<1>FS. FrozenStays' BY <1>i, <1>post DEF FrozenStays
<1>SV. SnapVotes'
    <2> SUFFICES ASSUME NEW v \in Vers, NEW h \in Honest, NEW s \in Sigils, NEW g \in Nat,
                        NEW t \in Tids, h \in fr'[v], HV(v, h, s, g, t)'
                 PROVE  <<g, t>> \in sb'[v][h][s]
        BY DEF SnapVotes
    <2>1. h \in fr[v] /\ sb'[v][h][s] = sb[v][h][s] BY <1>post
    <2>2. CASE HV(v, h, s, g, t) BY <2>1, <2>2, <1>i DEF SnapVotes
    <2>3. CASE v = v0 /\ h = w0 /\ s = s0 /\ g = g0 /\ t = t0
        <3>1. w0 \notin fr[v0] BY <1>a, <1>i DEF FrozenStays
        <3>. QED BY <3>1, <2>1, <2>3
    <2>. QED BY <1>hv, <2>2, <2>3
<1>EL. EvLogged'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w]
                 PROVE  hev'[kv'[w]][w][s] \subseteq lg'[w][s]
        BY DEF EvLogged
    <2>1. hev[kv[w]][w][s] \subseteq lg[w][s] BY <1>i, <1>post DEF EvLogged
    <2>2. lg[w][s] \subseteq lg'[w][s] BY <1>lg
    <2>. QED BY <2>1, <2>2, <1>post
<1>SE. SnapEv' BY <1>i, <1>post DEF SnapEv
<1>LI. Lin' BY <1>i, <1>post, <1>cx DEF Lin, StepCovers
<1>VJ. VoteJustC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, HV(v, w, s, g, t)'
                 PROVE  NormalVoteS(v, w, s, g, t)' \/ NSealedS(s, g, t)'
        BY DEF VoteJustC
    <2>1. CASE HV(v, w, s, g, t)
        <3>1. NormalVoteS(v, w, s, g, t) \/ NSealedS(s, g, t) BY <2>1, <1>i DEF VoteJustC
        <3>. QED BY <3>1, <1>nm, <1>nsm
    <2>2. CASE v = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0
        <3>1. CASE NSealedS(s0, g0, t0) BY <3>1, <2>2, <1>nsm, <1>g
        <3>2. CASE ~NSealedS(s0, g0, t0)
            <4>1. NormalVoteC(votes', hev', rc', rs', v0, w0, s0, g0, t0) BY <3>2, <1>nv
            <4>2. NormalVoteS(v, w, s, g, t)' BY <4>1, <2>2 DEF NormalVoteS
            <4>. QED BY <4>2
        <3>. QED BY <3>1, <3>2
    <2>. QED BY <1>hv, <2>1, <2>2
<1>SN. SealedNormalC'
    <2> SUFFICES ASSUME NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids, Sealed(s, g, t)'
                 PROVE  NSealedS(s, g, t)'
        BY DEF SealedNormalC
    <2>1. CASE NSealedS(s, g, t) BY <2>1, <1>nsm
    <2>2. CASE ~NSealedS(s, g, t)
        <3>1. ~Sealed(s, g, t) BY <2>2, <1>i DEF SealedNormalC
        <3>2. PICK v \in Vers : SealedInV(votes', v, s, g, t) BY DEF Sealed, SealedV
        <3>3. \A x : Vote(v, x, s, g, t) \in votes' <=>
                       (Vote(v, x, s, g, t) \in votes \/ (v = v0 /\ x = w0 /\ s = s0 /\ g = g0 /\ t = t0))
            BY <1>post, VoteEq
        <3>4. v = v0 /\ s = s0 /\ g = g0 /\ t = t0
            <4> SUFFICES ASSUME ~(v = v0 /\ s = s0 /\ g = g0 /\ t = t0) PROVE FALSE OBVIOUS
            <4>1. VotersV(votes', v, s, g, t) = VotersV(votes, v, s, g, t) BY <3>3 DEF VotersV
            <4>2. SealedInV(votes, v, s, g, t) BY <3>2, <4>1 DEF SealedInV
            <4>. QED BY <4>2, <3>1 DEF Sealed, SealedV
        <3> DEFINE Q == VotersV(votes', v0, s0, g0, t0)
        <3>5. Q \subseteq Members[v0] /\ Cardinality(Q) >= Quorum[v0]
            BY <3>2, <3>4 DEF VotersV, SealedInV
        <3>6. \A x \in Q : Vote(v0, x, s0, g0, t0) \in votes' BY DEF VotersV
        <3>7. \A x \in Q : x \in Honest => NormalVoteC(votes', hev', rc', rs', v0, x, s0, g0, t0)
            <4> SUFFICES ASSUME NEW x \in Q, x \in Honest
                         PROVE  NormalVoteC(votes', hev', rc', rs', v0, x, s0, g0, t0)
                OBVIOUS
            <4>1. CASE x = w0
                <5>1. ~NSealedS(s0, g0, t0) BY <2>2, <3>4
                <5>. QED BY <4>1, <5>1, <1>nv
            <4>2. CASE x # w0
                <5>1. HV(v0, x, s0, g0, t0)
                    <6>1. Vote(v0, x, s0, g0, t0) \in votes' BY <3>6
                    <6>2. Vote(v, x, s, g, t) \in votes \/ (v = v0 /\ x = w0 /\ s = s0 /\ g = g0 /\ t = t0)
                        BY <6>1, <3>3, <3>4
                    <6>. QED BY <6>2, <4>2, <3>4 DEF HV
                <5>2. NormalVoteS(v0, x, s0, g0, t0) \/ NSealedS(s0, g0, t0)
                    BY <5>1, <1>i, <1>v0, <1>g DEF VoteJustC
                <5>3. NormalVoteS(v0, x, s0, g0, t0) BY <5>2, <2>2, <3>4
                <5>. QED BY <5>3, <1>nm DEF NormalVoteS
            <4>. QED BY <4>1, <4>2
        <3>8. NormalQuorumC(votes', hev', rc', rs', v0, Q, s0, g0, t0) BY <3>5, <3>6, <3>7 DEF NormalQuorumC
        <3>. QED BY <3>8, <3>5, <3>4, <1>v0 DEF NSealedS, NSealedC
    <2>. QED BY <2>1, <2>2
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW v \in Vers, NEW s \in Sigils, NEW g \in Nat,
                        NEW t \in Tids, HV(v, w, s, g, t)', HasSucc(v)
                 PROVE  MirQ(v, s, g, t)'
        BY DEF MirVotes
    <2>0. MirQ(v, s, g, t)' <=> MirQ(v, s, g, t) BY <1>post DEF MirQ
    <2>1. CASE HV(v, w, s, g, t) BY <2>1, <2>0, <1>i DEF MirVotes
    <2>2. CASE v = v0 /\ w = w0 /\ s = s0 /\ g = g0 /\ t = t0 BY <2>2, <2>0, <1>mq
    <2>. QED BY <1>hv, <2>1, <2>2
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CReleaseInv ==
    ASSUME BaseC, NEW w0 \in Honest, NEW s0 \in Sigils, Release(w0, s0),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE tb == bnd[w0][s0]
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. act[w0] /\ ~frz[w0] /\ tb \in Tids /\ DeathProof(tb) BY DEF Release
<1>post. /\ gen'  = [gen  EXCEPT ![w0][s0] = @ + 1]
         /\ bnd'  = [bnd  EXCEPT ![w0][s0] = NoTid]
         /\ abst' = [abst EXCEPT ![w0][s0] = FALSE]
         /\ ld'   = [ld   EXCEPT ![w0][s0] = @ \cup {tb}]
         /\ UNCHANGED <<votes, act, kv, adv, frz, cand, lg, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF Release
<1>gn. gen[w0][s0] \in Nat BY <1>i DEF TypeOK
<1>gen. \A w \in Honest, s \in Sigils :
          gen'[w][s] = IF w = w0 /\ s = s0 THEN gen[w0][s0] + 1 ELSE gen[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>bnd. \A w \in Honest, s \in Sigils : bnd'[w][s] = IF w = w0 /\ s = s0 THEN NoTid ELSE bnd[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>abst. \A w \in Honest, s \in Sigils : abst'[w][s] = IF w = w0 /\ s = s0 THEN FALSE ELSE abst[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>ld. \A w \in Honest, s \in Sigils : ld'[w][s] = IF w = w0 /\ s = s0 THEN ld[w][s] \cup {tb} ELSE ld[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>post DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>ns. \A s, g, t : NSealedS(s, g, t)' <=> NSealedS(s, g, t) BY <1>post, <1>cx DEF NSealedS
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
    BY <1>post, <1>cx DEF NormalVoteS
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>post DEF Sealed
<1>ndc. tb # Contested BY <1>a, ContestedFresh
<1>T. TypeOK'
    <2>1. gen' \in [Honest -> [Sigils -> Nat]]
        <3>1. gen \in [Honest -> [Sigils -> Nat]] BY <1>i DEF TypeOK
        <3>2. gen[w0][s0] + 1 \in Nat BY <1>gn
        <3>3. gen' = [gen EXCEPT ![w0][s0] = gen[w0][s0] + 1] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>2. bnd' \in [Honest -> [Sigils -> Tids \cup {NoTid, Contested}]] BY <1>i, <1>post DEF TypeOK
    <2>3. abst' \in [Honest -> [Sigils -> BOOLEAN]] BY <1>i, <1>post DEF TypeOK
    <2>4. ld' \in [Honest -> [Sigils -> SUBSET Tids]]
        <3>1. ld \in [Honest -> [Sigils -> SUBSET Tids]] BY <1>i DEF TypeOK
        <3>2. ld[w0][s0] \cup {tb} \in SUBSET Tids BY <3>1, <1>a
        <3>3. ld' = [ld EXCEPT ![w0][s0] = ld[w0][s0] \cup {tb}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape' BY <1>i, <1>post DEF VotesShape
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], bnd'[w][s] = Contested
                 PROVE  \A g \in Nat, t \in Tids : ~HV(kv[w], w, s, g, t)'
        BY DEF ContestedSilent
    <2>1. ~(w = w0 /\ s = s0) BY <1>bnd, ContestedFresh
    <2>. QED BY <2>1, <1>bnd, <1>hv, <1>i, <1>post DEF ContestedSilent
<1>AB. AbstBound'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], abst'[w][s]
                 PROVE  bnd'[w][s] \in Tids
        BY DEF AbstBound
    <2>1. ~(w = w0 /\ s = s0) BY <1>abst
    <2>. QED BY <2>1, <1>abst, <1>bnd, <1>i, <1>post DEF AbstBound
<1>OV. OldVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, act'[w], HV(v, w, s, g, t)', v < kv'[w]
                 PROVE  \/ bnd'[w][s] = Contested
                        \/ g < gen'[w][s]
                        \/ g = gen'[w][s] /\ bnd'[w][s] \in Tids /\ (bnd'[w][s] = t \/ abst'[w][s])
        BY DEF OldVotes
    <2>0. HV(v, w, s, g, t) /\ act[w] /\ v < kv[w] BY <1>hv, <1>post
    <2>1. CASE w = w0 /\ s = s0
        <3>1. \/ bnd[w0][s0] = Contested
              \/ g < gen[w0][s0]
              \/ g = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ (bnd[w0][s0] = t \/ abst[w0][s0])
            BY <2>0, <2>1, <1>i DEF OldVotes
        <3>2. g <= gen[w0][s0] BY <3>1, <1>ndc, <1>gn
        <3>. QED BY <3>2, <2>1, <1>gen, <1>gn
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>0, <2>2, <1>gen, <1>bnd, <1>abst, <1>i DEF OldVotes
    <2>. QED BY <2>1, <2>2
<1>CV. CurVote'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  \/ g < gen'[w][s] /\ DeathProof(t)'
                        \/ g = gen'[w][s] /\ bnd'[w][s] = t
        BY DEF CurVote
    <2>0. act[w] /\ HV(kv[w], w, s, g, t) BY <1>hv, <1>post
    <2>1. \/ g < gen[w][s] /\ DeathProof(t)
          \/ g = gen[w][s] /\ bnd[w][s] = t
        BY <2>0, <1>i DEF CurVote
    <2>2. CASE w = w0 /\ s = s0
        <3>1. g <= gen[w0][s0] /\ DeathProof(t) BY <2>1, <2>2, <1>a, <1>gn
        <3>. QED BY <3>1, <2>2, <1>gen, <1>gn, <1>dp
    <2>3. CASE ~(w = w0 /\ s = s0) BY <2>1, <2>3, <1>gen, <1>bnd, <1>dp
    <2>. QED BY <2>2, <2>3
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
    <2>0. b \in lg[w][s] /\ act[w] BY <1>post
    <2>t. b[1] \in Nat /\ b[2] \in Tids BY <2>0, <1>i DEF TypeOK
    <2>v. CASE w = w0 /\ s = s0 /\ Void(kv[w0], s0, b)
        BY <2>v, <1>vd, <1>post
    <2>1. CASE w = w0 /\ s = s0 /\ ~Void(kv[w0], s0, b)
        <3>1. \/ DeathProof(b[2]) /\ b[1] < gen[w0][s0]
              \/ b[1] = gen[w0][s0] /\ bnd[w0][s0] = b[2]
              \/ bnd[w0][s0] = Contested /\ b \in cand[w0][s0] /\ b[1] <= gen[w0][s0]
              \/ /\ b[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b[2])
                 /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
            BY <2>0, <2>1, <1>i DEF LogOKC
        <3>2. DeathProof(b[2]) /\ b[1] <= gen[w0][s0] BY <3>1, <2>t, <1>a, <1>ndc, <1>gn
        <3>. QED BY <3>2, <2>t, <2>1, <1>gen, <1>gn, <1>dp
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
              \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
              \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
              \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
                 /\ NSealedS(s, gen[w][s], bnd[w][s])
              \/ Void(kv[w], s, b)
            BY <2>0, <1>i DEF LogOKC
        <3>2. gen'[w][s] = gen[w][s] /\ bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s]
            BY <2>2, <1>gen, <1>bnd, <1>post
        <3>. QED BY <3>1, <3>2, <1>dp, <1>ns, <1>vd, <1>post
    <2>. QED BY <2>v, <2>1, <2>2
<1>LD. LogDead'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW t \in ld'[w][s]
                 PROVE  DeathProof(t)'
        BY DEF LogDead
    <2>1. CASE w = w0 /\ s = s0 /\ t = tb BY <2>1, <1>dp, <1>a
    <2>2. CASE t \in ld[w][s] BY <2>2, <1>dp, <1>i, <1>post DEF LogDead
    <2>. QED BY <2>1, <2>2, <1>ld
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged' BY <1>i, <1>post, <1>hv DEF VoteLogged
<1>FA. FrozenAdv' BY <1>i, <1>post DEF FrozenAdv
<1>FS. FrozenStays' BY <1>i, <1>post DEF FrozenStays
<1>SV. SnapVotes' BY <1>i, <1>post, <1>hv DEF SnapVotes
<1>EL. EvLogged' BY <1>i, <1>post DEF EvLogged
<1>SE. SnapEv' BY <1>i, <1>post DEF SnapEv
<1>LI. Lin' BY <1>i, <1>post, <1>cx DEF Lin, StepCovers
<1>VJ. VoteJustC' BY <1>i, <1>hv, <1>nm, <1>ns DEF VoteJustC
<1>SN. SealedNormalC' BY <1>i, <1>sl, <1>ns DEF SealedNormalC
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CReleaseCandInv ==
    ASSUME BaseC, NEW w0 \in Honest, NEW s0 \in Sigils, NEW c, NEW ng, ReleaseCand(w0, s0, c, ng),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE rest == cand[w0][s0] \ {c}
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. /\ act[w0] /\ ~frz[w0] /\ bnd[w0][s0] = Contested /\ c \in cand[w0][s0]
      /\ DeathProof(c[2]) /\ ng \in Nat
    BY DEF ReleaseCand
<1>ok. /\ ng >= gen[w0][s0] /\ ng > c[1]
       /\ rest = {} => \A o \in Own(w0, s0) : o[1] < ng
    BY DEF ReleaseCand, CandGenOK
<1>post. /\ gen'  = [gen  EXCEPT ![w0][s0] = ng]
         /\ cand' = [cand EXCEPT ![w0][s0] = @ \ {c}]
         /\ bnd'  = [bnd  EXCEPT ![w0][s0] = IF rest = {} THEN NoTid ELSE Contested]
         /\ ld'   = [ld   EXCEPT ![w0][s0] = @ \cup {c[2]}]
         /\ UNCHANGED <<votes, act, kv, adv, frz, abst, lg, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF ReleaseCand
<1>c. c \in Nat \X Tids BY <1>a, <1>i DEF TypeOK
<1>gn. gen[w0][s0] \in Nat BY <1>i DEF TypeOK
<1>gen. \A w \in Honest, s \in Sigils : gen'[w][s] = IF w = w0 /\ s = s0 THEN ng ELSE gen[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>bnd. \A w \in Honest, s \in Sigils :
          bnd'[w][s] = IF w = w0 /\ s = s0 THEN (IF rest = {} THEN NoTid ELSE Contested) ELSE bnd[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>cand. \A w \in Honest, s \in Sigils : cand'[w][s] = IF w = w0 /\ s = s0 THEN rest ELSE cand[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>ld. \A w \in Honest, s \in Sigils :
         ld'[w][s] = IF w = w0 /\ s = s0 THEN ld[w][s] \cup {c[2]} ELSE ld[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>post DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>ns. \A s, g, t : NSealedS(s, g, t)' <=> NSealedS(s, g, t) BY <1>post, <1>cx DEF NSealedS
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
    BY <1>post, <1>cx DEF NormalVoteS
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>post DEF Sealed
<1>na. ~abst[w0][s0] BY <1>a, <1>i, ContestedFresh DEF AbstBound
<1>T. TypeOK'
    <2>1. gen' \in [Honest -> [Sigils -> Nat]] BY <1>i, <1>post, <1>a DEF TypeOK
    <2>2. bnd' \in [Honest -> [Sigils -> Tids \cup {NoTid, Contested}]] BY <1>i, <1>post DEF TypeOK
    <2>3. cand' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]]
        <3>1. cand \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]] BY <1>i DEF TypeOK
        <3>2. cand[w0][s0] \ {c} \in SUBSET (Nat \X Tids) BY <3>1
        <3>3. cand' = [cand EXCEPT ![w0][s0] = cand[w0][s0] \ {c}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>4. ld' \in [Honest -> [Sigils -> SUBSET Tids]]
        <3>1. ld \in [Honest -> [Sigils -> SUBSET Tids]] BY <1>i DEF TypeOK
        <3>2. ld[w0][s0] \cup {c[2]} \in SUBSET Tids BY <3>1, <1>c
        <3>3. ld' = [ld EXCEPT ![w0][s0] = ld[w0][s0] \cup {c[2]}] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape' BY <1>i, <1>post DEF VotesShape
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], bnd'[w][s] = Contested
                 PROVE  \A g \in Nat, t \in Tids : ~HV(kv[w], w, s, g, t)'
        BY DEF ContestedSilent
    <2>1. CASE w = w0 /\ s = s0 BY <2>1, <1>a, <1>hv, <1>i, <1>post DEF ContestedSilent
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>2, <1>bnd, <1>hv, <1>i, <1>post DEF ContestedSilent
    <2>. QED BY <2>1, <2>2
<1>AB. AbstBound'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], abst'[w][s]
                 PROVE  bnd'[w][s] \in Tids
        BY DEF AbstBound
    <2>1. ~(w = w0 /\ s = s0) BY <1>na, <1>post
    <2>. QED BY <2>1, <1>bnd, <1>i, <1>post DEF AbstBound
<1>OV. OldVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, act'[w], HV(v, w, s, g, t)', v < kv'[w]
                 PROVE  \/ bnd'[w][s] = Contested
                        \/ g < gen'[w][s]
                        \/ g = gen'[w][s] /\ bnd'[w][s] \in Tids /\ (bnd'[w][s] = t \/ abst'[w][s])
        BY DEF OldVotes
    <2>0. HV(v, w, s, g, t) /\ act[w] /\ v < kv[w] BY <1>hv, <1>post
    <2>1. CASE w = w0 /\ s = s0 /\ rest # {} BY <2>1, <1>bnd
    <2>2. CASE w = w0 /\ s = s0 /\ rest = {}
        <3>1. <<g, t>> \in Own(w0, s0) BY <2>0, <2>2, OwnHV DEF HV
        <3>2. g < ng BY <3>1, <2>2, <1>ok
        <3>. QED BY <3>2, <2>2, <1>gen
    <2>3. CASE ~(w = w0 /\ s = s0) BY <2>0, <2>3, <1>gen, <1>bnd, <1>i, <1>post DEF OldVotes
    <2>. QED BY <2>1, <2>2, <2>3
<1>CV. CurVote'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  \/ g < gen'[w][s] /\ DeathProof(t)'
                        \/ g = gen'[w][s] /\ bnd'[w][s] = t
        BY DEF CurVote
    <2>0. act[w] /\ HV(kv[w], w, s, g, t) BY <1>hv, <1>post
    <2>1. ~(w = w0 /\ s = s0) BY <2>0, <1>a, <1>i DEF ContestedSilent
    <2>2. \/ g < gen[w][s] /\ DeathProof(t)
          \/ g = gen[w][s] /\ bnd[w][s] = t
        BY <2>0, <1>i DEF CurVote
    <2>. QED BY <2>1, <2>2, <1>gen, <1>bnd, <1>dp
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
    <2>0. b \in lg[w][s] /\ act[w] BY <1>post
    <2>t. b[1] \in Nat /\ b[2] \in Tids BY <2>0, <1>i DEF TypeOK
    <2>v. CASE w = w0 /\ s = s0 /\ Void(kv[w0], s0, b)
        BY <2>v, <1>vd, <1>post
    <2>1. CASE w = w0 /\ s = s0 /\ ~Void(kv[w0], s0, b)
        <3>1. \/ DeathProof(b[2]) /\ b[1] < gen[w0][s0]
              \/ b[1] = gen[w0][s0] /\ bnd[w0][s0] = b[2]
              \/ bnd[w0][s0] = Contested /\ b \in cand[w0][s0] /\ b[1] <= gen[w0][s0]
              \/ /\ b[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b[2])
                 /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
            BY <2>0, <2>1, <1>i DEF LogOKC
        <3>2. CASE DeathProof(b[2]) /\ b[1] < gen[w0][s0]
            BY <3>2, <2>t, <2>1, <1>gen, <1>gn, <1>ok, <1>a, <1>dp
        <3>3. CASE bnd[w0][s0] = Contested /\ b \in cand[w0][s0] /\ b[1] <= gen[w0][s0]
            <4>1. CASE b = c BY <4>1, <2>1, <1>a, <1>ok, <1>gen, <1>dp, <1>c
            <4>2. CASE b # c
                <5>1. b \in rest BY <4>2, <3>3
                <5>2. rest # {} BY <5>1
                <5>. QED BY <5>1, <5>2, <3>3, <2>1, <2>t, <1>gen, <1>bnd, <1>cand, <1>ok, <1>a, <1>gn
            <4>. QED BY <4>1, <4>2
        <3>. QED BY <3>1, <3>2, <3>3, <2>t, <1>a, ContestedFresh
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. \/ DeathProof(b[2]) /\ b[1] < gen[w][s]
              \/ b[1] = gen[w][s] /\ bnd[w][s] = b[2]
              \/ bnd[w][s] = Contested /\ b \in cand[w][s] /\ b[1] <= gen[w][s]
              \/ /\ b[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b[2])
                 /\ NSealedS(s, gen[w][s], bnd[w][s])
              \/ Void(kv[w], s, b)
            BY <2>0, <1>i DEF LogOKC
        <3>2. gen'[w][s] = gen[w][s] /\ bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s]
            BY <2>2, <1>gen, <1>bnd, <1>cand
        <3>. QED BY <3>1, <3>2, <1>dp, <1>ns, <1>vd, <1>post
    <2>. QED BY <2>v, <2>1, <2>2
<1>LD. LogDead'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW t \in ld'[w][s]
                 PROVE  DeathProof(t)'
        BY DEF LogDead
    <2>1. CASE w = w0 /\ s = s0 /\ t = c[2] BY <2>1, <1>dp, <1>a
    <2>2. CASE t \in ld[w][s] BY <2>2, <1>dp, <1>i, <1>post DEF LogDead
    <2>. QED BY <2>1, <2>2, <1>ld
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged' BY <1>i, <1>post, <1>hv DEF VoteLogged
<1>FA. FrozenAdv' BY <1>i, <1>post DEF FrozenAdv
<1>FS. FrozenStays' BY <1>i, <1>post DEF FrozenStays
<1>SV. SnapVotes' BY <1>i, <1>post, <1>hv DEF SnapVotes
<1>EL. EvLogged' BY <1>i, <1>post DEF EvLogged
<1>SE. SnapEv' BY <1>i, <1>post DEF SnapEv
<1>LI. Lin' BY <1>i, <1>post, <1>cx DEF Lin, StepCovers
<1>VJ. VoteJustC' BY <1>i, <1>hv, <1>nm, <1>ns DEF VoteJustC
<1>SN. SealedNormalC' BY <1>i, <1>sl, <1>ns DEF SealedNormalC
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CResolveInv ==
    ASSUME BaseC, NEW w0 \in Honest, NEW s0 \in Sigils, NEW b, ResolveContested(w0, s0, b),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE others == cand[w0][s0] \ {b}
           ab == \E o \in Own(w0, s0) : o[1] = b[1] /\ o[2] # b[2]
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. /\ act[w0] /\ ~frz[w0] /\ bnd[w0][s0] = Contested /\ b \in cand[w0][s0]
      /\ \/ /\ Sealed(s0, b[1], b[2])
            /\ \A c \in others : c[1] <= b[1]
            /\ gen[w0][s0] <= b[1] + 1
         \/ /\ \A c \in others : c[1] < b[1]
            /\ gen[w0][s0] <= b[1]
      /\ \A c \in others : DeathProof(c[2])
      /\ \A o \in Own(w0, s0) : o[1] <= b[1]
    BY DEF ResolveContested, ResolveTop, ResolveLone, ResolveOK
<1>post. /\ gen'  = [gen  EXCEPT ![w0][s0] = b[1]]
         /\ bnd'  = [bnd  EXCEPT ![w0][s0] = b[2]]
         /\ cand' = [cand EXCEPT ![w0][s0] = {}]
         /\ abst' = [abst EXCEPT ![w0][s0] = ab]
         /\ ld'   = [ld   EXCEPT ![w0][s0] = @ \cup { c[2] : c \in others }]
         /\ UNCHANGED <<votes, act, kv, adv, frz, lg, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF ResolveContested
<1>b. b \in Nat \X Tids /\ b[1] \in Nat /\ b[2] \in Tids BY <1>a, <1>i DEF TypeOK
<1>gn. gen[w0][s0] \in Nat BY <1>i DEF TypeOK
<1>oth. others \subseteq Nat \X Tids BY <1>i DEF TypeOK
<1>gen. \A w \in Honest, s \in Sigils : gen'[w][s] = IF w = w0 /\ s = s0 THEN b[1] ELSE gen[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>bnd. \A w \in Honest, s \in Sigils : bnd'[w][s] = IF w = w0 /\ s = s0 THEN b[2] ELSE bnd[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>cand. \A w \in Honest, s \in Sigils : cand'[w][s] = IF w = w0 /\ s = s0 THEN {} ELSE cand[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>abst. \A w \in Honest, s \in Sigils : abst'[w][s] = IF w = w0 /\ s = s0 THEN ab ELSE abst[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>ld. \A w \in Honest, s \in Sigils :
         ld'[w][s] = IF w = w0 /\ s = s0 THEN ld[w][s] \cup { c[2] : c \in others } ELSE ld[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>post DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>ns. \A s, g, t : NSealedS(s, g, t)' <=> NSealedS(s, g, t) BY <1>post, <1>cx DEF NSealedS
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
    BY <1>post, <1>cx DEF NormalVoteS
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>post DEF Sealed
<1>nsb. Sealed(s0, b[1], b[2]) => NSealedS(s0, b[1], b[2]) BY <1>b, <1>i DEF SealedNormalC
<1>T. TypeOK'
    <2>1. gen' \in [Honest -> [Sigils -> Nat]] BY <1>i, <1>post, <1>b DEF TypeOK
    <2>2. bnd' \in [Honest -> [Sigils -> Tids \cup {NoTid, Contested}]] BY <1>i, <1>post, <1>b DEF TypeOK
    <2>3. cand' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]] BY <1>i, <1>post DEF TypeOK
    <2>4. abst' \in [Honest -> [Sigils -> BOOLEAN]] BY <1>i, <1>post DEF TypeOK
    <2>5. { c[2] : c \in others } \subseteq Tids BY <1>oth
    <2>6. ld' \in [Honest -> [Sigils -> SUBSET Tids]]
        <3>1. ld \in [Honest -> [Sigils -> SUBSET Tids]] BY <1>i DEF TypeOK
        <3>2. ld[w0][s0] \cup { c[2] : c \in others } \in SUBSET Tids BY <3>1, <2>5
        <3>3. ld' = [ld EXCEPT ![w0][s0] = ld[w0][s0] \cup { c[2] : c \in others }] BY <1>post
        <3>. QED BY <3>1, <3>2, <3>3, Except2
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <2>6, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape' BY <1>i, <1>post DEF VotesShape
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], bnd'[w][s] = Contested
                 PROVE  \A g \in Nat, t \in Tids : ~HV(kv[w], w, s, g, t)'
        BY DEF ContestedSilent
    <2>1. ~(w = w0 /\ s = s0) BY <1>bnd, <1>b, ContestedFresh
    <2>. QED BY <2>1, <1>bnd, <1>hv, <1>i, <1>post DEF ContestedSilent
<1>AB. AbstBound'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], abst'[w][s]
                 PROVE  bnd'[w][s] \in Tids
        BY DEF AbstBound
    <2>1. CASE w = w0 /\ s = s0 BY <2>1, <1>bnd, <1>b
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>2, <1>abst, <1>bnd, <1>i, <1>post DEF AbstBound
    <2>. QED BY <2>1, <2>2
<1>OV. OldVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, act'[w], HV(v, w, s, g, t)', v < kv'[w]
                 PROVE  \/ bnd'[w][s] = Contested
                        \/ g < gen'[w][s]
                        \/ g = gen'[w][s] /\ bnd'[w][s] \in Tids /\ (bnd'[w][s] = t \/ abst'[w][s])
        BY DEF OldVotes
    <2>0. HV(v, w, s, g, t) /\ act[w] /\ v < kv[w] BY <1>hv, <1>post
    <2>1. CASE w = w0 /\ s = s0
        <3>1. <<g, t>> \in Own(w0, s0) BY <2>0, <2>1, OwnHV DEF HV
        <3>2. g <= b[1] BY <3>1, <1>a
        <3>3. CASE g < b[1] BY <3>3, <2>1, <1>gen
        <3>4. CASE g = b[1] /\ t = b[2] BY <3>4, <2>1, <1>gen, <1>bnd, <1>b
        <3>5. CASE g = b[1] /\ t # b[2]
            <4>1. ab BY <3>1, <3>5
            <4>. QED BY <4>1, <3>5, <2>1, <1>gen, <1>bnd, <1>abst, <1>b
        <3>. QED BY <3>2, <3>3, <3>4, <3>5, <1>b
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>0, <2>2, <1>gen, <1>bnd, <1>abst, <1>i DEF OldVotes
    <2>. QED BY <2>1, <2>2
<1>CV. CurVote'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  \/ g < gen'[w][s] /\ DeathProof(t)'
                        \/ g = gen'[w][s] /\ bnd'[w][s] = t
        BY DEF CurVote
    <2>0. act[w] /\ HV(kv[w], w, s, g, t) BY <1>hv, <1>post
    <2>1. ~(w = w0 /\ s = s0) BY <2>0, <1>a, <1>i DEF ContestedSilent
    <2>2. \/ g < gen[w][s] /\ DeathProof(t)
          \/ g = gen[w][s] /\ bnd[w][s] = t
        BY <2>0, <1>i DEF CurVote
    <2>. QED BY <2>1, <2>2, <1>gen, <1>bnd, <1>dp
<1>RD. RelDisc' BY <1>i, <1>hv, <1>dp DEF RelDisc
<1>LO. LogOKC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW b2 \in lg'[w][s]
                 PROVE  \/ DeathProof(b2[2])' /\ b2[1] < gen'[w][s]
                        \/ b2[1] = gen'[w][s] /\ bnd'[w][s] = b2[2]
                        \/ bnd'[w][s] = Contested /\ b2 \in cand'[w][s] /\ b2[1] <= gen'[w][s]
                        \/ /\ b2[1] = gen'[w][s] /\ bnd'[w][s] \in Tids /\ DeathProof(b2[2])'
                           /\ NSealedS(s, gen[w][s], bnd[w][s])'
                        \/ Void(kv[w], s, b2)'
        BY DEF LogOKC
    <2>0. b2 \in lg[w][s] /\ act[w] BY <1>post
    <2>t. b2[1] \in Nat /\ b2[2] \in Tids /\ b2 = <<b2[1], b2[2]>> BY <2>0, <1>i DEF TypeOK
    <2>v. CASE w = w0 /\ s = s0 /\ Void(kv[w0], s0, b2)
        BY <2>v, <1>vd, <1>post
    <2>1. CASE w = w0 /\ s = s0 /\ ~Void(kv[w0], s0, b2)
        <3>g. gen'[w0][s0] = b[1] /\ bnd'[w0][s0] = b[2] BY <1>gen, <1>bnd
        <3>n. NSealedS(s0, gen[w0][s0], bnd[w0][s0])' = NSealedS(s0, b[1], b[2])'
            BY <3>g
        <3>1. \/ DeathProof(b2[2]) /\ b2[1] < gen[w0][s0]
              \/ b2[1] = gen[w0][s0] /\ bnd[w0][s0] = b2[2]
              \/ bnd[w0][s0] = Contested /\ b2 \in cand[w0][s0] /\ b2[1] <= gen[w0][s0]
              \/ /\ b2[1] = gen[w0][s0] /\ bnd[w0][s0] \in Tids /\ DeathProof(b2[2])
                 /\ NSealedS(s0, gen[w0][s0], bnd[w0][s0])
            BY <2>0, <2>1, <1>i DEF LogOKC
        (* Every logged bind other than b is dead and below b's generation, or *)
        (* at it if b is sealed.                                                *)
        <3>2. b2 = b \/ (/\ DeathProof(b2[2]) /\ b2[1] <= b[1]
                         /\ b2[1] = b[1] => Sealed(s0, b[1], b[2]))
            <4>1. CASE DeathProof(b2[2]) /\ b2[1] < gen[w0][s0]
                BY <4>1, <2>t, <1>a, <1>b, <1>gn
            <4>2. CASE bnd[w0][s0] = Contested /\ b2 \in cand[w0][s0] /\ b2[1] <= gen[w0][s0]
                BY <4>2, <1>a
            <4>. QED BY <3>1, <4>1, <4>2, <1>a, <2>t, ContestedFresh
        <3>3. CASE b2 = b BY <3>3, <3>g, <2>1
        <3>4. CASE b2 # b /\ b2[1] < b[1] BY <3>2, <3>4, <3>g, <1>dp, <2>1
        <3>5. CASE b2 # b /\ b2[1] = b[1]
            <4>1. DeathProof(b2[2]) BY <3>2, <3>5
            <4>2. b2[2] # b[2] BY <3>5, <2>t, <1>b
            <4>3. NSealedS(s0, b[1], b[2])' BY <3>2, <3>5, <1>nsb, <1>ns
            <4>. QED BY <3>5, <4>1, <4>2, <4>3, <3>g, <3>n, <1>dp, <1>b, <2>1
        <3>. QED BY <3>2, <3>3, <3>4, <3>5, <2>t, <1>b
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. \/ DeathProof(b2[2]) /\ b2[1] < gen[w][s]
              \/ b2[1] = gen[w][s] /\ bnd[w][s] = b2[2]
              \/ bnd[w][s] = Contested /\ b2 \in cand[w][s] /\ b2[1] <= gen[w][s]
              \/ /\ b2[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b2[2])
                 /\ NSealedS(s, gen[w][s], bnd[w][s])
              \/ Void(kv[w], s, b2)
            BY <2>0, <1>i DEF LogOKC
        <3>2. gen'[w][s] = gen[w][s] /\ bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s]
            BY <2>2, <1>gen, <1>bnd, <1>cand
        <3>. QED BY <3>1, <3>2, <1>dp, <1>ns, <1>vd, <1>post
    <2>. QED BY <2>v, <2>1, <2>2
<1>LD. LogDead'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW t \in ld'[w][s]
                 PROVE  DeathProof(t)'
        BY DEF LogDead
    <2>1. CASE w = w0 /\ s = s0 /\ t \in { c[2] : c \in others } BY <2>1, <1>dp, <1>a
    <2>2. CASE t \in ld[w][s] BY <2>2, <1>dp, <1>i, <1>post DEF LogDead
    <2>. QED BY <2>1, <2>2, <1>ld
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged' BY <1>i, <1>post, <1>hv DEF VoteLogged
<1>FA. FrozenAdv' BY <1>i, <1>post DEF FrozenAdv
<1>FS. FrozenStays' BY <1>i, <1>post DEF FrozenStays
<1>SV. SnapVotes' BY <1>i, <1>post, <1>hv DEF SnapVotes
<1>EL. EvLogged' BY <1>i, <1>post DEF EvLogged
<1>SE. SnapEv' BY <1>i, <1>post DEF SnapEv
<1>LI. Lin' BY <1>i, <1>post, <1>cx DEF Lin, StepCovers
<1>VJ. VoteJustC' BY <1>i, <1>hv, <1>nm, <1>ns DEF VoteJustC
<1>SN. SealedNormalC' BY <1>i, <1>sl, <1>ns DEF SealedNormalC
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC


LEMMA CLoneInv ==
    ASSUME BaseC, NEW w0 \in Honest, NEW s0 \in Sigils, NEW b, NEW D, CLoneSurvivor(w0, s0, b, D),
           rc' = rc, rs' = rs
    PROVE  BaseC'
<1> DEFINE ab == \E o \in Own(w0, s0) : o[1] = b[1] /\ o[2] # b[2]
<1>i. /\ TypeOK /\ VotesShape /\ AdvShape /\ NoEquiv /\ ContestedSilent /\ AbstBound
      /\ OldVotes /\ CurVote /\ RelDisc /\ LogOKC /\ LogDead /\ SnapDead /\ VoteLogged
      /\ FrozenAdv /\ FrozenStays /\ SnapVotes /\ EvLogged /\ SnapEv /\ Lin
      /\ VoteJustC /\ SealedNormalC
      /\ FenceShape /\ MirVotes /\ SLin
    BY DEF BaseC
<1>cx. rc' = rc /\ rs' = rs OBVIOUS
<1>vd. \A x, s, y : Void(x, s, y)' <=> Void(x, s, y) BY <1>cx DEF Void, VoidR, FinalR
<1>a. /\ act[w0] /\ ~frz[w0] /\ bnd[w0][s0] = Contested /\ cand[w0][s0] = {b}
      /\ Alive(lg[w0][s0] \ D[s0], ld[w0][s0]) = {b}
      /\ \A b2 \in lg[w0][s0] \ D[s0] :
            b2 # b => (b2[1] < b[1] \/ (Sealed(s0, b[1], b[2]) /\ b2[1] = b[1]))
      /\ \A o \in Own(w0, s0) : o[1] <= b[1]
    BY DEF CLoneSurvivor
<1>D. \A b2 \in D[s0] : Void(kv[w0], s0, b2) BY DEF CLoneSurvivor, DropOK
<1>post. /\ gen'  = [gen  EXCEPT ![w0][s0] = b[1]]
         /\ bnd'  = [bnd  EXCEPT ![w0][s0] = b[2]]
         /\ cand' = [cand EXCEPT ![w0][s0] = {}]
         /\ abst' = [abst EXCEPT ![w0][s0] = ab]
         /\ UNCHANGED <<votes, act, kv, adv, frz, lg, ld, fr, sb, sd, hev, mir, fz, sa>>
    BY DEF CLoneSurvivor
<1>b. b \in Nat \X Tids /\ b[1] \in Nat /\ b[2] \in Tids BY <1>a, <1>i DEF TypeOK
<1>gn. gen[w0][s0] \in Nat BY <1>i DEF TypeOK
<1>gen. \A w \in Honest, s \in Sigils : gen'[w][s] = IF w = w0 /\ s = s0 THEN b[1] ELSE gen[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>bnd. \A w \in Honest, s \in Sigils : bnd'[w][s] = IF w = w0 /\ s = s0 THEN b[2] ELSE bnd[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>cand. \A w \in Honest, s \in Sigils : cand'[w][s] = IF w = w0 /\ s = s0 THEN {} ELSE cand[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>abst. \A w \in Honest, s \in Sigils : abst'[w][s] = IF w = w0 /\ s = s0 THEN ab ELSE abst[w][s]
    BY <1>i, <1>post DEF TypeOK
<1>dp. \A t : DeathProof(t)' <=> DeathProof(t) BY <1>post DEF DeathProof
<1>hv. \A v, w, s, g, t : HV(v, w, s, g, t)' <=> HV(v, w, s, g, t) BY <1>post DEF HV
<1>ns. \A s, g, t : NSealedS(s, g, t)' <=> NSealedS(s, g, t) BY <1>post, <1>cx DEF NSealedS
<1>nm. \A v, w, s, g, t : NormalVoteS(v, w, s, g, t)' <=> NormalVoteS(v, w, s, g, t)
    BY <1>post, <1>cx DEF NormalVoteS
<1>sl. \A s, g, t : Sealed(s, g, t)' <=> Sealed(s, g, t) BY <1>post DEF Sealed
<1>T. TypeOK'
    <2>1. gen' \in [Honest -> [Sigils -> Nat]] BY <1>i, <1>post, <1>b DEF TypeOK
    <2>2. bnd' \in [Honest -> [Sigils -> Tids \cup {NoTid, Contested}]] BY <1>i, <1>post, <1>b DEF TypeOK
    <2>3. cand' \in [Honest -> [Sigils -> SUBSET (Nat \X Tids)]] BY <1>i, <1>post DEF TypeOK
    <2>4. abst' \in [Honest -> [Sigils -> BOOLEAN]] BY <1>i, <1>post DEF TypeOK
    <2>. QED BY <2>1, <2>2, <2>3, <2>4, <1>i, <1>post DEF TypeOK
<1>VS. VotesShape' BY <1>i, <1>post DEF VotesShape
<1>AS. AdvShape' BY <1>i, <1>post DEF AdvShape
<1>NE. NoEquiv' BY <1>i, <1>hv DEF NoEquiv, HonestNoEquiv
<1>CS. ContestedSilent'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], bnd'[w][s] = Contested
                 PROVE  \A g \in Nat, t \in Tids : ~HV(kv[w], w, s, g, t)'
        BY DEF ContestedSilent
    <2>1. ~(w = w0 /\ s = s0) BY <1>bnd, <1>b, ContestedFresh
    <2>. QED BY <2>1, <1>bnd, <1>hv, <1>i, <1>post DEF ContestedSilent
<1>AB. AbstBound'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], abst'[w][s]
                 PROVE  bnd'[w][s] \in Tids
        BY DEF AbstBound
    <2>1. CASE w = w0 /\ s = s0 BY <2>1, <1>bnd, <1>b
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>2, <1>abst, <1>bnd, <1>i, <1>post DEF AbstBound
    <2>. QED BY <2>1, <2>2
<1>OV. OldVotes'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW v \in Vers, NEW g \in Nat,
                        NEW t \in Tids, act'[w], HV(v, w, s, g, t)', v < kv'[w]
                 PROVE  \/ bnd'[w][s] = Contested
                        \/ g < gen'[w][s]
                        \/ g = gen'[w][s] /\ bnd'[w][s] \in Tids /\ (bnd'[w][s] = t \/ abst'[w][s])
        BY DEF OldVotes
    <2>0. HV(v, w, s, g, t) /\ act[w] /\ v < kv[w] BY <1>hv, <1>post
    <2>1. CASE w = w0 /\ s = s0
        <3>1. <<g, t>> \in Own(w0, s0) BY <2>0, <2>1, OwnHV DEF HV
        <3>2. g <= b[1] BY <3>1, <1>a
        <3>3. CASE g < b[1] BY <3>3, <2>1, <1>gen
        <3>4. CASE g = b[1] /\ t = b[2] BY <3>4, <2>1, <1>gen, <1>bnd, <1>b
        <3>5. CASE g = b[1] /\ t # b[2]
            <4>1. ab BY <3>1, <3>5
            <4>. QED BY <4>1, <3>5, <2>1, <1>gen, <1>bnd, <1>abst, <1>b
        <3>. QED BY <3>2, <3>3, <3>4, <3>5, <1>b
    <2>2. CASE ~(w = w0 /\ s = s0) BY <2>0, <2>2, <1>gen, <1>bnd, <1>abst, <1>i DEF OldVotes
    <2>. QED BY <2>1, <2>2
<1>CV. CurVote'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, NEW g \in Nat, NEW t \in Tids,
                        act'[w], HV(kv[w], w, s, g, t)'
                 PROVE  \/ g < gen'[w][s] /\ DeathProof(t)'
                        \/ g = gen'[w][s] /\ bnd'[w][s] = t
        BY DEF CurVote
    <2>0. act[w] /\ HV(kv[w], w, s, g, t) BY <1>hv, <1>post
    <2>1. ~(w = w0 /\ s = s0) BY <2>0, <1>a, <1>i DEF ContestedSilent
    <2>2. \/ g < gen[w][s] /\ DeathProof(t)
          \/ g = gen[w][s] /\ bnd[w][s] = t
        BY <2>0, <1>i DEF CurVote
    <2>. QED BY <2>1, <2>2, <1>gen, <1>bnd, <1>dp
<1>RD. RelDisc' BY <1>i, <1>hv, <1>dp DEF RelDisc
<1>LO. LogOKC'
    <2> SUFFICES ASSUME NEW w \in Honest, NEW s \in Sigils, act'[w], NEW b2 \in lg'[w][s]
                 PROVE  \/ DeathProof(b2[2])' /\ b2[1] < gen'[w][s]
                        \/ b2[1] = gen'[w][s] /\ bnd'[w][s] = b2[2]
                        \/ bnd'[w][s] = Contested /\ b2 \in cand'[w][s] /\ b2[1] <= gen'[w][s]
                        \/ /\ b2[1] = gen'[w][s] /\ bnd'[w][s] \in Tids /\ DeathProof(b2[2])'
                           /\ NSealedS(s, gen[w][s], bnd[w][s])'
                        \/ Void(kv[w], s, b2)'
        BY DEF LogOKC
    <2>0. b2 \in lg[w][s] /\ act[w] BY <1>post
    <2>t. b2[1] \in Nat /\ b2[2] \in Tids /\ b2 = <<b2[1], b2[2]>> BY <2>0, <1>i DEF TypeOK
    <2>v. CASE w = w0 /\ s = s0 /\ b2 \in D[s0]
        <3>1. Void(kv[w0], s0, b2) BY <2>v, <1>D
        <3>. QED BY <3>1, <2>v, <1>vd, <1>post
    <2>1. CASE w = w0 /\ s = s0 /\ b2 \notin D[s0]
        <3>g. gen'[w0][s0] = b[1] /\ bnd'[w0][s0] = b[2] BY <1>gen, <1>bnd
        (* Every logged bind other than b is dead (it is not alive) and below *)
        (* b's generation, or at it with a seal for b.                        *)
        <3>1. b2 # b => DeathProof(b2[2])
            <4>1. SUFFICES ASSUME b2 # b PROVE DeathProof(b2[2]) OBVIOUS
            <4>2. b2[2] \in ld[w0][s0] BY <4>1, <2>0, <2>1, <1>a DEF Alive
            <4>. QED BY <4>2, <2>0, <2>1, <1>i DEF LogDead
        <3>2. CASE b2 = b BY <3>2, <3>g, <2>1
        <3>3. CASE b2 # b /\ b2[1] < b[1] BY <3>1, <3>3, <3>g, <1>dp, <2>1
        <3>4. CASE b2 # b /\ b2[1] = b[1]
            <4>1. Sealed(s0, b[1], b[2]) BY <3>4, <2>0, <2>1, <1>a
            <4>2. NSealedS(s0, b[1], b[2]) BY <4>1, <1>b, <1>i DEF SealedNormalC
            <4>3. NSealedS(s0, b[1], b[2])' BY <4>2, <1>ns
            <4>4. b2[2] # b[2] BY <3>4, <2>t, <1>b
            <4>. QED BY <3>1, <3>4, <4>3, <3>g, <1>dp, <1>b, <2>1
        <3>5. CASE b2 # b /\ b2[1] > b[1]
            BY <3>5, <2>0, <2>1, <2>t, <1>a, <1>b
        <3>. QED BY <3>2, <3>3, <3>4, <3>5, <2>t, <1>b
    <2>2. CASE ~(w = w0 /\ s = s0)
        <3>1. \/ DeathProof(b2[2]) /\ b2[1] < gen[w][s]
              \/ b2[1] = gen[w][s] /\ bnd[w][s] = b2[2]
              \/ bnd[w][s] = Contested /\ b2 \in cand[w][s] /\ b2[1] <= gen[w][s]
              \/ /\ b2[1] = gen[w][s] /\ bnd[w][s] \in Tids /\ DeathProof(b2[2])
                 /\ NSealedS(s, gen[w][s], bnd[w][s])
              \/ Void(kv[w], s, b2)
            BY <2>0, <1>i DEF LogOKC
        <3>2. gen'[w][s] = gen[w][s] /\ bnd'[w][s] = bnd[w][s] /\ cand'[w][s] = cand[w][s]
            BY <2>2, <1>gen, <1>bnd, <1>cand
        <3>. QED BY <3>1, <3>2, <1>dp, <1>ns, <1>vd, <1>post
    <2>. QED BY <2>v, <2>1, <2>2
<1>LD. LogDead' BY <1>i, <1>post, <1>dp DEF LogDead
<1>SD. SnapDead' BY <1>i, <1>post, <1>dp DEF SnapDead
<1>VL. VoteLogged' BY <1>i, <1>post, <1>hv DEF VoteLogged
<1>FA. FrozenAdv' BY <1>i, <1>post DEF FrozenAdv
<1>FS. FrozenStays' BY <1>i, <1>post DEF FrozenStays
<1>SV. SnapVotes' BY <1>i, <1>post, <1>hv DEF SnapVotes
<1>EL. EvLogged' BY <1>i, <1>post DEF EvLogged
<1>SE. SnapEv' BY <1>i, <1>post DEF SnapEv
<1>LI. Lin' BY <1>i, <1>post, <1>cx DEF Lin, StepCovers
<1>VJ. VoteJustC' BY <1>i, <1>hv, <1>nm, <1>ns DEF VoteJustC
<1>SN. SealedNormalC' BY <1>i, <1>sl, <1>ns DEF SealedNormalC
<1>FN. FenceShape' BY <1>i, <1>post DEF FenceShape
<1>MV. MirVotes' BY <1>i, <1>hv, <1>post DEF MirVotes, MirQ
<1>SY. SLin' BY <1>i, <1>post, <1>cx DEF SLin, StepCovers
<1>. QED BY <1>T, <1>VS, <1>AS, <1>NE, <1>CS, <1>AB, <1>OV, <1>CV, <1>RD, <1>LO, <1>LD,
            <1>SD, <1>VL, <1>FA, <1>FS, <1>SV, <1>EL, <1>SE, <1>LI, <1>VJ, <1>SN,
            <1>FN, <1>MV, <1>SY DEF BaseC
=============================================================================
