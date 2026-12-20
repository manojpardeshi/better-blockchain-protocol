(* automatically generated -- do not edit manually *)
theory SigilWalletProofs imports Constant Zenon begin
ML_command \<open> writeln ("*** TLAPS PARSED\n"); \<close>
consts
  "isReal" :: c
  "isa_slas_a" :: "[c,c] => c"
  "isa_bksl_diva" :: "[c,c] => c"
  "isa_perc_a" :: "[c,c] => c"
  "isa_peri_peri_a" :: "[c,c] => c"
  "isInfinity" :: c
  "isa_lbrk_rbrk_a" :: "[c] => c"
  "isa_less_more_a" :: "[c] => c"

lemma ob'137:
(* usable definition CONSTANT_IsFiniteSet_ suppressed *)
(* usable definition CONSTANT_Cardinality_ suppressed *)
(* usable definition CONSTANT_MapThenFoldSet_ suppressed *)
(* usable definition CONSTANT_Restrict_ suppressed *)
(* usable definition CONSTANT_RestrictDomain_ suppressed *)
(* usable definition CONSTANT_RestrictValues_ suppressed *)
(* usable definition CONSTANT_IsRestriction_ suppressed *)
(* usable definition CONSTANT_Range_ suppressed *)
(* usable definition CONSTANT_Pointwise_ suppressed *)
(* usable definition CONSTANT_Inverse_ suppressed *)
(* usable definition CONSTANT_AntiFunction_ suppressed *)
(* usable definition CONSTANT_IsInjective_ suppressed *)
(* usable definition CONSTANT_Injection_ suppressed *)
(* usable definition CONSTANT_Surjection_ suppressed *)
(* usable definition CONSTANT_Bijection_ suppressed *)
(* usable definition CONSTANT_ExistsInjection_ suppressed *)
(* usable definition CONSTANT_ExistsSurjection_ suppressed *)
(* usable definition CONSTANT_ExistsBijection_ suppressed *)
(* usable definition CONSTANT_FoldFunctionOnSet_ suppressed *)
(* usable definition CONSTANT_FoldFunction_ suppressed *)
(* usable definition CONSTANT_SumFunctionOnSet_ suppressed *)
(* usable definition CONSTANT_SumFunction_ suppressed *)
(* usable definition CONSTANT_NatInductiveDefHypothesis_ suppressed *)
(* usable definition CONSTANT_NatInductiveDefConclusion_ suppressed *)
(* usable definition CONSTANT_FiniteNatInductiveDefHypothesis_ suppressed *)
(* usable definition CONSTANT_FiniteNatInductiveDefConclusion_ suppressed *)
(* usable definition CONSTANT_IsTransitivelyClosedOn_ suppressed *)
(* usable definition CONSTANT_IsWellFoundedOn_ suppressed *)
(* usable definition CONSTANT_SetLessThan_ suppressed *)
(* usable definition CONSTANT_WFDefOn_ suppressed *)
(* usable definition CONSTANT_OpDefinesFcn_ suppressed *)
(* usable definition CONSTANT_WFInductiveDefines_ suppressed *)
(* usable definition CONSTANT_WFInductiveUnique_ suppressed *)
(* usable definition CONSTANT_TransitiveClosureOn_ suppressed *)
(* usable definition CONSTANT_OpToRel_ suppressed *)
(* usable definition CONSTANT_PreImage_ suppressed *)
(* usable definition CONSTANT_LexPairOrdering_ suppressed *)
(* usable definition CONSTANT_LexProductOrdering_ suppressed *)
(* usable definition CONSTANT_FiniteSubsetsOf_ suppressed *)
(* usable definition CONSTANT_StrictSubsetOrdering_ suppressed *)
(* usable definition CONSTANT_EnabledWrapper_ suppressed *)
(* usable definition CONSTANT_CdotWrapper_ suppressed *)
fixes a_CONSTANTunde_Honestunde_a
fixes a_CONSTANTunde_Byzunde_a
fixes a_CONSTANTunde_Tidsunde_a
(* usable definition CONSTANT_Members_ suppressed *)
(* usable definition CONSTANT_N_ suppressed *)
(* usable definition CONSTANT_F_ suppressed *)
(* usable definition CONSTANT_Q_ suppressed *)
fixes a_VARIABLEunde_holdunde_a a_VARIABLEunde_holdunde_a'
fixes a_VARIABLEunde_bvoteunde_a a_VARIABLEunde_bvoteunde_a'
fixes a_VARIABLEunde_liveunde_a a_VARIABLEunde_liveunde_a'
fixes a_VARIABLEunde_signedunde_a a_VARIABLEunde_signedunde_a'
fixes a_VARIABLEunde_releasedunde_a a_VARIABLEunde_releasedunde_a'
(* usable definition STATE_vars_ suppressed *)
(* usable definition STATE_Sealed_ suppressed *)
(* usable definition STATE_TypeOK_ suppressed *)
(* usable definition CONSTANT_Kinds_ suppressed *)
(* usable definition CONSTANT_PairsOf_ suppressed *)
(* usable definition CONSTANT_Rp_ suppressed *)
(* usable definition CONSTANT_Reporters_ suppressed *)
(* usable definition STATE_Passes_ suppressed *)
assumes v'143: "(a_STATEunde_TypeOKunde_a)"
fixes a_CONSTANTunde_tunde_a
assumes a_CONSTANTunde_tunde_a_in : "(a_CONSTANTunde_tunde_a \<in> (a_CONSTANTunde_Tidsunde_a))"
fixes a_CONSTANTunde_Sunde_a
fixes a_CONSTANTunde_Repunde_a
fixes a_CONSTANTunde_Kindunde_a
assumes v'148: "((((((a_CONSTANTunde_Sunde_a) \<subseteq> (a_CONSTANTunde_Membersunde_a))) \<and> ((leq (((a_CONSTANTunde_Cardinalityunde_a ((a_CONSTANTunde_Sunde_a)))), (a_CONSTANTunde_Funde_a)))))) & (((a_CONSTANTunde_Repunde_a) \<in> ([(a_CONSTANTunde_Membersunde_a) \<rightarrow> ((SUBSET (((a_CONSTANTunde_Tidsunde_a) \\ ({(a_CONSTANTunde_tunde_a)})))))]))) & (((a_CONSTANTunde_Kindunde_a) \<in> ([((a_CONSTANTunde_PairsOfunde_a ((a_CONSTANTunde_Repunde_a)))) \<rightarrow> (a_CONSTANTunde_Kindsunde_a)]))) & (\<forall> a_CONSTANTunde_wunde_a \<in> (((a_CONSTANTunde_Honestunde_a) \\ (a_CONSTANTunde_Sunde_a))) : (\<forall> a_CONSTANTunde_uunde_a \<in> (((a_CONSTANTunde_Tidsunde_a) \\ ({(a_CONSTANTunde_tunde_a)}))) : (((((a_CONSTANTunde_wunde_a) \<in> (fapply ((a_VARIABLEunde_holdunde_a), (a_CONSTANTunde_uunde_a))))) \<Rightarrow> (((a_CONSTANTunde_uunde_a) \<in> (fapply ((a_CONSTANTunde_Repunde_a), (a_CONSTANTunde_wunde_a))))))))) & (\<forall> a_CONSTANTunde_wunde_a \<in> (a_CONSTANTunde_Honestunde_a) : (\<forall> a_CONSTANTunde_uunde_a \<in> (fapply ((a_CONSTANTunde_Repunde_a), (a_CONSTANTunde_wunde_a))) : ((((fapply ((a_CONSTANTunde_Kindunde_a), (<<(a_CONSTANTunde_wunde_a), (a_CONSTANTunde_uunde_a)>>))) \<noteq> (''I''))) & (((((fapply ((a_CONSTANTunde_Kindunde_a), (<<(a_CONSTANTunde_wunde_a), (a_CONSTANTunde_uunde_a)>>))) = (''U''))) \<Rightarrow> ((a_STATEunde_Sealedunde_a ((a_CONSTANTunde_uunde_a))))))))))"
assumes v'149: "((a_STATEunde_Passesunde_a ((a_CONSTANTunde_Sunde_a), (a_CONSTANTunde_Repunde_a), (a_CONSTANTunde_Kindunde_a))))"
fixes a_CONSTANTunde_uunde_a
assumes a_CONSTANTunde_uunde_a_in : "(a_CONSTANTunde_uunde_a \<in> (((a_CONSTANTunde_Tidsunde_a) \\ ({(a_CONSTANTunde_tunde_a)}))))"
assumes v'161: "((((a_CONSTANTunde_Reportersunde_a ((a_CONSTANTunde_Sunde_a), (a_CONSTANTunde_Repunde_a), (a_CONSTANTunde_Kindunde_a)))) = ({})))"
shows "((leq (((a_CONSTANTunde_Cardinalityunde_a ((((a_CONSTANTunde_Sunde_a) \<union> ((a_CONSTANTunde_Reportersunde_a ((a_CONSTANTunde_Sunde_a), (a_CONSTANTunde_Repunde_a), (a_CONSTANTunde_Kindunde_a))))))))), (a_CONSTANTunde_Funde_a))))"(is "PROP ?ob'137")
proof -
ML_command \<open> writeln "*** TLAPS ENTER 137"; \<close>
show "PROP ?ob'137"

(* BEGIN ZENON INPUT
;; file='.tlacache/SigilWalletProofs.tlaps/tlapm_4b556f.znn'; file_ml='".tlacache/SigilWalletProofs.tlaps/tlapm_4b556f.znn"'; PATH='/root/.cache/sigil-tla/tlapm-1.6.0-pre-99db29f119cb/tlapm/lib/tlapm/backends/bin:/root/.claude/rm-guard/4636c235a19d8734e88124cc780a41c7/refuse:/nix/var/nix/profiles/default/bin:/root/.local/bin:/root/.cargo/bin:/usr/local/go/bin:/opt/node22/bin:/opt/maven/bin:/opt/gradle/bin:/opt/rbenv/bin:/root/.bun/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin'; zenon -p0 -x tla -oisar -max-time 1d "$file" >'.tlacache/SigilWalletProofs.tlaps/tlapm_4b556f.znn.out'
;; obligation #137
$hyp "v'143" a_STATEunde_TypeOKunde_a
$hyp "a_CONSTANTunde_tunde_a_in" (TLA.in a_CONSTANTunde_tunde_a a_CONSTANTunde_Tidsunde_a)
$hyp "v'148" (/\ (/\ (TLA.subseteq a_CONSTANTunde_Sunde_a
a_CONSTANTunde_Membersunde_a)
(arith.le (a_CONSTANTunde_Cardinalityunde_a a_CONSTANTunde_Sunde_a)
a_CONSTANTunde_Funde_a)) (TLA.in a_CONSTANTunde_Repunde_a
(TLA.FuncSet a_CONSTANTunde_Membersunde_a (TLA.SUBSET (TLA.setminus a_CONSTANTunde_Tidsunde_a
(TLA.set a_CONSTANTunde_tunde_a))))) (TLA.in a_CONSTANTunde_Kindunde_a
(TLA.FuncSet (a_CONSTANTunde_PairsOfunde_a a_CONSTANTunde_Repunde_a) a_CONSTANTunde_Kindsunde_a))
(TLA.bAll (TLA.setminus a_CONSTANTunde_Honestunde_a
a_CONSTANTunde_Sunde_a) ((a_CONSTANTunde_wunde_a) (TLA.bAll (TLA.setminus a_CONSTANTunde_Tidsunde_a
(TLA.set a_CONSTANTunde_tunde_a)) ((a_CONSTANTunde_uunde_a) (=> (TLA.in a_CONSTANTunde_wunde_a
(TLA.fapply a_VARIABLEunde_holdunde_a a_CONSTANTunde_uunde_a))
(TLA.in a_CONSTANTunde_uunde_a
(TLA.fapply a_CONSTANTunde_Repunde_a a_CONSTANTunde_wunde_a)))))))
(TLA.bAll a_CONSTANTunde_Honestunde_a ((a_CONSTANTunde_wunde_a) (TLA.bAll (TLA.fapply a_CONSTANTunde_Repunde_a a_CONSTANTunde_wunde_a) ((a_CONSTANTunde_uunde_a) (/\ (-. (= (TLA.fapply a_CONSTANTunde_Kindunde_a (TLA.tuple a_CONSTANTunde_wunde_a
a_CONSTANTunde_uunde_a)) "I"))
(=> (= (TLA.fapply a_CONSTANTunde_Kindunde_a (TLA.tuple a_CONSTANTunde_wunde_a
a_CONSTANTunde_uunde_a)) "U")
(a_STATEunde_Sealedunde_a a_CONSTANTunde_uunde_a))))))))
$hyp "v'149" (a_STATEunde_Passesunde_a a_CONSTANTunde_Sunde_a
a_CONSTANTunde_Repunde_a
a_CONSTANTunde_Kindunde_a)
$hyp "a_CONSTANTunde_uunde_a_in" (TLA.in a_CONSTANTunde_uunde_a (TLA.setminus a_CONSTANTunde_Tidsunde_a
(TLA.set a_CONSTANTunde_tunde_a)))
$hyp "v'161" (= (a_CONSTANTunde_Reportersunde_a a_CONSTANTunde_Sunde_a
a_CONSTANTunde_Repunde_a a_CONSTANTunde_Kindunde_a)
TLA.emptyset)
$goal (arith.le (a_CONSTANTunde_Cardinalityunde_a (TLA.cup a_CONSTANTunde_Sunde_a
(a_CONSTANTunde_Reportersunde_a a_CONSTANTunde_Sunde_a
a_CONSTANTunde_Repunde_a a_CONSTANTunde_Kindunde_a)))
a_CONSTANTunde_Funde_a)
END ZENON  INPUT *)
(* PROOF-FOUND *)
(* BEGIN-PROOF *)
proof (rule zenon_nnpp)
 have z_Hc:"(((a_CONSTANTunde_Sunde_a \\subseteq a_CONSTANTunde_Membersunde_a)&(a_CONSTANTunde_Cardinalityunde_a(a_CONSTANTunde_Sunde_a) <= a_CONSTANTunde_Funde_a))&((a_CONSTANTunde_Repunde_a \\in FuncSet(a_CONSTANTunde_Membersunde_a, SUBSET((a_CONSTANTunde_Tidsunde_a \\ {a_CONSTANTunde_tunde_a}))))&((a_CONSTANTunde_Kindunde_a \\in FuncSet(a_CONSTANTunde_PairsOfunde_a(a_CONSTANTunde_Repunde_a), a_CONSTANTunde_Kindsunde_a))&(bAll((a_CONSTANTunde_Honestunde_a \\ a_CONSTANTunde_Sunde_a), (\<lambda>a_CONSTANTunde_wunde_a. bAll((a_CONSTANTunde_Tidsunde_a \\ {a_CONSTANTunde_tunde_a}), (\<lambda>a_CONSTANTunde_uunde_a. ((a_CONSTANTunde_wunde_a \\in (a_VARIABLEunde_holdunde_a[a_CONSTANTunde_uunde_a]))=>(a_CONSTANTunde_uunde_a \\in (a_CONSTANTunde_Repunde_a[a_CONSTANTunde_wunde_a])))))))&bAll(a_CONSTANTunde_Honestunde_a, (\<lambda>a_CONSTANTunde_wunde_a. bAll((a_CONSTANTunde_Repunde_a[a_CONSTANTunde_wunde_a]), (\<lambda>a_CONSTANTunde_uunde_a. (((a_CONSTANTunde_Kindunde_a[<<a_CONSTANTunde_wunde_a, a_CONSTANTunde_uunde_a>>])~=''I'')&(((a_CONSTANTunde_Kindunde_a[<<a_CONSTANTunde_wunde_a, a_CONSTANTunde_uunde_a>>])=''U'')=>a_STATEunde_Sealedunde_a(a_CONSTANTunde_uunde_a)))))))))))" (is "?z_hh&?z_ho")
 using v'148 by blast
 have z_Hf:"(a_CONSTANTunde_Reportersunde_a(a_CONSTANTunde_Sunde_a, a_CONSTANTunde_Repunde_a, a_CONSTANTunde_Kindunde_a)={})" (is "?z_hcf=_")
 using v'161 by blast
 assume z_Hg:"(~(a_CONSTANTunde_Cardinalityunde_a((a_CONSTANTunde_Sunde_a \\cup ?z_hcf)) <= a_CONSTANTunde_Funde_a))" (is "~?z_hch")
 have z_Hh: "?z_hh" (is "?z_hi&?z_hl")
 by (rule zenon_and_0 [OF z_Hc])
 have z_Hl: "?z_hl"
 by (rule zenon_and_1 [OF z_Hh])
 show FALSE
 proof (rule notE [OF z_Hg])
  have z_Hck: "(a_CONSTANTunde_Cardinalityunde_a(a_CONSTANTunde_Sunde_a)=a_CONSTANTunde_Cardinalityunde_a((a_CONSTANTunde_Sunde_a \\cup ?z_hcf)))" (is "?z_hm=?z_hci")
  proof (rule zenon_nnpp [of "(?z_hm=?z_hci)"])
   assume z_Hcl:"(?z_hm~=?z_hci)"
   show FALSE
   proof (rule zenon_noteq [of "?z_hci"])
    have z_Hcm: "(a_CONSTANTunde_Sunde_a=(a_CONSTANTunde_Sunde_a \\cup ?z_hcf))" (is "_=?z_hcj")
    proof (rule zenon_nnpp [of "(a_CONSTANTunde_Sunde_a=?z_hcj)"])
     assume z_Hcn:"(a_CONSTANTunde_Sunde_a~=?z_hcj)"
     have z_Hco: "(~(\\A zenon_Vrb:((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj))))" (is "~(\\A x : ?z_hcu(x))")
     by (rule zenon_notsetequal_0 [of "a_CONSTANTunde_Sunde_a" "?z_hcj", OF z_Hcn])
     have z_Hcv: "(\\E zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj))))" (is "\\E x : ?z_hcx(x)")
     by (rule zenon_notallex_0 [of "?z_hcu", OF z_Hco])
     have z_Hcy: "?z_hcx((CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj)))))" (is "~(?z_hda<=>?z_hdb)")
     by (rule zenon_ex_choose_0 [of "?z_hcx", OF z_Hcv])
     show FALSE
     proof (rule zenon_notequiv [OF z_Hcy])
      assume z_Hdc:"(~?z_hda)"
      assume z_Hdb:"?z_hdb"
      show FALSE
      proof (rule zenon_in_cup [of "(CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj))))" "a_CONSTANTunde_Sunde_a" "?z_hcf", OF z_Hdb])
       assume z_Hda:"?z_hda"
       show FALSE
       by (rule notE [OF z_Hdc z_Hda])
      next
       assume z_Hdd:"((CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj)))) \\in ?z_hcf)" (is "?z_hdd")
       have z_Hde: "((CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj)))) \\in {})" (is "?z_hde")
       by (rule subst [where P="(\<lambda>zenon_Vyi. ((CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj)))) \\in zenon_Vyi))", OF z_Hf z_Hdd])
       show FALSE
       by (rule zenon_in_emptyset [of "(CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj))))", OF z_Hde])
      qed
     next
      assume z_Hda:"?z_hda"
      assume z_Hdi:"(~?z_hdb)"
      have z_Hdc: "(~?z_hda)"
      by (rule zenon_notin_cup_0 [of "(CHOOSE zenon_Vrb:(~((zenon_Vrb \\in a_CONSTANTunde_Sunde_a)<=>(zenon_Vrb \\in ?z_hcj))))" "a_CONSTANTunde_Sunde_a" "?z_hcf", OF z_Hdi])
      show FALSE
      by (rule notE [OF z_Hdc z_Hda])
     qed
    qed
    have z_Hdj: "(?z_hci~=?z_hci)"
    by (rule subst [where P="(\<lambda>zenon_Vpb. (a_CONSTANTunde_Cardinalityunde_a(zenon_Vpb)~=?z_hci))", OF z_Hcm], fact z_Hcl)
    thus "(?z_hci~=?z_hci)" .
   qed
  qed
  have z_Hch: "?z_hch"
  by (rule subst [where P="(\<lambda>zenon_Vx. (zenon_Vx <= a_CONSTANTunde_Funde_a))", OF z_Hck], fact z_Hl)
  thus "?z_hch" .
 qed
qed
(* END-PROOF *)
ML_command \<open> writeln "*** TLAPS EXIT 137"; \<close> qed
end
