import RequestProject.PNCohomology.PNCoverTwistComparisonCore
import RequestProject.PNCohomology.CechLaurent
import RequestProject.PNCohomology.PNStructure
import RequestProject.PNCohomology.CechDerivedNaturalityCore

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.PNCoh.twistTrivialOn
#print axioms ArithCoh.PNCoh.twistTrivialOn
#check @ArithCoh.PNCoh.PNTwist_localizesOn
#print axioms ArithCoh.PNCoh.PNTwist_localizesOn
#check @ArithCoh.PNCoh.PNTwist_Hq_stdInter_subsingleton
#print axioms ArithCoh.PNCoh.PNTwist_Hq_stdInter_subsingleton
#check @ArithCoh.PNCoh.twistAbN
#print axioms ArithCoh.PNCoh.twistAbN
#check @ArithCoh.PNCoh.pn_acyclic
#print axioms ArithCoh.PNCoh.pn_acyclic
#check @ArithCoh.PNCoh.pnCechClass
#print axioms ArithCoh.PNCoh.pnCechClass
#check @ArithCoh.PNCoh.pn_cechClass_surjective
#print axioms ArithCoh.PNCoh.pn_cechClass_surjective
#check @ArithCoh.PNCoh.pn_cechClass_eq_zero_iff
#print axioms ArithCoh.PNCoh.pn_cechClass_eq_zero_iff
#check @ArithCoh.PNCoh.pn_Hsucc_subsingleton_of_exactAt
#print axioms ArithCoh.PNCoh.pn_Hsucc_subsingleton_of_exactAt
#check @ArithCoh.PNCoh.bo
#print axioms ArithCoh.PNCoh.bo
#check @ArithCoh.PNCoh.Xprod_eq_mul
#print axioms ArithCoh.PNCoh.Xprod_eq_mul
#check @ArithCoh.PNCoh.Xprod_erase_mem
#print axioms ArithCoh.PNCoh.Xprod_erase_mem
#check @ArithCoh.PNCoh.twistRes_twistRes
#print axioms ArithCoh.PNCoh.twistRes_twistRes
#check @ArithCoh.PNCoh.twistRes_refl
#print axioms ArithCoh.PNCoh.twistRes_refl
#check @ArithCoh.PNCoh.sectionEquiv_val_congr
#print axioms ArithCoh.PNCoh.sectionEquiv_val_congr
#check @ArithCoh.PNCoh.secDeg
#print axioms ArithCoh.PNCoh.secDeg
#check @ArithCoh.PNCoh.Λ
#print axioms ArithCoh.PNCoh.Λ
#check @ArithCoh.PNCoh.Λ_apply
#print axioms ArithCoh.PNCoh.Λ_apply
#check @ArithCoh.PNCoh.Λ_res
#print axioms ArithCoh.PNCoh.Λ_res
#check @ArithCoh.PNCoh.Λ_injective
#print axioms ArithCoh.PNCoh.Λ_injective
#check @ArithCoh.PNCoh.mem_range_Λ_iff
#print axioms ArithCoh.PNCoh.mem_range_Λ_iff
#check @ArithCoh.PNCoh.pnS
#print axioms ArithCoh.PNCoh.pnS
#check @ArithCoh.PNCoh.pnS_ρ
#print axioms ArithCoh.PNCoh.pnS_ρ
#check @ArithCoh.PNCoh.ΛC
#print axioms ArithCoh.PNCoh.ΛC
#check @ArithCoh.PNCoh.ΛC_pos
#print axioms ArithCoh.PNCoh.ΛC_pos
#check @ArithCoh.PNCoh.ΛC_empty
#print axioms ArithCoh.PNCoh.ΛC_empty
#check @ArithCoh.PNCoh.ΛC_add
#print axioms ArithCoh.PNCoh.ΛC_add
#check @ArithCoh.PNCoh.ΛC_sub
#print axioms ArithCoh.PNCoh.ΛC_sub
#check @ArithCoh.PNCoh.ΛC_zero
#print axioms ArithCoh.PNCoh.ΛC_zero
#check @ArithCoh.PNCoh.ΛC_d
#print axioms ArithCoh.PNCoh.ΛC_d
#check @ArithCoh.PNCoh.ΛC_adm
#print axioms ArithCoh.PNCoh.ΛC_adm
#check @ArithCoh.PNCoh.ΛC_eq_zero_iff
#print axioms ArithCoh.PNCoh.ΛC_eq_zero_iff
#check @ArithCoh.PNCoh.ΛC_injective
#print axioms ArithCoh.PNCoh.ΛC_injective
#check @ArithCoh.PNCoh.ΛC_surjective
#print axioms ArithCoh.PNCoh.ΛC_surjective
#check @ArithCoh.PNCoh.ΛC_conc
#print axioms ArithCoh.PNCoh.ΛC_conc
#check @ArithCoh.PNCoh.conc_of_ΛC
#print axioms ArithCoh.PNCoh.conc_of_ΛC
#check @ArithCoh.PNCoh.d_empty
#print axioms ArithCoh.PNCoh.d_empty
#check @ArithCoh.PNCoh.pn_exactAt_middle
#print axioms ArithCoh.PNCoh.pn_exactAt_middle
#check @ArithCoh.PNCoh.pn_top_coboundary_iff
#print axioms ArithCoh.PNCoh.pn_top_coboundary_iff
#check @ArithCoh.PNCoh.constZeroN
#print axioms ArithCoh.PNCoh.constZeroN
#check @ArithCoh.PNCoh.cstN
#print axioms ArithCoh.PNCoh.cstN
#check @ArithCoh.PNCoh.val_cstN
#print axioms ArithCoh.PNCoh.val_cstN
#check @ArithCoh.PNCoh.basicOpen_ι_pnStruct
#print axioms ArithCoh.PNCoh.basicOpen_ι_pnStruct
#check @ArithCoh.PNCoh.res_baseHom_pnStruct
#print axioms ArithCoh.PNCoh.res_baseHom_pnStruct
#check @ArithCoh.PNCoh.single_zero_mul
#print axioms ArithCoh.PNCoh.single_zero_mul
#check @ArithCoh.PNCoh.Λ_baseAct
#print axioms ArithCoh.PNCoh.Λ_baseAct
#check @ArithCoh.CechRes.cechClass_add
#print axioms ArithCoh.CechRes.cechClass_add
#check @ArithCoh.CechRes.cechClass_map
#print axioms ArithCoh.CechRes.cechClass_map
