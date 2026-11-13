import RequestProject.PNCohomology.CanonicalTwistFractionAdapterCore
import RequestProject.PNCohomology.LaurentEmbed

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.PN.secAwayG
#print axioms ArithCoh.PN.secAwayG
#check @ArithCoh.PN.secAwayG_symm_apply
#print axioms ArithCoh.PN.secAwayG_symm_apply
#check @ArithCoh.PN.secAwayG_awayToSection
#print axioms ArithCoh.PN.secAwayG_awayToSection
#check @ArithCoh.PN.awayToSection_resO
#print axioms ArithCoh.PN.awayToSection_resO
#check @ArithCoh.PN.secToLoc
#print axioms ArithCoh.PN.secToLoc
#check @ArithCoh.PN.secToLoc_apply
#print axioms ArithCoh.PN.secToLoc_apply
#check @ArithCoh.PN.secToLoc_injective
#print axioms ArithCoh.PN.secToLoc_injective
#check @ArithCoh.PN.secToLoc_awayToSection
#print axioms ArithCoh.PN.secToLoc_awayToSection
#check @ArithCoh.PN.secToLoc_congr
#print axioms ArithCoh.PN.secToLoc_congr
#check @ArithCoh.PN.secToLoc_resO
#print axioms ArithCoh.PN.secToLoc_resO
#check @ArithCoh.Projective.twistCoord
#print axioms ArithCoh.Projective.twistCoord
#check @ArithCoh.Projective.twistRes
#print axioms ArithCoh.Projective.twistRes
#check @ArithCoh.Projective.twistCoord_res
#print axioms ArithCoh.Projective.twistCoord_res
#check @ArithCoh.Projective.away_smul_def
#print axioms ArithCoh.Projective.away_smul_def
#check @ArithCoh.Projective.basicOpen_le_std
#print axioms ArithCoh.Projective.basicOpen_le_std
#check @ArithCoh.Projective.frameN
#print axioms ArithCoh.Projective.frameN
#check @ArithCoh.Projective.sectionEquiv
#print axioms ArithCoh.Projective.sectionEquiv
#check @ArithCoh.Projective.sectionEquiv_val
#print axioms ArithCoh.Projective.sectionEquiv_val
#check @ArithCoh.Projective.frameN_eq_coordinatePower
#print axioms ArithCoh.Projective.frameN_eq_coordinatePower
#check @ArithCoh.Projective.sectionEquiv_val_eq_canonical
#print axioms ArithCoh.Projective.sectionEquiv_val_eq_canonical
#check @ArithCoh.Projective.sectionEquiv_indep
#print axioms ArithCoh.Projective.sectionEquiv_indep
#check @ArithCoh.Projective.sectionEquiv_res_val
#print axioms ArithCoh.Projective.sectionEquiv_res_val
#check @ArithCoh.PNCoh.LR
#print axioms ArithCoh.PNCoh.LR
#check @ArithCoh.PNCoh.expHom
#print axioms ArithCoh.PNCoh.expHom
#check @ArithCoh.PNCoh.expHom_apply
#print axioms ArithCoh.PNCoh.expHom_apply
#check @ArithCoh.PNCoh.expHom_injective
#print axioms ArithCoh.PNCoh.expHom_injective
#check @ArithCoh.PNCoh.polyToL
#print axioms ArithCoh.PNCoh.polyToL
#check @ArithCoh.PNCoh.polyToL_apply
#print axioms ArithCoh.PNCoh.polyToL_apply
#check @ArithCoh.PNCoh.polyToL_injective
#print axioms ArithCoh.PNCoh.polyToL_injective
#check @ArithCoh.PNCoh.polyToL_monomial
#print axioms ArithCoh.PNCoh.polyToL_monomial
#check @ArithCoh.PNCoh.polyToL_C
#print axioms ArithCoh.PNCoh.polyToL_C
#check @ArithCoh.PNCoh.ind
#print axioms ArithCoh.PNCoh.ind
#check @ArithCoh.PNCoh.polyToL_Xprod
#print axioms ArithCoh.PNCoh.polyToL_Xprod
#check @ArithCoh.PNCoh.single_ind_mul_neg
#print axioms ArithCoh.PNCoh.single_ind_mul_neg
#check @ArithCoh.PNCoh.isUnit_polyToL_Xprod
#print axioms ArithCoh.PNCoh.isUnit_polyToL_Xprod
#check @ArithCoh.PNCoh.ell
#print axioms ArithCoh.PNCoh.ell
#check @ArithCoh.PNCoh.ell_algebraMap
#print axioms ArithCoh.PNCoh.ell_algebraMap
#check @ArithCoh.PNCoh.single_ind_pow
#print axioms ArithCoh.PNCoh.single_ind_pow
#check @ArithCoh.PNCoh.ell_mk_mul
#print axioms ArithCoh.PNCoh.ell_mk_mul
#check @ArithCoh.PNCoh.ell_mk
#print axioms ArithCoh.PNCoh.ell_mk
#check @ArithCoh.PNCoh.ell_locMap
#print axioms ArithCoh.PNCoh.ell_locMap
#check @ArithCoh.PNCoh.ell_injective
#print axioms ArithCoh.PNCoh.ell_injective
#check @ArithCoh.PNCoh.sum_ind
#print axioms ArithCoh.PNCoh.sum_ind
#check @ArithCoh.PNCoh.sum_expHom
#print axioms ArithCoh.PNCoh.sum_expHom
#check @ArithCoh.PNCoh.adm_ell
#print axioms ArithCoh.PNCoh.adm_ell
#check @ArithCoh.PNCoh.single_mem_image
#print axioms ArithCoh.PNCoh.single_mem_image
#check @ArithCoh.PNCoh.exists_ell_of_adm
#print axioms ArithCoh.PNCoh.exists_ell_of_adm
