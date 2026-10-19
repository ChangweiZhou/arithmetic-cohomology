import RequestProject.PNCohomology.PNTop
import RequestProject.PNCohomology.SheafCechAugmentationCore
import RequestProject.PNCohomology.PNH0
import RequestProject.PNCohomology.PNMainFiniteCore

noncomputable def TwistFiniteEndpointAudit.topIdxFinite (N : Nat) (n : Int) : Finite (ArithCoh.PNCoh.TopIdx N n) := inferInstance
noncomputable def TwistFiniteEndpointAudit.h0IdxFintype (N k : Nat) : Fintype (ArithCoh.PNCoh.H0Idx N k) := inferInstance
noncomputable def TwistFiniteEndpointAudit.topIdxFintype (N : Nat) (n : Int) : Fintype (ArithCoh.PNCoh.TopIdx N n) := inferInstance

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.PNCoh.equivOfKer
#print axioms ArithCoh.PNCoh.equivOfKer
#check @ArithCoh.PNCoh.equivOfKer_apply
#print axioms ArithCoh.PNCoh.equivOfKer_apply
#check @ArithCoh.PNCoh.topExp
#print axioms ArithCoh.PNCoh.topExp
#check @ArithCoh.PNCoh.topL
#print axioms ArithCoh.PNCoh.topL
#check @ArithCoh.PNCoh.negPart_mem_topL
#print axioms ArithCoh.PNCoh.negPart_mem_topL
#check @ArithCoh.PNCoh.negPart_add
#print axioms ArithCoh.PNCoh.negPart_add
#check @ArithCoh.PNCoh.negPart_smul
#print axioms ArithCoh.PNCoh.negPart_smul
#check @ArithCoh.PNCoh.negPart_of_mem
#print axioms ArithCoh.PNCoh.negPart_of_mem
#check @ArithCoh.PNCoh.Ztop
#print axioms ArithCoh.PNCoh.Ztop
#check @ArithCoh.PNCoh.d_top
#print axioms ArithCoh.PNCoh.d_top
#check @ArithCoh.PNCoh.Ψtop
#print axioms ArithCoh.PNCoh.Ψtop
#check @ArithCoh.PNCoh.Θtop
#print axioms ArithCoh.PNCoh.Θtop
#check @ArithCoh.PNCoh.Ψtop_apply
#print axioms ArithCoh.PNCoh.Ψtop_apply
#check @ArithCoh.PNCoh.Θtop_apply
#print axioms ArithCoh.PNCoh.Θtop_apply
#check @ArithCoh.PNCoh.Ψtop_surjective
#print axioms ArithCoh.PNCoh.Ψtop_surjective
#check @ArithCoh.PNCoh.Θtop_surjective
#print axioms ArithCoh.PNCoh.Θtop_surjective
#check @ArithCoh.PNCoh.Ψtop_eq_zero_iff
#print axioms ArithCoh.PNCoh.Ψtop_eq_zero_iff
#check @ArithCoh.PNCoh.topAddEquiv
#print axioms ArithCoh.PNCoh.topAddEquiv
#check @ArithCoh.PNCoh.topAddEquiv_cech
#print axioms ArithCoh.PNCoh.topAddEquiv_cech
#check @ArithCoh.PNCoh.ΛC_mapCochain_baseAct
#print axioms ArithCoh.PNCoh.ΛC_mapCochain_baseAct
#check @ArithCoh.PNCoh.topAddEquiv_smul
#print axioms ArithCoh.PNCoh.topAddEquiv_smul
#check @ArithCoh.PNCoh.topLinearEquiv
#print axioms ArithCoh.PNCoh.topLinearEquiv
#check @ArithCoh.PNCoh.topLinearEquiv_cech
#print axioms ArithCoh.PNCoh.topLinearEquiv_cech
#check @ArithCoh.PNCoh.TopIdx
#print axioms ArithCoh.PNCoh.TopIdx
#check @ArithCoh.PNCoh.topIdxEquiv
#print axioms ArithCoh.PNCoh.topIdxEquiv
#check @ArithCoh.PNCoh.topLEquiv
#print axioms ArithCoh.PNCoh.topLEquiv
#check @ArithCoh.PNCoh.topIdx_isEmpty
#print axioms ArithCoh.PNCoh.topIdx_isEmpty
#check @ArithCoh.PNCoh.pn_Hq_subsingleton_middle
#print axioms ArithCoh.PNCoh.pn_Hq_subsingleton_middle
#check @ArithCoh.PNCoh.pn_Hq_subsingleton_gt_dim
#print axioms ArithCoh.PNCoh.pn_Hq_subsingleton_gt_dim
#check @TwistFiniteEndpointAudit.topIdxFinite
#print axioms TwistFiniteEndpointAudit.topIdxFinite
#check @ArithCoh.SheafCech.at0
#print axioms ArithCoh.SheafCech.at0
#check @ArithCoh.SheafCech.at0_conc
#print axioms ArithCoh.SheafCech.at0_conc
#check @ArithCoh.SheafCech.at0_add
#print axioms ArithCoh.SheafCech.at0_add
#check @ArithCoh.SheafCech.d_at0_singleton
#print axioms ArithCoh.SheafCech.d_at0_singleton
#check @ArithCoh.SheafCech.at0_map
#print axioms ArithCoh.SheafCech.at0_map
#check @ArithCoh.SheafCech.at0_eq_zero
#print axioms ArithCoh.SheafCech.at0_eq_zero
#check @ArithCoh.SheafCech.exists_at0
#print axioms ArithCoh.SheafCech.exists_at0
#check @ArithCoh.PNCoh.posExp
#print axioms ArithCoh.PNCoh.posExp
#check @ArithCoh.PNCoh.posL
#print axioms ArithCoh.PNCoh.posL
#check @ArithCoh.PNCoh.Γtop
#print axioms ArithCoh.PNCoh.Γtop
#check @ArithCoh.PNCoh.δ0
#print axioms ArithCoh.PNCoh.δ0
#check @ArithCoh.PNCoh.δ0_add
#print axioms ArithCoh.PNCoh.δ0_add
#check @ArithCoh.PNCoh.ΛC_δ0_cocycle
#print axioms ArithCoh.PNCoh.ΛC_δ0_cocycle
#check @ArithCoh.PNCoh.ΛC_δ0_conc
#print axioms ArithCoh.PNCoh.ΛC_δ0_conc
#check @ArithCoh.PNCoh.fin_zero_ne_one
#print axioms ArithCoh.PNCoh.fin_zero_ne_one
#check @ArithCoh.PNCoh.θ0fun
#print axioms ArithCoh.PNCoh.θ0fun
#check @ArithCoh.PNCoh.θ0fun_mem
#print axioms ArithCoh.PNCoh.θ0fun_mem
#check @ArithCoh.PNCoh.θ0
#print axioms ArithCoh.PNCoh.θ0
#check @ArithCoh.PNCoh.θ0_apply
#print axioms ArithCoh.PNCoh.θ0_apply
#check @ArithCoh.PNCoh.θ0_injective
#print axioms ArithCoh.PNCoh.θ0_injective
#check @ArithCoh.PNCoh.singC
#print axioms ArithCoh.PNCoh.singC
#check @ArithCoh.PNCoh.d_singC
#print axioms ArithCoh.PNCoh.d_singC
#check @ArithCoh.PNCoh.θ0_surjective
#print axioms ArithCoh.PNCoh.θ0_surjective
#check @ArithCoh.PNCoh.θ0_smul
#print axioms ArithCoh.PNCoh.θ0_smul
#check @ArithCoh.PNCoh.h0AddEquiv
#print axioms ArithCoh.PNCoh.h0AddEquiv
#check @ArithCoh.PNCoh.h0LinearEquiv
#print axioms ArithCoh.PNCoh.h0LinearEquiv
#check @ArithCoh.PNCoh.h0LinearEquiv_apply
#print axioms ArithCoh.PNCoh.h0LinearEquiv_apply
#check @ArithCoh.PNCoh.posExpEquiv
#print axioms ArithCoh.PNCoh.posExpEquiv
#check @ArithCoh.PNCoh.posLEquivHom
#print axioms ArithCoh.PNCoh.posLEquivHom
#check @ArithCoh.PNCoh.posExp_eq_empty
#print axioms ArithCoh.PNCoh.posExp_eq_empty
#check @ArithCoh.PNCoh.posL_subsingleton
#print axioms ArithCoh.PNCoh.posL_subsingleton
#check @ArithCoh.PNCoh.H0Idx
#print axioms ArithCoh.PNCoh.H0Idx
#check @ArithCoh.PNCoh.posExpIdx
#print axioms ArithCoh.PNCoh.posExpIdx
#check @ArithCoh.PNCoh.module_finite_of_subsingleton
#print axioms ArithCoh.PNCoh.module_finite_of_subsingleton
#check @ArithCoh.PNCoh.posLEquivFinsupp
#print axioms ArithCoh.PNCoh.posLEquivFinsupp
#check @ArithCoh.PNCoh.posL_toNat
#print axioms ArithCoh.PNCoh.posL_toNat
#check @ArithCoh.PNCoh.pn_sheafH0_equiv_finsupp
#print axioms ArithCoh.PNCoh.pn_sheafH0_equiv_finsupp
#check @ArithCoh.PNCoh.pn_sheafH0_subsingleton_neg
#print axioms ArithCoh.PNCoh.pn_sheafH0_subsingleton_neg
#check @ArithCoh.PNCoh.pn_sheafHq_subsingleton_middle
#print axioms ArithCoh.PNCoh.pn_sheafHq_subsingleton_middle
#check @ArithCoh.PNCoh.pn_sheafHq_subsingleton_gt_dim
#print axioms ArithCoh.PNCoh.pn_sheafHq_subsingleton_gt_dim
#check @ArithCoh.PNCoh.pn_sheafHN_equiv
#print axioms ArithCoh.PNCoh.pn_sheafHN_equiv
#check @ArithCoh.PNCoh.pn_sheafHq_finite
#print axioms ArithCoh.PNCoh.pn_sheafHq_finite
#check @TwistFiniteEndpointAudit.h0IdxFintype
#print axioms TwistFiniteEndpointAudit.h0IdxFintype
#check @TwistFiniteEndpointAudit.topIdxFintype
#print axioms TwistFiniteEndpointAudit.topIdxFintype
