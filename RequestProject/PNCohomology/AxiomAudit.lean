-- NOTE: this file deliberately has no `module` header: Lean forbids `#print axioms` inside a module.
import RequestProject.PNCohomology.P1Agreement
import RequestProject.PNCohomology.TwistResolution

/-!
# Axiom audit for iteration 3 (`H^q(ℙᴺ_R, O(n))`)

The principal endpoints of `RequestProject/PNCohomology/` are listed below.  The expected output
for each is exactly `[propext, Classical.choice, Quot.sound]` (or a subset).  The fresh compiler
output is recorded in `verification/iteration-3-pn-cohomology/AXIOM_AUDIT_OUTPUT.txt`.
-/

-- (1)–(2) affine vanishing in all degrees
#print axioms ArithCoh.CechSys.System.d_d
#print axioms ArithCoh.CechSys.System.exactAt_of_localizing
#print axioms ArithCoh.SheafCech.flasque_exactAt
#print axioms ArithCoh.SheafCech.injective_exactAt
#print axioms ArithCoh.AffineAcyclic.basicAcyclic_of_localizesOn
#print axioms ArithCoh.AffineAcyclic.Hq_subsingleton_of_basicAcyclic
#print axioms ArithCoh.AffineAcyclic.affine_Hq_subsingleton_of_localizesOn
#print axioms ArithCoh.AffineAcyclic.tilde_Hq_subsingleton
-- (3) Čech ↔ derived comparison in all degrees
#print axioms ArithCoh.CechRes.epi_π
#print axioms ArithCoh.CechRes.cechClass_surjective
#print axioms ArithCoh.CechRes.cechClass_eq_zero_iff
#print axioms ArithCoh.PNCoh.stdInter_eq_basicOpen
#print axioms ArithCoh.PNCoh.isAffineOpen_stdInter
#print axioms ArithCoh.PNCoh.PNTwist_Hq_stdInter_subsingleton
#print axioms ArithCoh.PNCoh.pn_cechClass_surjective
#print axioms ArithCoh.PNCoh.pn_cechClass_eq_zero_iff
-- (4) the Čech complex of O(n) is the Laurent complex
#print axioms ArithCoh.PNCoh.Λ_res
#print axioms ArithCoh.PNCoh.Λ_injective
#print axioms ArithCoh.PNCoh.mem_range_Λ_iff
#print axioms ArithCoh.PNCoh.ΛC_d
#print axioms ArithCoh.PNCoh.ΛC_injective
#print axioms ArithCoh.PNCoh.ΛC_surjective
#print axioms ArithCoh.PNCoh.Λ_baseAct
#print axioms ArithCoh.PNCoh.pn_exactAt_middle
#print axioms ArithCoh.PNCoh.pn_top_coboundary_iff
-- (5) the Laurent complex
#print axioms ArithCoh.Laurent.d_homotopy_add
#print axioms ArithCoh.Laurent.exact_of_lt
#print axioms ArithCoh.Laurent.top_eq_coboundary_iff
#print axioms ArithCoh.Laurent.cocycle_zero
-- principal endpoints
#print axioms ArithCoh.PNCoh.h0LinearEquiv
#print axioms ArithCoh.PNCoh.posLEquivHom
#print axioms ArithCoh.PNCoh.topLinearEquiv
#print axioms ArithCoh.PNCoh.topLinearEquiv_cech
#print axioms ArithCoh.PNCoh.topLEquiv
#print axioms ArithCoh.PNCoh.pn_sheafH0_equiv_homogeneous
#print axioms ArithCoh.PNCoh.pn_sheafH0_equiv_finsupp
#print axioms ArithCoh.PNCoh.pn_sheafH0_subsingleton_neg
#print axioms ArithCoh.PNCoh.pn_sheafHq_subsingleton_middle
#print axioms ArithCoh.PNCoh.pn_sheafHq_subsingleton_gt_dim
#print axioms ArithCoh.PNCoh.pn_sheafHN_equiv
#print axioms ArithCoh.PNCoh.pn_sheafHN_subsingleton
#print axioms ArithCoh.PNCoh.pn_sheafHN_equiv_cech
#print axioms ArithCoh.PNCoh.exists_top_cocycle
#print axioms ArithCoh.PNCoh.pnTopBasis
#print axioms ArithCoh.PNCoh.pnTopBasis_apply
#print axioms ArithCoh.PNCoh.pn_sheafHq_finite
#print axioms ArithCoh.PNCoh.pn_sheafHq_free
#print axioms ArithCoh.PNCoh.pn_finrank_H0
#print axioms ArithCoh.PNCoh.pn_finrank_HN
-- N = 1 agreement
#print axioms ArithCoh.PNCoh.pn1_sheafH_addEquiv
#print axioms ArithCoh.PNCoh.card_H0Idx_one
#print axioms ArithCoh.PNCoh.card_TopIdx_one
#print axioms ArithCoh.PNCoh.pn1_sheafH0_agree
#print axioms ArithCoh.PNCoh.pn1_sheafH1_agree
-- (6) finite twist resolutions
#print axioms ArithCoh.SheafCoh.H'mapR
#print axioms ArithCoh.SheafCoh.extConnR
#print axioms ArithCoh.SheafCoh.range_H'mapR_g_eq_ker_extConnR
#print axioms ArithCoh.SheafCoh.range_H'mapR_f_eq_ker_H'mapR_g
#print axioms ArithCoh.SheafCoh.finite_H_X₃_of_short_exact
#print axioms ArithCoh.SheafCoh.finite_H_X₂_of_short_exact
#print axioms ArithCoh.PNCoh.HR_linearEquiv_of_iso
#print axioms ArithCoh.PNCoh.TwistResolved.finite_HR
#print axioms ArithCoh.PNCoh.TwistResolved.biprod
#print axioms ArithCoh.PNCoh.finite_HR_twist_biprod
