import RequestProject.DRR.Divisor.SheafLambdaExact
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.DRR.Divisor.Insertion
import RequestProject.DRR.Divisor.NormLine
import RequestProject.DRR.Divisor.NormLineProjective
import RequestProject.DRR.Divisor.TwistTensor
import RequestProject.DRR.Divisor.CurveCrossEffect
import RequestProject.DRR.Divisor.PositiveTwist
import RequestProject.DRR.Divisor.NormMultiplicative

/-! Axiom audit of the CUBE-H layer (DRR/Divisor). -/

#print axioms ArithCoh.DRR.H'mapR_f_zero_injective
#print axioms ArithCoh.DRR.range_extConnR_eq_ker_H'mapR_f
#print axioms ArithCoh.DRR.sheafLambdaClass_exact_of_surjective
#print axioms ArithCoh.DRR.sheafLambdaClass_exact
#print axioms ArithCoh.DRR.sheafLambdaClass_exact_of_H1_subsingleton
#print axioms ArithCoh.DRR.modelLambdaClass_eq_sheafLambdaClass
#print axioms ArithCoh.DRR.Divisor.epi_of_locally_surjective
#print axioms ArithCoh.DRR.Divisor.locally_surjective_of_epi
#print axioms ArithCoh.DRR.Divisor.epi_of_epi_restrict
#print axioms ArithCoh.DRR.Divisor.structureSheafMap_epi
#print axioms ArithCoh.DRR.Divisor.unit_app_unit_comp
#print axioms ArithCoh.DRR.Divisor.unit_app_unit_epi
#print axioms ArithCoh.DRR.Divisor.exists_unit_factor
#print axioms ArithCoh.DRR.Divisor.restrict_pushforward_unit_isIso
#print axioms ArithCoh.DRR.Divisor.restrict_unit_epi
#print axioms ArithCoh.DRR.Divisor.closedImmersion_unit_epi
#print axioms ArithCoh.DRR.Divisor.insertionSequence_shortExact
#print axioms ArithCoh.DRR.Divisor.abelianInsertionSequence_shortExact
#print axioms ArithCoh.DRR.Divisor.restrictQuot_linearEquiv
#print axioms ArithCoh.DRR.Divisor.restrictQuot_H_subsingleton
#print axioms ArithCoh.DRR.Divisor.RelEffCartierDivisor.isAffine
#print axioms ArithCoh.DRR.Divisor.RelEffCartierDivisor.restrict_isQuasicoherent
#print axioms ArithCoh.DRR.Divisor.RelEffCartierDivisor.restrictQuot_H_subsingleton
#print axioms ArithCoh.DRR.Divisor.finite_restrict_H0
#print axioms ArithCoh.DRR.Divisor.lambdaClass_insertion
#print axioms ArithCoh.DRR.Divisor.locallyRankOne_unit
#print axioms ArithCoh.DRR.Divisor.twistDownUnitIso
#print axioms ArithCoh.DRR.Divisor.locallyRankOne_twistDownUnit
#print axioms ArithCoh.DRR.Divisor.normLineClass_unit
#print axioms ArithCoh.DRR.Divisor.normLineClass_congr
#print axioms ArithCoh.DRR.Divisor.finite_unit_H0
#print axioms ArithCoh.DRR.Divisor.crossEffect_eq_normLine
#print axioms ArithCoh.DRR.Divisor.baseSec_mul_eq_zero
#print axioms ArithCoh.DRR.Divisor.sections_eq_zero_of_smul
#print axioms ArithCoh.DRR.Divisor.H0_isTorsionFree
#print axioms ArithCoh.DRR.Divisor.H0_projective
#print axioms ArithCoh.DRR.Divisor.normLineClass_eq_stClass
#print axioms ArithCoh.DRR.Divisor.kernel_ι_app_injective
#print axioms ArithCoh.DRR.Divisor.exists_kernel_section
#print axioms ArithCoh.DRR.Divisor.unit_app_smul_eq_zero
#print axioms ArithCoh.DRR.Divisor.app_coord_eq_zero_of_unit_app_eq_zero
#print axioms ArithCoh.DRR.Divisor.idealMulKernel_app_bijective
#print axioms ArithCoh.DRR.Divisor.twistDownTensorIso
#print axioms ArithCoh.DRR.Divisor.twistDownIdealTensorIso
#print axioms ArithCoh.DRR.Divisor.locallyRankOne_twistDown
#print axioms ArithCoh.DRR.Divisor.curve_HR_finite
#print axioms ArithCoh.DRR.Divisor.curveLambda_congr
#print axioms ArithCoh.DRR.Divisor.curve_restrict_H0_finite
#print axioms ArithCoh.DRR.Divisor.curve_unit_H0_finite
#print axioms ArithCoh.DRR.Divisor.crossB_twistDownUnit
#print axioms ArithCoh.DRR.Divisor.cocycle_mul_inv_transition
#print axioms ArithCoh.DRR.Divisor.CommonFrames.tensorInvGFIso
#print axioms ArithCoh.DRR.Divisor.CommonFrames.tensorInvGIso
#print axioms ArithCoh.DRR.Divisor.twistUpTensorIso
#print axioms ArithCoh.DRR.Divisor.twistDown_twistUp_iso
#print axioms ArithCoh.DRR.Divisor.twistDown_twistUpUnit_iso
#print axioms ArithCoh.DRR.Divisor.curveLambda_twistUp
#print axioms ArithCoh.DRR.Divisor.curveLambda_twistUpUnit
#print axioms ArithCoh.DRR.Divisor.crossB_twistUpUnit
#print axioms ArithCoh.DRR.Divisor.isNoetherianRing_of_finite
#print axioms ArithCoh.DRR.Divisor.exists_ideal_of_invertible
#print axioms ArithCoh.DRR.Divisor.isArtinianRing_quotient
#print axioms ArithCoh.DRR.Divisor.nonempty_quotient_tensor_equiv
#print axioms ArithCoh.DRR.Divisor.modDet_tensor_mul
#print axioms ArithCoh.DRR.Divisor.normClass_congr
#print axioms ArithCoh.DRR.Divisor.normClass_self
#print axioms ArithCoh.DRR.Divisor.normClass_tensor
