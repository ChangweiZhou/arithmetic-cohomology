import RequestProject.Deligne.FRR.ZKChartGeneric
import RequestProject.Deligne.FRR.ZKPushout

/-! Axiom audit for Z15P: `Γ(X_K, ι⁻¹V) ≅ K ⊗[𝓞 K] Γ(X, V)` (pushout), sections of `X_K` inside `K(X)`, the chart
coordinate `x` transcendental, `[K(X) : K(x)] < ∞` separable, `η ∈ V₀ ∩ V₁` (row Z15 `hdual`, input (R1'), worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms frrZK_gammaSpec_inv_pullback
#print axioms frrZK_open_ι_appTop_topIso
#print axioms frrZK_restrict_appTop_topIso
#print axioms frrZKScalar
#print axioms frrZKScalarAlgebra
#print axioms frrZKTensor
#print axioms frrZKScalar_spec
#print axioms frrZK_isPullback
#print axioms frrZK_tensor_isPullback
#print axioms frrZKTensorIso
#print axioms frrZKSectionRingEquiv
#print axioms frrZKSectionRingEquiv_apply
#print axioms frrZKBase
#print axioms frrZKSectionRingEquiv_includeLeft
#print axioms frrZKSectionRingEquiv_includeRight
#print axioms frrZKSectionAlgEquiv
#print axioms frrZKSectionAlgEquiv_tmul
#print axioms frrZKFibreAlgebra
#print axioms frrZKArithAlgebra
#print axioms frrZK_isScalarTower_arith
#print axioms frrZK_scalar_compat
#print axioms frrZK_isScalarTower_field
#print axioms frrZK_isPushout
#print axioms frrZKFAlgebra
#print axioms frrZKF_isScalarTower
#print axioms frrZKGermAlg
#print axioms frrZKTensorToF
#print axioms frrZKTensorToF_tmul
#print axioms frrZKTensorToF_injective
#print axioms frrZKTensorToF_range
#print axioms frrZKSecToF
#print axioms frrZKSecToF_injective
#print axioms frrZKSecToF_app
#print axioms frrZKSecToF_range
#print axioms frrZKPolyAlg
#print axioms frrZK_coe_aeval
#print axioms frrZK_coe_aeval_adjoin
#print axioms frrZK_isIntegral_adjoin
#print axioms frrZK_finiteDimensional
#print axioms frrZK_transcendental
#print axioms frrZK_isSeparable
#print axioms frrZKUnit
#print axioms frrZKUnit_coe
#print axioms frrZKUnit_transcendental
#print axioms frrZKUnit_hfrac
#print axioms frrZK_exists_transcendental_of_local
#print axioms frrZKRatio0
#print axioms frrZKRatio1
#print axioms frrZKChart_x_eq
#print axioms frrZKChart_y_eq
#print axioms frrZKx
#print axioms frrZKy
#print axioms frrZKx_mul_y
#print axioms frrZKJ0
#print axioms frrZKJ1
#print axioms frrZKA0
#print axioms frrZKA1
#print axioms frrZKJ0_x
#print axioms frrZKJ1_y
#print axioms frrZKx_mem
#print axioms frrZKy_mem
#print axioms frrZKA0_span
#print axioms frrZKA1_span
#print axioms frrZK_finite_range
#print axioms frrZKA0_finite
#print axioms frrZKA1_finite
#print axioms frrZK_frac_of_germ
#print axioms frrZKA0_frac
#print axioms frrZKA1_frac
#print axioms frrZKx_transcendental
#print axioms frrZKx_finiteDimensional
#print axioms frrZKx_isSeparable
#print axioms frrZKChartV_inf_eq0
#print axioms frrZKChartV_inf_eq1
#print axioms frrZK_germ_eq_zero
#print axioms frrZK_generic_mem_V
