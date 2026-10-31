import RequestProject.Theta.Analytic.ThetaMetricIntegral
import RequestProject.Theta.Analytic.Inversion
import RequestProject.Theta.Surface.HodgeRank
import RequestProject.Theta.Surface.JunkFree
import RequestProject.Theta.Surface.FiniteDimensional
import RequestProject.Theta.Surface.AtlasIndependence
import RequestProject.Theta.Surface.PartitionIndependence
import RequestProject.Theta.Analytic.InversionGeneral
import RequestProject.Theta.Surface.ChartedSpace
import RequestProject.Theta.Analytic.WeylLemma
import RequestProject.Theta.Surface.AbelJacobi
import RequestProject.Theta.Surface.AbelJacobiSmooth
import RequestProject.Theta.Analytic.PlanarStokes
import RequestProject.Theta.Surface.ResearchProps
import RequestProject.Theta.Surface.Stokes
import RequestProject.Theta.Surface.L2Forms
import RequestProject.Theta.Surface.HodgeDecomposition

/-! Axiom audit for milestone M8a (theta T2–T5, D01 analytic half, D02).
Not a `module`: `#print axioms` is not allowed in module files. -/

-- T2: Jacobian and theta divisor
#print axioms ArithCoh.Theta.mem_periodLattice_iff
#print axioms ArithCoh.Theta.linearIndependent_periodGen
#print axioms ArithCoh.Theta.periodLattice_discreteTopology
#print axioms ArithCoh.Theta.periodLattice_isZLattice
#print axioms ArithCoh.Theta.Jac.compactSpace
#print axioms ArithCoh.Theta.Jac.t2Space
#print axioms ArithCoh.Theta.Jac.complexManifold
#print axioms ArithCoh.Theta.riemannTheta_add_periodLattice
#print axioms ArithCoh.Theta.mk_mem_thetaDivisor_iff
#print axioms ArithCoh.Theta.thetaDivisor_isClosed
#print axioms ArithCoh.Theta.thetaDivisor_ne_univ
#print axioms ArithCoh.Theta.thetaDivisor_neg
-- D01 (analytic half): inversion
#print axioms ArithCoh.Theta.riemannTheta_inversion_unique
#print axioms ArithCoh.Theta.thetaInversionFormula_of_unique
-- D02: the theta metric
#print axioms ArithCoh.Theta.thetaNorm_add_periodLattice
#print axioms ArithCoh.Theta.continuous_thetaNormJac
#print axioms ArithCoh.Theta.thetaNormJac_eq_zero_iff
#print axioms ArithCoh.Theta.thetaWeight_add
#print axioms ArithCoh.Theta.integral_norm_sq_riemannTheta_cube
#print axioms ArithCoh.Theta.integral_exp_neg_two_pi_quad
#print axioms ArithCoh.Theta.integral_cube_tsum_translate
#print axioms ArithCoh.Theta.integral_thetaNorm_sq
#print axioms ArithCoh.Theta.integral_thetaNormJac_sq
-- T3: forms and periods on the atlas
#print axioms ArithCoh.Theta.holForms_finiteDimensional
#print axioms ArithCoh.Theta.genus_eq_of_compatible
#print axioms ArithCoh.Theta.exists_chartPartition
#print axioms ArithCoh.Theta.formInner_self
#print axioms ArithCoh.Theta.formInnerSelfReal_pos
#print axioms ArithCoh.Theta.eq_zero_of_formInner_self_eq_zero
#print axioms ArithCoh.Theta.formInner_indep
#print axioms ArithCoh.Theta.holFormsEquivQuotient
#print axioms ArithCoh.Theta.period_holForm_chart_invariant
-- T4: bilinear relations
#print axioms ArithCoh.Theta.SymplecticMarking.aPeriods_injective
#print axioms ArithCoh.Theta.SymplecticMarking.genus_le_card
#print axioms ArithCoh.Theta.periodMatrix_eq_of_isNormalized
#print axioms ArithCoh.Theta.IsNormalizedPeriodMatrix.isSymm
#print axioms ArithCoh.Theta.IsNormalizedPeriodMatrix.im_posDef
#print axioms ArithCoh.Theta.riemannBilinear_of_card
#print axioms ArithCoh.Theta.genusEqMarkingCard_iff_riemannBilinear
#print axioms ArithCoh.Theta.periodLattice_eq_span_loopPeriods
-- T5: genus = rank of the marking, modulo the isolated Hodge–Weyl input
#print axioms ArithCoh.Theta.card_le_genus_of_harmonicPeriodsExist
#print axioms ArithCoh.Theta.genusEqMarkingCard_of_harmonicPeriodsExist
#print axioms ArithCoh.Theta.riemannBilinear_of_harmonicPeriodsExist
#print axioms ArithCoh.Theta.genusEqMarkingCard_iff_harmonicPeriodsExist
-- Follow-up: D01 inversion in g variables
#print axioms ArithCoh.Theta.tsum_eq_tsum_fourierTransform
#print axioms ArithCoh.Theta.integral_gaussChar
#print axioms ArithCoh.Theta.riemannTheta_inversion_real
#print axioms ArithCoh.Theta.differentiableAt_riemannTheta_family
#print axioms ArithCoh.Theta.IsSiegel.neg_inv
#print axioms ArithCoh.Theta.gaussInt_sq_mul_det
#print axioms ArithCoh.Theta.inversion_gaussInt
#print axioms ArithCoh.Theta.thetaInversionFormula
-- Follow-up: T5 reduction, H0
#print axioms ArithCoh.Theta.realPeriods_injective
#print axioms ArithCoh.Theta.harmonicPeriodsExist_iff_card_le_genus
#print axioms ArithCoh.Theta.atlasIsManifold
-- Follow-up 2: H3 interface, T7
#print axioms ArithCoh.Theta.exists_realOfHolomorphic_of_weaklyHarmonic
#print axioms ArithCoh.Theta.Jac.contMDiff_mk
#print axioms ArithCoh.Theta.exists_local_abelJacobi
#print axioms ArithCoh.Theta.exists_chartChain
#print axioms ArithCoh.Theta.exists_chain_sub
#print axioms ArithCoh.Theta.abelJacobiVec_sub_mem
#print axioms ArithCoh.Theta.abelJacobi_eq
#print axioms ArithCoh.Theta.abelJacobi_chart_contMDiffAt
-- Follow-up 3
#print axioms ArithCoh.Theta.abelJacobi_contMDiff
#print axioms ArithCoh.Theta.integral_dx_dy_sub_dy_dx_eq_zero
-- Follow-up 4: research-scale Props (definitions only)
#print axioms ArithCoh.Theta.DeRhamPeriodsExist
#print axioms ArithCoh.Theta.ThetaPullbackDegree
-- Follow-up 5: H2 global (Stokes on M), H1 (L² forms), H4 (Hilbert part)
#print axioms ArithCoh.Theta.jac_comp
#print axioms ArithCoh.Theta.integral_jac_eq_zero_of_contDiffOn
#print axioms ArithCoh.Theta.atlasIsManifoldReal
#print axioms ArithCoh.Theta.chartSmooth_of_contMDiff
#print axioms ArithCoh.Theta.exists_smoothChartPartition
#print axioms ArithCoh.Theta.setIntegral_density_change
#print axioms ArithCoh.Theta.sum_integral_cutoff_jac_eq_zero
#print axioms ArithCoh.Theta.wedgeIntegral_eq_zero
#print axioms ArithCoh.Theta.ae_comp_transition
#print axioms ArithCoh.Theta.isClosed_L2Forms
#print axioms ArithCoh.Theta.L2Forms.completeSpace
#print axioms ArithCoh.Theta.memLp_chart_of_cocycle
#print axioms ArithCoh.Theta.holToL2
#print axioms ArithCoh.Theta.dCoeff_chart_change
#print axioms ArithCoh.Theta.exactForm
#print axioms ArithCoh.Theta.exactL2
#print axioms ArithCoh.Theta.coexactL2
#print axioms ArithCoh.Theta.re_l2Inner_exactForm_star
#print axioms ArithCoh.Theta.exists_unique_orthogonal_decomposition
