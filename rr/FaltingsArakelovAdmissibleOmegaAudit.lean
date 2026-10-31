import FaltingsArakelovAdmissibleOmega
import FaltingsArakelovAdmissibleOmegaClosed
import FaltingsArakelovAdmissibleOmegaGaga
import FaltingsArakelovGagaConnecting
import FaltingsArakelovDolbeaultMittagLeffler

/-! Axiom audit for M4 (G05): the residue metric on ω is admissible for μ_Ar. -/

open ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction

-- calculus on ℂ × ℂ
#print axioms arakelovSecondFDeriv_comp_clm
#print axioms arakelovSecondFDeriv_comp_affine
#print axioms arakelovLaplacian_diagonal
#print axioms arakelovMixedWirtinger_ofReal_re
#print axioms arakelovLaplacian_ofReal_log_norm
-- residue log-norm and diagonal regularization
#print axioms arakelovOmegaResidueMetric_frameLogNorm
#print axioms arakelovOmegaRegularPart_exp_eq
#print axioms arakelovOmegaResidueMetric_frameLogNorm_chart
-- Laplacians of the regular part
#print axioms arakelovGreenLog_chart_laplacian
#print axioms arakelovGreenRegularPart_symm
#print axioms arakelovGreenRegularPart_laplacian₂
#print axioms arakelovGreenRegularPart_laplacian₁
#print axioms arakelovGreenRegularPart_laplacian_diagonal
-- assembly
#print axioms arakelovArakelovArea_real_univ
#print axioms arakelovOmegaResidue_chart_laplacian
#print axioms arakelovContMDiffAt_of_chart
#print axioms arakelovExists_smooth_cutoff
#print axioms arakelovOmegaResidueMetric_framed_admissibleOfDegree
#print axioms arakelovOmegaResidueMetric_omegaAdmissible
-- frame–chart compatibility (formerly a named Prop)
#print axioms arakelovPointCoordinates_section
#print axioms arakelovActualPointEvaluation_eq
#print axioms arakelovFrameCoordAt_change
#print axioms arakelovFrameGenerator_eq_D
#print axioms arakelovPrincipalChart_mem_target
#print axioms arakelovFrameCoord_eq_deriv
#print axioms arakelovPrincipalEval_coordinate
#print axioms arakelovOmegaFrameChartCompatible_holds
#print axioms arakelovOmegaResidueMetric_framed_admissibleOfDegree'
#print axioms arakelovOmegaResidueMetric_omegaAdmissible'
-- genus comparison reduced to GAGA H¹ (rank form)
#print axioms originalArithmeticUnitComplexH1_finrank
#print axioms arakelovDolbeaultH1_finrank_eq_genus
#print axioms arakelovOmegaGenusComparison_of_gagaH1
#print axioms arakelovOmegaResidueMetric_omegaAdmissible_of_gaga
-- GAGA in degree one: reductions
#print axioms arakelovBaseAct_eq_scalar
#print axioms arakelovHR_finrank_eq
#print axioms arakelovGagaH1UnitFinrank_of_bijective
#print axioms arakelovOmegaH0_finrank_le
#print axioms arakelovGagaH1UnitFinrank_of_serre
-- GAGA in degree one: the analytic line of ω is Ω¹ (formerly ArakelovOmegaDolbeaultH0Forms)
#print axioms arakelovKaehlerTransition_eq_frameCoord
#print axioms arakelovFrameCoordAt_eq_chartDeriv
#print axioms arakelovOmegaCotangentTransition_eq_deriv
#print axioms arakelovChart_deriv_chain
#print axioms arakelovFrameChart_mixed_analyticOnNhd
#print axioms arakelovOmegaCotangentCoefficient_eq_deriv
#print axioms arakelovOmegaToFormVal_indep
#print axioms arakelovOmegaToForm_injective
#print axioms arakelovFormToOmegaVal_indep
#print axioms arakelovFormToOmega_injective
#print axioms arakelovOmegaHolomorphic_finrank_eq_genus
#print axioms arakelovOmegaDolbeaultH0Forms_holds
#print axioms arakelovGagaH1UnitFinrank_of_serre_algebraic
#print axioms arakelovHR1Unit_finite
#print axioms arakelovGagaH1UnitFinrank_of_serre_surjective
#print axioms arakelovOmegaH0AlgebraicRank_of_serre_surjective
-- GAGA in degree one: connecting maps (algebraic half of ArakelovGagaH1UnitSurjective)
#print axioms CategoryTheory.Abelian.Ext.mapExactFunctor_extClass
#print axioms ArithCoh.SheafCoh.continuousSheafCohomologyMap_connecting
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.map_δ
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.surjective_of_connecting
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.δ'_surjective
#print axioms ArithCoh.Archimedean.ComplexFibreGagaConnectingData.surjective_of_acyclic
#print axioms arakelovGagaH1UnitSurjective_of_connecting
#print axioms arakelovGagaH1UnitFinrank_of_serre_connecting
-- Dolbeault Mittag-Leffler (analytic half)
#print axioms arakelovML_simplePole_integral
#print axioms arakelovMLEval_span
#print axioms arakelovDolbeaultMittagLeffler_chartForms
#print axioms arakelovMLDecomposition_form
#print axioms arakelovDolbeaultMittagLeffler
#print axioms arakelovH1Unit_eq_connecting_simplePoles
