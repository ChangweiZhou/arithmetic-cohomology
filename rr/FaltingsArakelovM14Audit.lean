import FaltingsIfaceAdmissible
import FaltingsArakelovAdmissibleGreen
import FaltingsArakelovVolumeSmoothing

/-! Axiom audit for M14 (A03 d6, G04, G02, T2-b). -/

open ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction

-- generic Hilbert-space lemmas (G02 / T2-b)
#print axioms arakelovResolvent_hasSum
#print axioms arakelovCompactEigenbasis_apply
#print axioms arakelovCompact_eigen_finite
#print axioms arakelovSpectralGap
#print axioms arakelovDiagonal_inner_bounds
#print axioms arakelovOffDiagonal_sum_le
-- G02
#print axioms arakelovScalarEigenbasis_positiveGraph
#print axioms arakelovFaltingsEigenvalue_nonneg
#print axioms arakelovFaltingsEigenvalue_finite_le
#print axioms arakelovFaltingsSpectralGap
#print axioms arakelovFaltingsEigenvalue_eq_zero_iff
#print axioms arakelovScalarGreenOperator_hasSum
#print axioms arakelovScalarGreenOperator_form_bounds
#print axioms arakelovScalarGreenOperator_kernel
#print axioms arakelovGreenKernel_eq_log_of_ne
-- A03 / d6
#print axioms ArakelovAdmissibleOn.congr
#print axioms ArakelovAdmissibleOn.add
#print axioms ArakelovAdmissibleOn.neg
#print axioms ArakelovAdmissibleOn.add_const
#print axioms ArakelovFramedMetric.Admissible.tensor
#print axioms ArakelovFramedMetric.Admissible.inv
#print axioms ArakelovFramedMetric.Admissible.scale
#print axioms ArakelovFramedMetric.Admissible.pullback
#print axioms arakelovConstantFramedMetric_admissible
#print axioms ArakelovOmegaMetric.omegaAdmissible_of_framed
#print axioms ArakelovOmegaMetric.framed_admissibleOfDegree_of_omegaAdmissible
-- G04
#print axioms arakelovGlobalAreaMeasure_singleton
#print axioms arakelovGreenLogNorm_single
#print axioms arakelovGreenLogNorm_add
#print axioms arakelovGreenLogNorm_current
#print axioms arakelovGreenLogNorm_admissibleOn
#print axioms arakelovGreenFramedMetric_admissible
-- T2-b
#print axioms arakelovLogConvolution_lower
#print axioms arakelovGreenSmoothing_offDiagonal_le
