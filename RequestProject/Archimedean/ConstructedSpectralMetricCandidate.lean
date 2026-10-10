module

public import RequestProject.Archimedean.GagaComparison
public import RequestProject.Archimedean.ComplexFibreIntegratedZetaDeterminant

/-!
# An explicit spectral metric on the modeled complex determinant line

This file uses the actually constructed zeta continuation and determinant of the
integrated degree-zero Dolbeault Laplacian to instantiate the abstract norm
interface `QuillenMetricData` from `GagaComparison`. Its underlying line is
the model `AnalyticDetLine = ℂ`, not a geometric determinant line constructed
from cohomology. The chosen factor is exp(-zetaLogNormCorrection), consistent
with the sign convention of `quillenMetrizedLine` when its `logT` parameter is
chosen to be the existing zeta log-norm correction.

IMPORTANT: This proves only a constructed, positive homogeneous spectral
*candidate* norm and its exact zeta normalization. It does NOT prove that
the modeled ℂ-line identifies with det H⁰ ⊗ det H¹∨, that the candidate is the
Quillen metric on that geometric line, or that the Bott–Chern anomaly holds.
There is no GAGA, integral-lattice, or Mumford-isomorphism construction here.

This standalone continuation is intentionally separate from the accepted
analytic proofs and requires its own fresh Lean check.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance spectralMetricCandidatePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- A positive factor derived from the actual spectral continuation, with no
new zeta/heat input. This is a *candidate* torsion normalization on ℂ. -/
def constructedSpectralMetricScale : ℝ :=
  Real.exp (-(HeatZetaBridge.zetaLogNormCorrection
    (complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H)))

theorem constructedSpectralMetricScale_pos :
    0 < constructedSpectralMetricScale C σ hSmooth L P A H :=
  Real.exp_pos _

/-- Exactly one half of minus the logarithm of the constructed determinant. -/
theorem constructedSpectralMetricScale_logDet :
    Real.log (constructedSpectralMetricScale C σ hSmooth L P A H) =
      -(Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H)) / 2 := by
  rw [constructedSpectralMetricScale, Real.log_exp,
    complexFibreIntegratedZetaLogNormCorrection_eq_half_logDet]
  ring

/-- The normalization is the explicit finite-part heat integral already
constructed in the degree-zero spectral stream. -/
theorem constructedSpectralMetricScale_finitePart :
    Real.log (constructedSpectralMetricScale C σ hSmooth L P A H) =
      HeatZetaBridge.twoTermZetaDerivativeValue
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H)
        (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H)
        (complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H).time / 2 := by
  rw [constructedSpectralMetricScale_logDet,
    complexFibreIntegratedZetaDeterminant_log_finitePart]
  ring

/-- A *spectral candidate* satisfying the complete abstract norm interface.
The interface does not itself identify the actual Quillen norm on cohomology. -/
def constructedSpectralMetricCandidate : QuillenMetricData where
  quillenNorm := fun z => ‖z‖ * constructedSpectralMetricScale C σ hSmooth L P A H
  qn_nonneg := by
    intro z
    exact mul_nonneg (norm_nonneg z)
      (le_of_lt (constructedSpectralMetricScale_pos C σ hSmooth L P A H))
  qn_smul := by
    intro c z
    change ‖c * z‖ * constructedSpectralMetricScale C σ hSmooth L P A H =
      ‖c‖ * (‖z‖ * constructedSpectralMetricScale C σ hSmooth L P A H)
    rw [norm_mul, mul_assoc]
  qn_pos := by
    intro z hz
    exact mul_pos (norm_pos_iff.mpr hz)
      (constructedSpectralMetricScale_pos C σ hSmooth L P A H)

/-- Populate the *model-line* anomaly interface with the constructed spectral
factor. The equality holds by this definition, not by a Bott–Chern theorem. -/
def constructedSpectralLineCandidate : AnalyticDetLineData where
  quillen := constructedSpectralMetricCandidate C σ hSmooth L P A H
  anomaly := constructedSpectralMetricScale C σ hSmooth L P A H
  anomaly_pos := constructedSpectralMetricScale_pos C σ hSmooth L P A H
  anomaly_relation := by
    intro z
    change ‖z‖ * constructedSpectralMetricScale C σ hSmooth L P A H =
      constructedSpectralMetricScale C σ hSmooth L P A H * ‖z‖
    exact mul_comm _ _

theorem constructedSpectralLineCandidate_log_anomaly :
    Real.log ((constructedSpectralLineCandidate C σ hSmooth L P A H).anomaly) =
      -(Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H)) / 2 :=
  constructedSpectralMetricScale_logDet C σ hSmooth L P A H

end ArithCoh.Archimedean
