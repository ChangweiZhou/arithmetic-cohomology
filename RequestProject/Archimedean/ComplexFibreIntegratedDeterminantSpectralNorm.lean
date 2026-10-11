module

public import RequestProject.Archimedean.ComplexFibreIntegratedCohomologyDeterminant
public import RequestProject.Archimedean.ComplexFibreIntegratedFullOneSpectralZeta

/-! The complete actual degree-one spectral determinant attached to the genuine
cohomology determinant line, det H0 tensor (det H1) dual. The scalar has the
inverse-square-root convention, and the underlying L2 metric is the actual
integrated A H metric and weak quotient metric.

The imported producer identifies the entire positive Dirichlet series of
the complete original DD* eigenbasis with the constructed degree-zero zeta.
This supplies the curve's degree-weighted spectral normalization directly.
An operator heat-trace identification and geometric anomaly, GAGA or Mumford
norm comparison are separate statements, not conclusions of this file. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDeterminantSpectralNormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "DetHarm" => ComplexFibreIntegratedHarmonicDeterminantLine C σ hSmooth L P A H
local notation "l2Norm" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "det1" => complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H
local notation "Z" => complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H
local notation "zeta1" => complexFibreIntegratedFullOneSpectralZeta C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

/-- The cohomological determinant orientation uses the negative half-log determinant. -/
def complexFibreIntegratedCohomologySpectralLogScale : ℝ := -Real.log det1 / 2

local notation "logScale" => complexFibreIntegratedCohomologySpectralLogScale C σ hSmooth L P A H

theorem complexFibreIntegratedCohomologySpectralLogScale_eq_deriv :
    logScale = (deriv zeta1 0).re / 2 := by
  rw [complexFibreIntegratedCohomologySpectralLogScale,
    complexFibreIntegratedFullOneZetaDeterminant_log]
  ring

theorem complexFibreIntegratedCohomologySpectralLogScale_eq_finitePart :
    logScale = HeatZetaBridge.twoTermZetaDerivativeValue ev E (E).time / 2 := by
  rw [complexFibreIntegratedCohomologySpectralLogScale,
    complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero,
    complexFibreIntegratedZetaDeterminant_log_finitePart]
  ring

theorem complexFibreIntegratedCohomologySpectralLogScale_eq_correction :
    logScale = -HeatZetaBridge.zetaLogNormCorrection Z := by
  rw [complexFibreIntegratedCohomologySpectralLogScale,
    complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero,
    complexFibreIntegratedZetaLogNormCorrection_eq_half_logDet]
  ring

/-- This norm has the genuine cohomology determinant as its carrier. -/
def complexFibreIntegratedCohomologySpectralNorm (t : DetH) : ℝ :=
  l2Norm t * Real.exp logScale

local notation "spectralNorm" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H

/-- Compatibility with the corrected scalar convention on current main. -/
theorem complexFibreIntegratedCohomologySpectralNorm_eq_zetaScaledNorm (t : DetH) :
    spectralNorm t = HeatZetaBridge.zetaScaledNorm Z (l2Norm t) := by
  unfold complexFibreIntegratedCohomologySpectralNorm HeatZetaBridge.zetaScaledNorm
  rw [complexFibreIntegratedCohomologySpectralLogScale_eq_correction]

theorem complexFibreIntegratedCohomologySpectralNorm_nonneg (t : DetH) :
    0 ≤ spectralNorm t :=
  mul_nonneg (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H t)
    (Real.exp_pos logScale).le

@[simp] theorem complexFibreIntegratedCohomologySpectralNorm_eq_zero (t : DetH) :
    spectralNorm t = 0 ↔ t = 0 := by
  simp only [complexFibreIntegratedCohomologySpectralNorm, mul_eq_zero,
    Real.exp_ne_zero, or_false, complexFibreIntegratedCohomologyDeterminantNorm_eq_zero]

theorem complexFibreIntegratedCohomologySpectralNorm_pos {t : DetH} (ht : t ≠ 0) :
    0 < spectralNorm t := by
  apply lt_of_le_of_ne
    (complexFibreIntegratedCohomologySpectralNorm_nonneg C σ hSmooth L P A H t)
  exact fun hz => ht ((complexFibreIntegratedCohomologySpectralNorm_eq_zero
    C σ hSmooth L P A H t).mp hz.symm)

theorem complexFibreIntegratedCohomologySpectralNorm_add_le (t u : DetH) :
    spectralNorm (t + u) ≤ spectralNorm t + spectralNorm u := by
  change l2Norm (t + u) * Real.exp logScale ≤
    l2Norm t * Real.exp logScale + l2Norm u * Real.exp logScale
  calc
    l2Norm (t + u) * Real.exp logScale ≤ (l2Norm t + l2Norm u) * Real.exp logScale :=
      mul_le_mul_of_nonneg_right
        (complexFibreIntegratedCohomologyDeterminantNorm_add_le C σ hSmooth L P A H t u)
        (Real.exp_pos logScale).le
    _ = _ := add_mul _ _ _

@[simp] theorem complexFibreIntegratedCohomologySpectralNorm_smul (z : ℂ) (t : DetH) :
    spectralNorm (z • t) = ‖z‖ * spectralNorm t := by
  change l2Norm (z • t) * Real.exp logScale = ‖z‖ * (l2Norm t * Real.exp logScale)
  rw [complexFibreIntegratedCohomologyDeterminantNorm_smul, mul_assoc]

/-- The exact logarithmic norm ratio is the degree-one half-derivative
specified by the curve's cohomological determinant convention. -/
theorem complexFibreIntegratedCohomologySpectralNorm_log_ratio {t : DetH} (ht : t ≠ 0) :
    Real.log (spectralNorm t / l2Norm t) = (deriv zeta1 0).re / 2 := by
  have hn : l2Norm t ≠ 0 := fun hz => ht
    ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero C σ hSmooth L P A H t).mp hz)
  have hratio : spectralNorm t / l2Norm t = Real.exp logScale := by
    apply (div_eq_iff hn).mpr
    change l2Norm t * Real.exp logScale = Real.exp logScale * l2Norm t
    exact mul_comm _ _
  rw [hratio, Real.log_exp,
    complexFibreIntegratedCohomologySpectralLogScale_eq_deriv]

theorem complexFibreIntegratedCohomologySpectralNorm_log_ratio_finitePart
    {t : DetH} (ht : t ≠ 0) :
    Real.log (spectralNorm t / l2Norm t) =
      HeatZetaBridge.twoTermZetaDerivativeValue ev E (E).time / 2 := by
  rw [complexFibreIntegratedCohomologySpectralNorm_log_ratio C σ hSmooth L P A H ht,
    complexFibreIntegratedFullOneSpectralZeta_eq_degreeZero,
    complexFibreIntegratedSpectralZeta_deriv_zero]
  rfl

/-- The same scalar is attached to the genuine harmonic determinant line. -/
def complexFibreIntegratedHarmonicSpectralNorm (t : DetHarm) : ℝ :=
  complexFibreIntegratedHarmonicDeterminantNorm C σ hSmooth L P A H t * Real.exp logScale

theorem complexFibreIntegratedCohomologyDeterminantEquivHarmonic_spectralNorm (t : DetH) :
    complexFibreIntegratedHarmonicSpectralNorm C σ hSmooth L P A H
      (complexFibreIntegratedCohomologyDeterminantEquivHarmonic C σ hSmooth L P A H t) =
      spectralNorm t := by
  unfold complexFibreIntegratedHarmonicSpectralNorm complexFibreIntegratedCohomologySpectralNorm
  rw [complexFibreIntegratedCohomologyDeterminantEquivHarmonic_norm]

end ArithCoh.Archimedean
