module

public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantMetrizedLine
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralNormAreaScaling

/-! Constant-area transport of the actual M5 determinant generator weights.

The source generator is an actual nonzero determinant vector t. The target
generator is its image under the accepted canonical exterior/dual area map.
Relative to these two generators that map has scalar one. M5 records their
positive twelfth-power norm weights; no new tensor-power carrier is needed.

The two defects below follow from the proved actual L2 and full spectral norm
ratios. Their right-hand sides are independent of t. They introduce no free
anomaly, GAGA hypothesis, DRR input, right-hand line or universal comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDeterminantMetrizedLineAreaPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "Ac" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "DetA" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "e" => complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv
  C σ hSmooth L P A H c hc
local notation "N0" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H
local notation "Nc" => complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P Ac H
local notation "Q0" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H
local notation "Qc" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P Ac H
local notation "n0" => Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H)
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

/-- The actual canonical determinant transport preserves a nonzero generator. -/
theorem complexFibreIntegratedDeterminantAreaScale_nonzero (t : DetA) (ht : t ≠ 0) :
    e t ≠ 0 :=
  fun h => ht ((e).injective (h.trans (e).map_zero.symm))

/-- Spectral transport from A to cA has the negative M5 defect of twelve
times the accepted logarithmic target/source norm ratio. The actual heat
constant remains after the proved cancellation of the H0 zero modes. -/
theorem complexFibreIntegratedDeterminantSpectralMetrizedLine12_areaScale_defect
    (t : DetA) (ht : t ≠ 0) :
    m5NormDefect
      (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P A H t ht)
      (complexFibreIntegratedDeterminantSpectralMetrizedLine12 C σ hSmooth L P Ac H (e t)
        (complexFibreIntegratedDeterminantAreaScale_nonzero C σ hSmooth L P A H c hc t ht))
      1 = -6 * (E).constantTerm * Real.log c := by
  have het := complexFibreIntegratedDeterminantAreaScale_nonzero C σ hSmooth L P A H c hc t ht
  have h0 : Q0 t ≠ 0 := ne_of_gt
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P A H ht)
  have hct : Qc (e t) ≠ 0 := ne_of_gt
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P Ac H het)
  calc
    _ = -12 * Real.log (Qc (e t) / Q0 t) := by
      change -Real.log (‖(1 : ℂ)‖ * Qc (e t) ^ 12 / Q0 t ^ 12) = _
      rw [norm_one, one_mul, Real.log_div (pow_ne_zero 12 hct) (pow_ne_zero 12 h0),
        Real.log_pow, Real.log_pow, Real.log_div hct h0]
      ring
    _ = -6 * (E).constantTerm * Real.log c := by
      rw [complexFibreIntegratedCohomologySpectralNorm_areaScale_log_ratio
        C σ hSmooth L P A H c hc ht]
      ring

/-- The L2 defect uses the exact H0 determinant factor and the unchanged
degree-one quotient metric, on the same canonical transported generator. -/
theorem complexFibreIntegratedDeterminantL2MetrizedLine12_areaScale_defect
    (t : DetA) (ht : t ≠ 0) :
    m5NormDefect
      (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P A H t ht)
      (complexFibreIntegratedDeterminantL2MetrizedLine12 C σ hSmooth L P Ac H (e t)
        (complexFibreIntegratedDeterminantAreaScale_nonzero C σ hSmooth L P A H c hc t ht))
      1 = -6 * (n0 : ℝ) * Real.log c := by
  have het := complexFibreIntegratedDeterminantAreaScale_nonzero C σ hSmooth L P A H c hc t ht
  have h0 : N0 t ≠ 0 := ne_of_gt
    (complexFibreIntegratedCohomologyDeterminantNorm_pos C σ hSmooth L P A H ht)
  have hct : Nc (e t) ≠ 0 := ne_of_gt
    (complexFibreIntegratedCohomologyDeterminantNorm_pos C σ hSmooth L P Ac H het)
  calc
    _ = -12 * Real.log (Nc (e t) / N0 t) := by
      change -Real.log (‖(1 : ℂ)‖ * Nc (e t) ^ 12 / N0 t ^ 12) = _
      rw [norm_one, one_mul, Real.log_div (pow_ne_zero 12 hct) (pow_ne_zero 12 h0),
        Real.log_pow, Real.log_pow, Real.log_div hct h0]
      ring
    _ = -6 * (n0 : ℝ) * Real.log c := by
      rw [complexFibreIntegratedCohomologyDeterminantAreaScaleEquiv_norm_ratio
        C σ hSmooth L P A H c hc ht, Real.log_pow, Real.log_sqrt hc.le]
      ring

end ArithCoh.Archimedean
