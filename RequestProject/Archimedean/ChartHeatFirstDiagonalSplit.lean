module

public import RequestProject.Archimedean.ChartHeatDiagonalLinearIntegrability
public import RequestProject.Archimedean.ChartHeatFirstCorrectionRemainder

/-! Preserved exact normalized numerator decomposition, separated from the
independent integrability and odd-cancellation producer. Fresh check pending. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

/-- Literal numerator decomposition after normalization. The constant term
is exactly the absolutely integrable metric-jet coefficient already defined. -/
theorem chartHeatFirstDiagonalNormalized_split {A H : ℂ → ℝ} {x : ℂ}
    {ε v : ℝ} (hε : ε ≠ 0) (hv : 0 < v) (hv1 : v < 1) (hH : H x ≠ 0) (r : ℂ) :
    (((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalNumerator A H x v r (ε * Real.sqrt (v * (1 - v))) =
      chartHeatFirstDiagonalLinearIntegrand A H x ε v r +
        (((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
          chartHeatNormalizedDiagonalQuadraticJet A H x v r +
        chartHeatFirstCorrectionNormalizedError A H x ε v r := by
  let q := Real.sqrt (v * (1 - v))
  have hq : q ^ 2 = v * (1 - v) :=
    Real.sq_sqrt (mul_nonneg hv.le (sub_nonneg.mpr hv1.le))
  have hlin : (Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ * (ε * q) =
      q / (Real.pi ^ 2 * H x * ε * v) := by
    field_simp [Real.pi_ne_zero, hH, hε, hv.ne']
    <;> ring
  have hquad : (Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ * (ε * q) ^ 2 =
      (1 - v) / (Real.pi ^ 2 * H x) := by
    rw [mul_pow, hq]
    field_simp [Real.pi_ne_zero, hH, hε, hv.ne']
    <;> ring
  have hlinC : (((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) * ((ε * q : ℝ) : ℂ) =
      ((q / (Real.pi ^ 2 * H x * ε * v) : ℝ) : ℂ) := by exact_mod_cast hlin
  have hquadC : (((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) * ((ε * q : ℝ) : ℂ) ^ 2 =
      (((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) := by exact_mod_cast hquad
  unfold chartHeatFirstDiagonalLinearIntegrand chartHeatFirstCorrectionNormalizedError
  change _ = ((q / (Real.pi ^ 2 * H x * ε * v) : ℝ) : ℂ) *
      chartHeatNormalizedDiagonalLinearJet A H x v r +
      (((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalQuadraticJet A H x v r +
      (((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) *
        (chartHeatNormalizedDiagonalNumerator A H x v r (ε * q) -
          ((ε * q : ℝ) : ℂ) * chartHeatNormalizedDiagonalLinearJet A H x v r -
          ((ε * q : ℝ) : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet A H x v r)
  rw [← hlinC, ← hquadC]
  ring

end ArithCoh.Archimedean
