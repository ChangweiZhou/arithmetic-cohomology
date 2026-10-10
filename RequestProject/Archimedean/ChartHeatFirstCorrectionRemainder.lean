module

public import RequestProject.Archimedean.ChartHeatNormalizedTaylorRemainder

/-! The pointwise O(sqrt(t)) first-correction error after both genuine
parabolic changes of variables, with constants supplied by actual metrics.
The off-disk tail and change of variables for the original cutoff kernels are
separate steps. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatFirstCorrectionNormalizedError (A H : ℂ → ℝ)
    (x : ℂ) (ε v : ℝ) (r : ℂ) : ℂ :=
  let δ := ε * Real.sqrt (v * (1 - v))
  (((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) *
    (chartHeatNormalizedDiagonalNumerator A H x v r δ -
      (δ : ℂ) * chartHeatNormalizedDiagonalLinearJet A H x v r -
      (δ : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet A H x v r)

/-- All apparent time-endpoint denominators are cancelled before estimating
the genuine rescaled remainder. The common polynomial Gaussian is integrable
independently of ε, v, and the base point. -/
theorem exists_chartHeatFirstCorrectionNormalizedError_bound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      x + (ε * Real.sqrt (v * (1 - v))) • r ∈ closedBall z₀ R →
      ‖chartHeatFirstCorrectionNormalizedError A H x ε v r‖ ≤
        C * ε * ((1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)) := by
  obtain ⟨α, hα, C₀, hC₀, hTaylor⟩ :=
    exists_chartHeatNormalizedNumeratorTaylorBound hA hH hApos hHpos hKΩ
  obtain ⟨b, hb, N, hbN, hHbound⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  refine ⟨α, hα, C₀ / (Real.pi ^ 2 * b), by positivity, ?_⟩
  intro x hx ε hε v hv r hyr
  let q := Real.sqrt (v * (1 - v))
  have hv0 : 0 < v := hv.1
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hHx : 0 < H x := hb.trans_le (hHbound x hx).1
  have hden : 0 < Real.pi ^ 2 * H x * ε ^ 2 * v := by positivity
  have hN := hTaylor x hx v ⟨hv.1.le, hv.2.le⟩ r (ε * q) hyr
  rw [abs_of_nonneg (mul_nonneg hε.le hq)] at hN
  have hdiv : C₀ / (Real.pi ^ 2 * H x) ≤ C₀ / (Real.pi ^ 2 * b) :=
    div_le_div_of_nonneg_left hC₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hHbound x hx).1 (sq_nonneg _))
  have htime : q ^ 3 / v ≤ 1 := chartHeatNormalizedCubicTimeFactor_le hv.1 hv.2
  have hcoef : (Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ * C₀ * (ε * q) ^ 3 ≤
      (C₀ / (Real.pi ^ 2 * b)) * ε := by
    calc
      _ = (C₀ / (Real.pi ^ 2 * H x)) * ε * (q ^ 3 / v) := by
        field_simp [Real.pi_ne_zero, hHx.ne', hε.ne', hv.1.ne']
        <;> ring
      _ ≤ (C₀ / (Real.pi ^ 2 * b)) * ε * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hdiv hε.le) htime
          (div_nonneg (pow_nonneg hq _) hv.1.le) (by positivity)
      _ = _ := mul_one _
  unfold chartHeatFirstCorrectionNormalizedError
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hden]
  calc
    _ ≤ (Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ *
        (C₀ * (ε * q) ^ 3 * (1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hden.le)
    _ = ((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ * C₀ * (ε * q) ^ 3) *
        ((1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

end ArithCoh.Archimedean
