module

public import RequestProject.Archimedean.ChartHeatDiagonalLinearIntegrability
public import RequestProject.Archimedean.ChartHeatMetricBounds

/-! Uniform compact-disk bounds for the actual finite jet retained in the
first correction. All constants are produced from A,H and their derivatives. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- The complete first two normalized jets, before removal of the cutoff. -/
def chartHeatFirstDiagonalJetIntegrand (A H : ℂ → ℝ)
    (x : ℂ) (ε v : ℝ) (r : ℂ) : ℂ :=
  chartHeatFirstDiagonalLinearIntegrand A H x ε v r +
    (((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
      chartHeatNormalizedDiagonalQuadraticJet A H x v r

theorem measurable_chartHeatFirstDiagonalJetIntegrand (A H : ℂ → ℝ)
    (x : ℂ) (ε : ℝ) :
    Measurable (fun q : ℝ × ℂ => chartHeatFirstDiagonalJetIntegrand A H x ε q.1 q.2) := by
  unfold chartHeatFirstDiagonalJetIntegrand chartHeatFirstDiagonalLinearIntegrand
    chartHeatNormalizedDiagonalLinearJet chartHeatNormalizedDiagonalQuadraticJet
    chartHeatNormalizedAmplitudeLinearJet chartHeatNormalizedAmplitudeQuadraticJet
    chartHeatNormalizedExponentialLinearJet chartHeatNormalizedDiagonalExponential
  fun_prop

theorem integrable_chartHeatFirstDiagonalJetIntegrand {A H : ℂ → ℝ} {x : ℂ}
    (hA : 0 < A x) (hH : 0 < H x) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun q : ℝ × ℂ => chartHeatFirstDiagonalJetIntegrand A H x ε q.1 q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
  (integrable_chartHeatFirstDiagonalLinearIntegrand hA hH hε).add
    (integrable_chartHeatFirstDiagonalConstantNormalized hA hH)

/-- Full-plane odd cancellation leaves exactly the genuine absolutely
integrable Gaussian/time coefficient. -/
theorem integral_chartHeatFirstDiagonalJetIntegrand {A H : ℂ → ℝ} {x : ℂ}
    (hA : 0 < A x) (hH : 0 < H x) {ε : ℝ} (hε : 0 < ε) :
    (∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ,
      chartHeatFirstDiagonalJetIntegrand A H x ε v r) =
        chartHeatFirstDiagonalConstantNormalized A H x := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hL := integrable_chartHeatFirstDiagonalLinearIntegrand hA hH hε
  have hQ := integrable_chartHeatFirstDiagonalConstantNormalized hA hH
  change (∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ,
    ((fun q : ℝ × ℂ => chartHeatFirstDiagonalLinearIntegrand A H x ε q.1 q.2) +
      (fun q : ℝ × ℂ => (((1 - q.1) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalQuadraticJet A H x q.1 q.2)) (v, r)) = _
  rw [← integral_prod _ (hL.add hQ)]
  simp only [Pi.add_apply]
  rw [integral_add hL hQ, integral_prod _ hL, integral_prod _ hQ,
    integral_chartHeatFirstDiagonalLinearIntegrand, zero_add] <;> rfl

/-- A common positive Gaussian rate and two finite constants are constructed
from actual smooth positive metrics. The linear endpoint is v^(-1/2). -/
theorem exists_chartHeatFirstDiagonalJetIntegrand_bound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ a > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ x ∈ closedBall z₀ R,
      ∀ ε : ℝ, 0 < ε → ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      ‖chartHeatFirstDiagonalJetIntegrand A H x ε v r‖ ≤
        (C₁ / ε * (Real.sqrt v)⁻¹ + C₂) *
          ((1 + ‖r‖) ^ 6 * Real.exp (-a * ‖r‖ ^ 2)) := by
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨b, hb, Hmax, hbHmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  let C₁ := 2 * M ^ 2 / (Real.pi ^ 2 * b)
  let C₂ := 4 * M ^ 3 / (Real.pi ^ 2 * b)
  have hM0 : 0 ≤ M := by linarith
  refine ⟨a, ha, C₁, by dsimp [C₁]; positivity,
    C₂, by dsimp [C₂]; positivity, ?_⟩
  intro x hx ε hε v hv r
  obtain ⟨hxA, hxDA, hxDDA, hxD, hxDD⟩ := hMb x hx
  have hHx := hHpos x (hKΩ hx)
  have hden : 0 < Real.pi ^ 2 * H x * ε := by positivity
  have hE : Real.exp (-A x * ‖r‖ ^ 2) ≤ Real.exp (-a * ‖r‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hAb x hx).1) (sq_nonneg _)
  have hp : (1 + ‖r‖) ^ 3 ≤ (1 + ‖r‖) ^ 6 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg r]) (by decide)
  have hlincoef : |Real.sqrt (v * (1 - v)) / (Real.pi ^ 2 * H x * ε * v)| ≤
      (Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt v)⁻¹ := by
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hden.le hv.1.le))]
    calc
      _ = (Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt (v * (1 - v)) / v) := by
        field_simp [Real.pi_ne_zero, hHx.ne', hε.ne', hv.1.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (chartHeatNormalizedLinearTimeFactor_le hv.1)
        (inv_nonneg.mpr hden.le)
  have hlinconst : 2 * M ^ 2 / (Real.pi ^ 2 * H x) ≤ C₁ :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hHb x hx).1 (sq_nonneg _))
  have hlin : ‖chartHeatFirstDiagonalLinearIntegrand A H x ε v r‖ ≤
      (C₁ / ε * (Real.sqrt v)⁻¹) *
        ((1 + ‖r‖) ^ 6 * Real.exp (-a * ‖r‖ ^ 2)) := by
    unfold chartHeatFirstDiagonalLinearIntegrand
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt v)⁻¹) *
          (2 * M ^ 2 * (1 + ‖r‖) ^ 3 * Real.exp (-A x * ‖r‖ ^ 2)) :=
        mul_le_mul hlincoef (norm_chartHeatNormalizedDiagonalLinearJet_le hM
          ⟨hv.1.le, hv.2.le⟩ hxA hxDA hxDDA hxD hxDD r) (norm_nonneg _) (by positivity)
      _ = ((2 * M ^ 2 / (Real.pi ^ 2 * H x)) / ε * (Real.sqrt v)⁻¹) *
          ((1 + ‖r‖) ^ 3 * Real.exp (-A x * ‖r‖ ^ 2)) := by
        field_simp [Real.pi_ne_zero, hHx.ne', hε.ne']
        <;> ring
      _ ≤ _ := by gcongr
  have hquadcoef : |(1 - v) / (Real.pi ^ 2 * H x)| ≤ (Real.pi ^ 2 * H x)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi ^ 2 * H x),
      abs_of_pos (sub_pos.mpr hv.2)]
    simpa only [one_div] using div_le_div_of_nonneg_right
      (show 1 - v ≤ 1 by linarith [hv.1]) (by positivity : 0 ≤ Real.pi ^ 2 * H x)
  have hquadconst : 4 * M ^ 3 / (Real.pi ^ 2 * H x) ≤ C₂ :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hHb x hx).1 (sq_nonneg _))
  have hquad : ‖(((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalQuadraticJet A H x v r‖ ≤
      C₂ * ((1 + ‖r‖) ^ 6 * Real.exp (-a * ‖r‖ ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (Real.pi ^ 2 * H x)⁻¹ *
          (4 * M ^ 3 * (1 + ‖r‖) ^ 6 * Real.exp (-A x * ‖r‖ ^ 2)) :=
        mul_le_mul hquadcoef (norm_chartHeatNormalizedDiagonalQuadraticJet_le hM
          ⟨hv.1.le, hv.2.le⟩ hxA hxDA hxDDA hxD hxDD r) (norm_nonneg _) (by positivity)
      _ = (4 * M ^ 3 / (Real.pi ^ 2 * H x)) *
          ((1 + ‖r‖) ^ 6 * Real.exp (-A x * ‖r‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr
  exact (norm_add_le _ _).trans ((add_le_add hlin hquad).trans_eq (by ring))

end ArithCoh.Archimedean
