module

public import RequestProject.Archimedean.ChartHeatSecondAmplitudeVariation
public import RequestProject.Archimedean.ChartHeatSecondExponentialVariation

/-! A genuine endpoint-integrable pointwise remainder for the retained
second correction, obtained from actual metric jets and a common Gaussian. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

private theorem norm_second_product_sub_le (a b a₀ b₀ e e₀ : ℂ) :
    ‖a * b * e - a₀ * b₀ * e₀‖ ≤
      ‖a - a₀‖ * ‖b‖ * ‖e‖ + ‖a₀‖ * ‖b - b₀‖ * ‖e‖ +
        ‖a₀‖ * ‖b₀‖ * ‖e - e₀‖ := by
  have hid : a * b * e - a₀ * b₀ * e₀ =
      (a - a₀) * b * e + a₀ * (b - b₀) * e + a₀ * b₀ * (e - e₀) := by ring
  rw [hid]
  simpa only [norm_mul] using
    (norm_add_le ((a - a₀) * b * e + a₀ * (b - b₀) * e)
      (a₀ * b₀ * (e - e₀))).trans (add_le_add (norm_add_le _ _) le_rfl)

def chartHeatSecondRescaledNumerator (A H : ℂ → ℝ) (x : ℂ)
    (ε u v w : ℝ) (p q : ℂ) : ℂ :=
  chartHeatSecondRescaledAmplitude A H x ε v p q *
    chartHeatSecondRescaledAmplitude A H x ε w q 0 *
      (chartHeatSecondMetricExponential A x ε u v w p q : ℂ)

def chartHeatSecondFrozenNumerator (A H : ℂ → ℝ) (x : ℂ)
    (u v w : ℝ) (p q : ℂ) : ℂ :=
  chartHeatSecondLinearAmplitude A H x v p q *
    chartHeatSecondLinearAmplitude A H x w q 0 *
      (Real.exp (-A x * chartHeatSecondGaussianEnergy u v w p q) : ℂ)

theorem exists_chartHeatSecondNumeratorRemainderBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ 1 → w ≤ 1 →
      ∀ p q : ℂ, x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledNumerator A H x ε u v w p q -
          chartHeatSecondFrozenNumerator A H x u v w p q‖ ≤
        C * ε / (Real.sqrt v * Real.sqrt w) *
          Real.exp (-c * chartHeatSecondGaussianEnergy u v w p q) := by
  obtain ⟨B, hB, hnorm⟩ := exists_chartHeatSecondAmplitudeNormBound hA hH hHpos hKΩ
  obtain ⟨D, hD, hdiff⟩ := exists_chartHeatSecondAmplitudeVariationBound hA hH hHpos hKΩ
  obtain ⟨α, hα, F, hF, hexp⟩ :=
    exists_chartHeatSecondExponentialVariationBound hA hH hApos hHpos hKΩ
  let C₀ := 4 * B * D + B ^ 2 * F
  let C := C₀ * (4 * chartHeatGaussianPolynomialConstant α 9)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨α / 2, half_pos hα, C, by
    dsimp [C]
    exact mul_nonneg hC₀ (mul_nonneg (by norm_num)
      (chartHeatGaussianPolynomialConstant_nonneg hα 9)), ?_⟩
  intro x hx ε hε u v w hu hv hw hu1 hw1 p q hp hq
  let E := chartHeatSecondGaussianEnergy u v w p q
  let P := 1 + Real.sqrt E
  let V := ‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2
  let W := ‖q‖ / w + ‖q‖ ^ 3 / w ^ 2
  let G := Real.exp (-α * E)
  have hE : 0 ≤ E := (chartHeatSecondGaussianEnergy_components hu hv hw p q).1
  have hP : 1 ≤ P := by dsimp [P]; linarith [Real.sqrt_nonneg E]
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hG : 0 ≤ G := Real.exp_nonneg _
  obtain ⟨hpE, hqE, hdE, hwE⟩ := chartHeatSecondGaussianEnergy_norms hu hv hw hu1 hw1 p q
  have hS₁ : 1 + ‖p‖ + ‖q‖ ≤ 2 * P := by dsimp [P]; linarith
  have hS₂ : 1 + ‖q‖ + ‖(0 : ℂ)‖ ≤ 2 * P := by
    simp only [norm_zero]
    dsimp [P]
    linarith [Real.sqrt_nonneg E]
  have hx₀ : x + ε • (0 : ℂ) ∈ closedBall z₀ R := by simpa only [smul_zero, add_zero] using hx
  obtain ⟨hvN, hv₀⟩ := hnorm x hx ε hε v hv p q hp hq
  obtain ⟨hwN, hw₀⟩ := hnorm x hx ε hε w hw q 0 hq hx₀
  simp only [sub_zero] at hwN hw₀
  have hvD : ‖chartHeatSecondRescaledAmplitude A H x ε v p q -
      chartHeatSecondLinearAmplitude A H x v p q‖ ≤ 2 * D * ε * P * V := by
    calc
      _ ≤ D * ε * (1 + ‖p‖ + ‖q‖) * V := hdiff x hx ε hε v hv p q hp hq
      _ ≤ D * ε * (2 * P) * V := by gcongr
      _ = _ := by ring
  have hwD : ‖chartHeatSecondRescaledAmplitude A H x ε w q 0 -
      chartHeatSecondLinearAmplitude A H x w q 0‖ ≤ 2 * D * ε * P * W := by
    have h := hdiff x hx ε hε w hw q 0 hq hx₀
    simp only [sub_zero] at h
    calc
      _ ≤ D * ε * (1 + ‖q‖ + ‖(0 : ℂ)‖) * W := h
      _ ≤ D * ε * (2 * P) * W := by gcongr
      _ = _ := by ring
  obtain ⟨heN, heD⟩ := hexp x hx ε hε u v w hu hv hw hu1 hw1 p q hp hq
  have he : ‖(chartHeatSecondMetricExponential A x ε u v w p q : ℂ)‖ ≤ G := by
    have hpos : 0 < chartHeatSecondMetricExponential A x ε u v w p q := Real.exp_pos _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact heN
  have hed : ‖(chartHeatSecondMetricExponential A x ε u v w p q : ℂ) -
      (Real.exp (-A x * E) : ℂ)‖ ≤ F * ε * P ^ 3 * G := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using heD
  have hpoly : ‖chartHeatSecondRescaledNumerator A H x ε u v w p q -
      chartHeatSecondFrozenNumerator A H x u v w p q‖ ≤
      C₀ * ε * (P ^ 3 * V * W * G) := by
    unfold chartHeatSecondRescaledNumerator chartHeatSecondFrozenNumerator
    calc
      _ ≤ _ := norm_second_product_sub_le _ _ _ _ _ _
      _ ≤ (2 * D * ε * P * V) * (B * W) * G +
          (B * V) * (2 * D * ε * P * W) * G +
          (B * V) * (B * W) * (F * ε * P ^ 3 * G) := by gcongr
      _ = 4 * B * D * ε * P * V * W * G + B ^ 2 * F * ε * P ^ 3 * V * W * G := by ring
      _ ≤ 4 * B * D * ε * P ^ 3 * V * W * G +
          B ^ 2 * F * ε * P ^ 3 * V * W * G := by
        gcongr
        simpa only [pow_one] using pow_le_pow_right₀ hP (show 1 ≤ (3 : ℕ) by decide)
      _ = _ := by dsimp only [C₀]; ring
  have habsorb := chartHeatSecondEnergy_two_amplitudes_absorb hα hu hv hw hu1 hw1 p q 3
  norm_num only [Nat.reduceAdd] at habsorb
  calc
    _ ≤ C₀ * ε * (P ^ 3 * V * W * G) := hpoly
    _ ≤ C₀ * ε * ((4 * chartHeatGaussianPolynomialConstant α 9) /
        (Real.sqrt v * Real.sqrt w) * Real.exp (-(α / 2) * E)) :=
      mul_le_mul_of_nonneg_left habsorb (mul_nonneg hC₀ hε.le)
    _ = _ := by dsimp only [C]; ring

end ArithCoh.Archimedean
