module

public import RequestProject.Archimedean.ChartHeatSecondFrozenJets
public import RequestProject.Archimedean.ChartHeatMetricBounds

/-! Uniform Gaussian envelopes for the genuine frozen metric jets. The
residual retains the time degree needed by the two-residual Beta integral. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatSecondFrozenJetGaussianBounds
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ B ≥ 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R,
      ∀ t : ℝ, 0 < t → ∀ p q : ℂ,
      ‖chartHeatSecondFrozenKernel A H x t p q‖ ≤
          B / t * Real.exp (-c * ‖p - q‖ ^ 2 / t) ∧
        ‖chartHeatSecondFrozenResidualJet A H x t p q‖ ≤
          C / (t * Real.sqrt t) * Real.exp (-c * ‖p - q‖ ^ 2 / t) := by
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨b, hb, Hmax, hbHmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  let c := a / 2
  let P := chartHeatGaussianPolynomialConstant a 3
  let B := 1 / (Real.pi * b)
  let C := 2 * M ^ 2 * P / (Real.pi * b * a)
  have hc : 0 < c := half_pos ha
  have hP : 0 ≤ P := chartHeatGaussianPolynomialConstant_nonneg ha 3
  refine ⟨c, hc, B, by dsimp [B]; positivity, C, by dsimp [C]; positivity, ?_⟩
  intro x hx t ht p q
  have hax : a ≤ A x := (hAb x hx).1
  have hhx : b ≤ H x := (hHb x hx).1
  have hAx : 0 < A x := ha.trans_le hax
  have hHx : 0 < H x := hb.trans_le hhx
  have hcAx : c ≤ A x := (by dsimp [c]; linarith : c ≤ a).trans hax
  have hQcoeff : (Real.pi * t * H x)⁻¹ ≤ B / t := by
    have hbase : 1 / (Real.pi * H x) ≤ B :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos Real.pi_pos hb)
        (mul_le_mul_of_nonneg_left hhx Real.pi_pos.le)
    calc
      _ = (1 / (Real.pi * H x)) / t := by
        field_simp [Real.pi_ne_zero, hHx.ne', ht.ne']
        <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right hbase ht.le
  have hQexp : Real.exp (-(A x / t) * ‖p - q‖ ^ 2) ≤
      Real.exp (-c * ‖p - q‖ ^ 2 / t) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = (-A x / t) * ‖p - q‖ ^ 2 := by ring
      _ ≤ (-c / t) * ‖p - q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (neg_le_neg hcAx) ht.le) (sq_nonneg _)
      _ = _ := by ring
  constructor
  · simp only [chartHeatSecondFrozenKernel, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv]
    rw [abs_of_pos (by positivity : 0 < Real.pi * t * H x),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hQcoeff hQexp (Real.exp_nonneg _) (by dsimp [B]; positivity)
  · let τ := Real.sqrt t
    let r := τ⁻¹ • (p - q)
    have hτ : 0 < τ := Real.sqrt_pos.mpr ht
    have hτ2 : τ ^ 2 = t := Real.sq_sqrt ht.le
    have hτ3 : τ ^ 3 = t * τ := by rw [pow_succ, hτ2]
    have hn : ‖r‖ ^ 2 = ‖p - q‖ ^ 2 / t := by
      dsimp only [r]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ, mul_pow, inv_pow, hτ2]
      ring
    have hs := chartHeatSecondFrozenResidualJet_rescale hτ.ne' hAx.ne' hHx.ne' p q
    rw [hτ2] at hs
    rw [hs]
    change ‖(((Real.pi * H x * A x * τ ^ 3)⁻¹ : ℝ) : ℂ) *
      chartHeatNormalizedAmplitudeLinearJet A H x 0 r *
        (Real.exp (-A x * ‖r‖ ^ 2) : ℂ)‖ ≤ _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rw [abs_of_pos (by positivity : 0 < Real.pi * H x * A x * τ ^ 3),
      abs_of_pos (Real.exp_pos _)]
    obtain ⟨hAv, hDA, hDDA, hD, hDD⟩ := hMb x hx
    have hU := (chartHeatNormalizedAmplitudeJets_norm_le hM
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      hAv hDA hDDA hD hDD r).1
    have hsmall : Real.exp (-A x * ‖r‖ ^ 2) ≤ Real.exp (-a * ‖r‖ ^ 2) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hax) (sq_nonneg _))
    have habsorb : (1 + ‖r‖) ^ 3 * Real.exp (-a * ‖r‖ ^ 2) ≤
        P * Real.exp (-c * ‖r‖ ^ 2) := chartHeatGaussianPolynomial_absorb ha 3 r
    have hbase : 2 * M ^ 2 * P / (Real.pi * H x * A x) ≤ C := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hhx Real.pi_pos.le) hax
        ha.le (by positivity)
    have hcoeff : (Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2 * P) ≤
        C / (t * τ) := by
      calc
        _ = (2 * M ^ 2 * P / (Real.pi * H x * A x)) / (t * τ) := by
          rw [hτ3]
          field_simp [Real.pi_ne_zero, hHx.ne', hAx.ne', ht.ne', hτ.ne']
          <;> ring
        _ ≤ _ := div_le_div_of_nonneg_right hbase (mul_nonneg ht.le hτ.le)
    have hexp : Real.exp (-c * ‖r‖ ^ 2) = Real.exp (-c * ‖p - q‖ ^ 2 / t) := by
      rw [hn]
      congr 1
      ring
    calc
      _ ≤ (Real.pi * H x * A x * τ ^ 3)⁻¹ *
          (2 * M ^ 2 * (1 + ‖r‖) ^ 3) * Real.exp (-a * ‖r‖ ^ 2) := by gcongr
      _ = ((Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2)) *
          ((1 + ‖r‖) ^ 3 * Real.exp (-a * ‖r‖ ^ 2)) := by ring
      _ ≤ ((Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2)) *
          (P * Real.exp (-c * ‖r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = ((Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2 * P)) *
          Real.exp (-c * ‖r‖ ^ 2) := by ring
      _ ≤ (C / (t * τ)) * Real.exp (-c * ‖r‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
      _ = _ := by rw [hexp]

end ArithCoh.Archimedean
