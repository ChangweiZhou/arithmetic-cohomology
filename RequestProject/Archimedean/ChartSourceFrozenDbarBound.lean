module

public import RequestProject.Archimedean.ChartSourceFrozenDbarColumn
public import RequestProject.Archimedean.ChartCompactResidualCoefficients

/-! New genuine half-power Gaussian bound for the spatial derivative column.
Every constant comes from the actual positive smooth metrics and compact
cutoffs. The accepted polynomial absorption retains the integrable t^-1/2
profile needed for the original graph estimate. Fresh Lean is required. -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartSourceFrozenHeatColumn_dbar_gaussian_bound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ y ∈ Ω, 0 < A y) (hHpos : ∀ y ∈ Ω, 0 < H y)
    (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x y,
      ‖chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y) x‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  obtain ⟨α, hα, M, hM, hb⟩ :=
    exists_chartCompactResidualCoefficientBounds A H hA hH hApos hHpos θ
      χ.hasCompactSupport χ.tsupport_subset
  let B₀ := (M + M ^ 2) *
    (2 * M / α * chartHeatGaussianPolynomialConstant α 3)
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]
    exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (chartHeatGaussianPolynomialConstant_nonneg hα 3))
  refine ⟨B₀ + 1, by positivity, α / 2, half_pos hα, ?_⟩
  intro t ht x y
  rw [chartSourceFrozenHeatColumn_dbar_apply A H hApos hHpos θ χ]
  by_cases hy : χ y = 0
  · rw [hy, zero_mul, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (chartFrozenHeatGaussian_nonneg (half_pos hα) ht (x - y))
  have hys : y ∈ tsupport χ := subset_tsupport _ (Function.mem_support.mpr hy)
  have ha : 0 < A y := hApos y (χ.tsupport_subset hys)
  have hg := chartFrozenHeatGaussian_nonneg ha ht (x - y)
  have hθ : ‖chartDbar Ω θ x‖ ≤ M := hb.dbar_upper x
  have hmul : ‖((A y / t : ℝ) : ℂ) * (x - y) * θ x‖ ≤
      (A y / t * ‖x - y‖) * M := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ha.le ht.le)]
    exact mul_le_mul_of_nonneg_left (hb.cutoff_upper x) (by positivity)
  have hd : ‖chartDbar Ω θ x - ((A y / t : ℝ) : ℂ) * (x - y) * θ x‖ ≤
      M + M ^ 2 * ‖x - y‖ / t := by
    calc
      _ ≤ ‖chartDbar Ω θ x‖ + ‖((A y / t : ℝ) : ℂ) * (x - y) * θ x‖ :=
        norm_sub_le _ _
      _ ≤ M + (A y / t * ‖x - y‖) * M := add_le_add hθ hmul
      _ ≤ M + (M / t * ‖x - y‖) * M := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hb.metric_upper y hys) ht.le) (norm_nonneg _)) hM.le)
      _ = _ := by ring
  have habs := chartFrozenHeatGaussian_residual_polynomial_bound hα ht
    (hb.metric_lower y hys) (hb.metric_upper y hys) hM.le
    (sq_nonneg M) (le_refl (0 : ℝ)) (x - y)
  have habs' : (M + M ^ 2 * ‖x - y‖ / t) * chartFrozenHeatGaussian (A y) t (x - y) ≤
      B₀ * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t (x - y) := by
    simpa only [zero_mul, zero_div, add_zero, B₀] using habs
  calc
    _ = ‖χ y‖ *
        ‖chartDbar Ω θ x - ((A y / t : ℝ) : ℂ) * (x - y) * θ x‖ *
          chartFrozenHeatGaussian (A y) t (x - y) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
    _ ≤ (M + M ^ 2 * ‖x - y‖ / t) * chartFrozenHeatGaussian (A y) t (x - y) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) (hχ y)).trans hd) hg
    _ ≤ B₀ * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t (x - y) := habs'
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (chartFrozenHeatGaussian_nonneg (half_pos hα) ht (x - y))

end ArithCoh.Archimedean
