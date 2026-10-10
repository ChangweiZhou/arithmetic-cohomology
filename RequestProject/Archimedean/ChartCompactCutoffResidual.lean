module

public import RequestProject.Archimedean.ChartCompactResidualCoefficients
public import RequestProject.Archimedean.ChartCutoffResidualSupport

/-! Actual compact-chart Gaussian bounds for the literal weighted residual.
The constants are produced from the smooth positive metrics and compact
tests; no completed Gaussian, Schur, or operator bound is assumed. -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartCompactCutoffResidual_gaussian_bound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ : 𝓓(Ω, ℂ)) {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x ∈ S, ∀ y ∈ S,
      ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H θ t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  obtain ⟨α, hα, M, hM, hb⟩ :=
    exists_chartCompactResidualCoefficientBounds A H hA hH hApos hHpos θ hS hsub
  let C : ℝ := (M + (3 * M ^ 3 + M ^ 4) + M ^ 4) *
    (2 * M / α * chartHeatGaussianPolynomialConstant α 3)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (chartHeatGaussianPolynomialConstant_nonneg hα 3))
  refine ⟨C + 1, by positivity, α / 2, half_pos hα, ?_⟩
  intro t ht x hx y hy
  have hraw := chartCutoffFrozenHeatResidual_density_norm_le A H θ ht hM.le x y
    (hApos x (hsub hx)) (hHpos x (hsub hx))
    (hApos y (hsub hy)) (hHpos y (hsub hy))
    (hH.contDiffAt (Ω.isOpen.mem_nhds (hsub hx)))
    (hb.inverse_upper x hx) (hb.metric_upper y hy) (hb.metric_lipschitz x hx y hy)
    (hb.logDerivative_upper x hx) (hb.cutoff_upper x) (hb.laplacian_upper x)
    (hb.partial_upper x) (hb.dbar_upper x)
  have habsorb := chartFrozenHeatGaussian_residual_polynomial_bound hα ht
    (hb.metric_lower y hy) (hb.metric_upper y hy)
    hM.le (show 0 ≤ 3 * M ^ 3 + M ^ 4 by positivity)
    (show 0 ≤ M ^ 4 by positivity) (x - y)
  have hnonneg := chartFrozenHeatGaussian_nonneg (half_pos hα) ht (x - y)
  exact (hraw.trans habsorb).trans (by
    change C * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t (x - y) ≤ _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hnonneg)

def chartCompactResidualKernel {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ) : ℂ :=
  if 0 < t then χ y * (((A y * H y : ℝ) : ℂ) *
    chartCutoffFrozenHeatResidual A H θ t x y) else 0

theorem chartCompactResidualKernel_pos {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y =
      χ y * (((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H θ t x y) := by
  simp only [chartCompactResidualKernel, if_pos ht]

theorem chartCompactResidualKernel_target_zero {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) {x : ℂ} (hx : x ∉ tsupport θ) (y : ℂ) :
    chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y = 0 := by
  simp only [chartCompactResidualKernel,
    chartCutoffFrozenHeatResidual_target_zero A H θ t hx y, mul_zero, ite_self]

theorem chartCompactResidualKernel_source_zero {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (x : ℂ) {y : ℂ} (hy : y ∉ tsupport χ) :
    chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y = 0 := by
  simp only [chartCompactResidualKernel, image_eq_zero_of_notMem_tsupport hy,
    zero_mul, ite_self]

theorem exists_chartCompactResidualKernel_gaussian_bound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x y,
      ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  let S := tsupport θ ∪ tsupport χ
  have hS : IsCompact S := θ.hasCompactSupport.union χ.hasCompactSupport
  have hsub : S ⊆ Ω := union_subset θ.tsupport_subset χ.tsupport_subset
  obtain ⟨B, hB, c, hc, hb⟩ :=
    exists_chartCompactCutoffResidual_gaussian_bound A H hA hH hApos hHpos θ hS hsub
  refine ⟨B, hB, c, hc, ?_⟩
  intro t ht x y
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [chartCompactResidualKernel_pos A H hA hH hApos hHpos θ χ ht x y, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ y)).trans (hb t ht x hx y hy)
    · have hyχ : y ∉ tsupport χ := fun h => hy (Or.inr h)
      rw [chartCompactResidualKernel_source_zero A H hA hH hApos hHpos θ χ t x hyχ, norm_zero]
      exact mul_nonneg (mul_nonneg hB.le (by positivity))
        (chartFrozenHeatGaussian_nonneg hc ht (x - y))
  · have hxθ : x ∉ tsupport θ := fun h => hx (Or.inl h)
    rw [chartCompactResidualKernel_target_zero A H hA hH hApos hHpos θ χ t hxθ y, norm_zero]
    exact mul_nonneg (mul_nonneg hB.le (by positivity))
      (chartFrozenHeatGaussian_nonneg hc ht (x - y))

end ArithCoh.Archimedean
