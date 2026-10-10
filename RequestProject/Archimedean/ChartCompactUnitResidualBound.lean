module

public import RequestProject.Archimedean.ChartCompactResidualCoefficients

/-! The principal unit-cutoff residual has the same genuine compact-chart
half-power Gaussian bound. The zero compact test is used only to reuse the
actual metric-constant producer; the estimated residual is literally R₁. -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartCompactUnitResidual_gaussian_bound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x ∈ S, ∀ y ∈ S,
      ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  obtain ⟨α, hα, M, hM, hb⟩ :=
    exists_chartCompactResidualCoefficientBounds A H hA hH hApos hHpos (0 : 𝓓(Ω, ℂ)) hS hsub
  let C : ℝ := ((M ^ 2 + M ^ 3) + M ^ 3) *
    (2 * M / α * chartHeatGaussianPolynomialConstant α 3)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (chartHeatGaussianPolynomialConstant_nonneg hα 3))
  refine ⟨C + 1, by positivity, α / 2, half_pos hα, ?_⟩
  intro t ht x hx y hy
  have hraw := chartCutoffFrozenHeatResidual_one_density_norm_le A H ht hM.le x y
    (hApos x (hsub hx)) (hHpos x (hsub hx))
    (hApos y (hsub hy)) (hHpos y (hsub hy))
    (hH.contDiffAt (Ω.isOpen.mem_nhds (hsub hx)))
    (hb.inverse_upper x hx) (hb.metric_upper y hy)
    (hb.metric_lipschitz x hx y hy) (hb.logDerivative_upper x hx)
  have hg := chartFrozenHeatGaussian_residual_polynomial_bound hα ht
    (hb.metric_lower y hy) (hb.metric_upper y hy)
    (show 0 ≤ (0 : ℝ) from le_rfl) (show 0 ≤ M ^ 2 + M ^ 3 by positivity)
    (show 0 ≤ M ^ 3 by positivity) (x - y)
  have hpoly :
      (M ^ 3 * ‖x - y‖ ^ 3 / t ^ 2 + (M ^ 2 + M ^ 3) * ‖x - y‖ / t) *
        chartFrozenHeatGaussian (A y) t (x - y) ≤
      C * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t (x - y) := by
    convert hg using 1 <;> dsimp [C] <;> ring
  exact (hraw.trans hpoly).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (chartFrozenHeatGaussian_nonneg (half_pos hα) ht (x - y)))

end ArithCoh.Archimedean
