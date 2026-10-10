module

public import RequestProject.Archimedean.ChartSourceFrozenHeatKernelContinuity

/-! A genuine compact source cutoff produces the uniform positive metric
range needed for the actual frozen Gaussian bound. -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartSourceFrozenHeatKernel_gaussian_bound {Ω : Opens ℂ}
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ x ∈ Ω, 0 < A x)
    (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x y,
      ‖(chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)‖ ≤
        B * chartFrozenHeatGaussian c t (x - y) := by
  have hbounds : ∃ α > 0, ∃ β, α ≤ β ∧
      ∀ y ∈ tsupport χ, α ≤ A y ∧ A y ≤ β := by
    rcases (tsupport χ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, 1, le_rfl, by simp [he]⟩
    · have hc := hA.continuousOn.mono χ.tsupport_subset
      obtain ⟨u, hu, hmin⟩ := χ.hasCompactSupport.exists_isMinOn hne hc
      obtain ⟨v, hv, hmax⟩ := χ.hasCompactSupport.exists_isMaxOn hne hc
      exact ⟨A u, hApos u (χ.tsupport_subset hu), A v, hmax hu,
        fun y hy => ⟨hmin hy, hmax hy⟩⟩
  obtain ⟨α, hα, β, hαβ, hb⟩ := hbounds
  have hβ : 0 < β := hα.trans_le hαβ
  refine ⟨β / α + 1, by positivity, α, hα, ?_⟩
  intro t ht x y
  by_cases hy : y ∈ tsupport χ
  · have ha : 0 < A y := hApos y (χ.tsupport_subset hy)
    have hg := chartFrozenHeatGaussian_nonneg ha ht (x - y)
    have hcut : ‖ψ x‖ * ‖χ y‖ ≤ 1 := by
      exact (mul_le_mul (hψ x) (hχ y) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    calc
      _ = (‖ψ x‖ * ‖χ y‖) * chartFrozenHeatGaussian (A y) t (x - y) := by
        rw [Complex.norm_real]
        simp only [chartSourceFrozenHeatKernel, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hg]
      _ ≤ chartFrozenHeatGaussian (A y) t (x - y) := mul_le_of_le_one_left hg hcut
      _ ≤ (β / α) * chartFrozenHeatGaussian α t (x - y) :=
        chartFrozenHeatGaussian_mono_bound hα ht (hb y hy).1 (hb y hy).2 (x - y)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
        (chartFrozenHeatGaussian_nonneg hα ht (x - y))
  · rw [chartSourceFrozenHeatKernel_source_zero A ψ χ t x hy, Complex.ofReal_zero, norm_zero]
    exact mul_nonneg (by positivity) (chartFrozenHeatGaussian_nonneg hα ht (x - y))

end ArithCoh.Archimedean
