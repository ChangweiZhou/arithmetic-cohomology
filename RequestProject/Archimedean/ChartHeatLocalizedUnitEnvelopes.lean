module

public import RequestProject.Archimedean.ChartHeatLocalizedUnitResidual
public import RequestProject.Archimedean.ChartCompactUnitResidualBound
public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope
public import RequestProject.Archimedean.ChartHeatPositiveMetricBounds

/-! Actual compact metric data supply the localized original Q₀ and R₁
kernel envelopes. No kernel envelope is assumed. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartHeatLocalizedUnitEnvelopes {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ B ≥ 0, ∃ C ≥ 0,
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
          (fun _ => B) 1 ∧
        MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedUnitResidual A H ψ)
          (fun t => C / Real.sqrt t) 1 := by
  obtain ⟨α, hα, β, hαβ, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨D, hD, c, hc, hRb⟩ := exists_chartCompactUnitResidual_gaussian_bound
    A H hA hH hApos hHpos ψ.hasCompactSupport ψ.tsupport_subset
  have hβ : 0 < β := hα.trans_le hαβ
  let B₀ := β / Real.pi
  let C₀ := 2 * D * c / Real.pi
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hψmul (x y : ℂ) : |ψ x * ψ y| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul
        (by simpa only [Real.norm_eq_abs] using hψ x)
        (by simpa only [Real.norm_eq_abs] using hψ y) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one _
  have hQbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℂ) :
      ‖chartHeatLocalizedFirstKernel A ψ t x y‖ ≤
        B₀ / t * Real.exp (-α * ‖x-y‖ ^ 2 / t) := by
    by_cases hx : ψ x = 0
    · simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
        hx, zero_mul, Complex.ofReal_zero, norm_zero]
      positivity
    by_cases hy : ψ y = 0
    · simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
        hy, mul_zero, zero_mul, Complex.ofReal_zero, norm_zero]
      positivity
    have hxS : x ∈ tsupport ψ := subset_closure hx
    have hyS : y ∈ tsupport ψ := subset_closure hy
    have hG := chartFrozenHeatGaussian_nonneg (hApos y (ψ.tsupport_subset hyS)) ht (x-y)
    calc
      _ = |ψ x * ψ y| * chartFrozenHeatGaussian (A y) t (x-y) := by
        simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
      _ ≤ 1 * chartFrozenHeatGaussian (A y) t (x-y) :=
        mul_le_mul_of_nonneg_right (hψmul x y) hG
      _ = chartFrozenHeatGaussian (A y) t (x-y) := one_mul _
      _ ≤ (β / α) * chartFrozenHeatGaussian α t (x-y) :=
        chartFrozenHeatGaussian_mono_bound hα ht (hAb y hyS).1 (hAb y hyS).2 (x-y)
      _ = _ := by
        unfold chartFrozenHeatGaussian
        have he : -(α / t) * ‖x-y‖ ^ 2 = -α * ‖x-y‖ ^ 2 / t := by ring
        rw [he]
        dsimp only [B₀]
        field_simp [hα.ne', ht.ne', Real.pi_ne_zero]
        <;> ring
  have hRbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℂ) :
      ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ ≤
        (C₀ / Real.sqrt t) / t * Real.exp (-c * ‖x-y‖ ^ 2 / t) := by
    by_cases hx : ψ x = 0
    · simp only [chartHeatLocalizedUnitResidual, if_pos ht, hx, zero_mul,
        Complex.ofReal_zero, norm_zero]
      positivity
    by_cases hy : ψ y = 0
    · simp only [chartHeatLocalizedUnitResidual, if_pos ht, hy, mul_zero,
        Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    have hxS : x ∈ tsupport ψ := subset_closure hx
    have hyS : y ∈ tsupport ψ := subset_closure hy
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsq1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hinv : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hsq).mpr (by simpa only [one_mul] using hsq1)
    have htime : 1 + 1 / Real.sqrt t ≤ 2 / Real.sqrt t := by
      have htwo : 2 / Real.sqrt t = 1 / Real.sqrt t + 1 / Real.sqrt t := by ring
      rw [htwo]
      linarith only [hinv]
    calc
      _ = |ψ x * ψ y| *
          ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ := by
        simp only [chartHeatLocalizedUnitResidual, if_pos ht, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ :=
        mul_le_mul_of_nonneg_right (hψmul x y) (norm_nonneg _)
      _ = ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ := one_mul _
      _ ≤ D * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x-y) := hRb t ht x hxS y hyS
      _ ≤ D * (2 / Real.sqrt t) * chartFrozenHeatGaussian c t (x-y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hD.le)
          (chartFrozenHeatGaussian_nonneg hc ht (x-y))
      _ = _ := by
        unfold chartFrozenHeatGaussian
        have he : -(c / t) * ‖x-y‖ ^ 2 = -c * ‖x-y‖ ^ 2 / t := by ring
        rw [he]
        dsimp only [C₀]
        ring
  have hQ := chartHeatGaussianPlaneKernelEnvelope (T := 1) hα
    (measurable_chartHeatLocalizedFirstKernel A hA.continuousOn ψ)
    (fun _ _ _ => hB₀) hQbound
  have hR := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC₀ (Real.sqrt_nonneg t)) hRbound
  refine ⟨(1 + Real.pi / α) * B₀, by positivity,
    (1 + Real.pi / c) * C₀, by positivity, hQ, ?_⟩
  simpa only [div_eq_mul_inv, mul_assoc] using hR

end ArithCoh.Archimedean
