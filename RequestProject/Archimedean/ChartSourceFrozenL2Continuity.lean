module

public import RequestProject.Archimedean.ChartSourceFrozenHeatSchur
public import RequestProject.Archimedean.ChartCompactKernelStrongContinuity

/-! Positive-time strong continuity of the actual source-frozen plane
operator, using its fixed genuine cutoff supports and normalized Gaussian
bound. The separate initial theorem retains the actual cutoff multiplier. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (ψ χ : 𝓓(Ω, ℝ))
  (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)

theorem chartSourceFrozenOperatorTotal_continuousAt
    (f : Lp ℂ 2 (volume : Measure ℂ)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f) t₀ := by
  let K : ℝ → ℂ → ℂ → ℂ := fun t x y =>
    if 0 < t then (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ) else 0
  let C := chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ
  let c := chartSourceFrozenGaussianRate A hA hApos ψ χ hψ hχ
  have hC : 0 < C := chartSourceFrozenSchurConstant_pos A hA hApos ψ χ hψ hχ
  have hc : 0 < c := chartSourceFrozenGaussianRate_pos A hA hApos ψ χ hψ hχ
  let b : ℝ → ℝ := fun t => C * (c / (Real.pi * t))
  have hbn : 0 ≤ b t₀ := by dsimp [b]; positivity
  have hbc : ContinuousAt b t₀ := by
    dsimp only [b]
    exact continuousAt_const.mul
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero Real.pi_ne_zero ht₀.ne'))
  have hk (t : ℝ) (ht : 0 < t) (x y : ℂ) : ‖K t x y‖ ≤ b t := by
    have he : Real.exp (-(c / t) * ‖x - y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hc.le ht.le)) (sq_nonneg _))
    simp only [K, if_pos ht]
    calc
      _ ≤ C * chartFrozenHeatGaussian c t (x - y) :=
        chartSourceFrozenHeatKernel_gaussian_bound A hA hApos ψ χ hψ hχ ht x y
      _ ≤ b t := by
        unfold chartFrozenHeatGaussian
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (div_nonneg hc.le (mul_nonneg Real.pi_pos.le ht.le)) he) hC.le
  have he : ∀ᶠ t in 𝓝 t₀, b t < b t₀ + 1 :=
    hbc (Iio_mem_nhds (lt_add_one (b t₀)))
  have hrep (t : ℝ) :
      (chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f : ℂ → ℂ) =ᵐ[volume]
        fun x => ∫ y : ℂ, K t x y * f y := by
    by_cases ht : 0 < t
    · simpa only [chartSourceFrozenOperatorTotal_pos A hA hApos ψ χ hψ hχ ht, K, if_pos ht] using
        chartSourceFrozenOperator_ae_eq_integral A hA hApos ψ χ hψ hχ t ht f
    · simpa only [chartSourceFrozenOperatorTotal, dif_neg ht, ContinuousLinearMap.zero_apply,
        K, if_neg ht, zero_mul, integral_zero] using (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ))
  apply continuousAt_planeL2_compact_kernel K
    (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f)
    f (tsupport ψ) (tsupport χ) ψ.hasCompactSupport χ.hasCompactSupport
    (measurable_chartSourceFrozenHeatKernel_posExtension A hA ψ χ)
    (fun t x y hy => by simp only [K,
      chartSourceFrozenHeatKernel_source_zero A ψ χ t x hy, Complex.ofReal_zero, ite_self])
    (fun t x y hx => by simp only [K,
      chartSourceFrozenHeatKernel_target_zero A ψ χ t hx y, Complex.ofReal_zero, ite_self])
    hrep (B := b t₀ + 1) (by positivity)
  · filter_upwards [Ioi_mem_nhds ht₀, he] with t ht hbt
    exact fun x y => (hk t ht x y).trans hbt.le
  · exact fun x y => (hk t₀ ht₀ x y).trans (le_add_of_nonneg_right zero_le_one)
  · intro x y
    have hreal := (continuousOn_chartSourceFrozenHeatKernel A hA ψ χ).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (t₀, x, y) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from
        ⟨ht₀, mem_univ _⟩))
    have hs : ContinuousAt (fun t : ℝ => chartSourceFrozenHeatKernel A ψ χ t x y) t₀ :=
      hreal.comp (f := fun t : ℝ => (t, x, y)) (x := t₀)
        (continuous_id.prodMk continuous_const).continuousAt
    have hcast : ContinuousAt (fun t : ℝ => (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ)) t₀ :=
      Complex.continuous_ofReal.continuousAt.comp
        (f := fun t : ℝ => chartSourceFrozenHeatKernel A ψ χ t x y) (x := t₀) hs
    apply hcast.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht₀] with t ht
    exact if_pos ht

theorem chartSourceFrozenOperatorTotal_aestronglyMeasurable
    (f : Lp ℂ 2 (volume : Measure ℂ)) (T : ℝ) :
    AEStronglyMeasurable (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f)
      (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f)
      (Ioo 0 T) := fun t ht =>
    (chartSourceFrozenOperatorTotal_continuousAt A hA hApos ψ χ hψ hχ f ht.1).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

end ArithCoh.Archimedean
