module

public import RequestProject.Archimedean.ChartCompactResidualSchur
public import RequestProject.Archimedean.ChartCompactKernelStrongContinuity
public import RequestProject.Archimedean.ChartHeatTimeConvolution

/-! The actual compact residual family is strongly continuous at every
positive time. Its source and target supports and local time majorants all
come from the genuine compact kernel and its derived Gaussian bound. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1)

def chartCompactResidualSchurFamily (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  if ht : 0 < t then chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht else 0

theorem chartCompactResidualSchurFamily_eq (t : ℝ) (ht : 0 < t) :
    chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t =
      chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht := dif_pos ht

theorem chartCompactResidualSchurFamily_ae_eq_integral (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t f : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y * f y := by
  by_cases ht : 0 < t
  · rw [chartCompactResidualSchurFamily_eq A H hA hH hApos hHpos θ χ hχ t ht]
    exact chartCompactResidualOperator_ae_eq_integral A H hA hH hApos hHpos θ χ hχ t ht f
  · simpa only [chartCompactResidualSchurFamily, dif_neg ht, ContinuousLinearMap.zero_apply,
      chartCompactResidualKernel, if_neg ht, zero_mul, integral_zero] using
      (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ))

theorem chartCompactResidualSchurFamily_continuousAt
    (f : Lp ℂ 2 (volume : Measure ℂ)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun t => chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t f) t₀ := by
  let C := chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ
  let c := chartCompactResidualGaussianRate A H hA hH hApos hHpos θ χ hχ
  have hC : 0 < C := chartCompactResidualSchurConstant_pos A H hA hH hApos hHpos θ χ hχ
  have hc : 0 < c := chartCompactResidualGaussianRate_pos A H hA hH hApos hHpos θ χ hχ
  let b : ℝ → ℝ := fun t => C * (1 + 1 / Real.sqrt t) * (c / (Real.pi * t))
  have hbn : 0 ≤ b t₀ := by dsimp [b]; positivity
  have hbc : ContinuousAt b t₀ := by
    dsimp only [b]
    exact (continuousAt_const.mul (continuousAt_const.add
      (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr ht₀).ne'))).mul
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero Real.pi_ne_zero ht₀.ne'))
  have hk (t : ℝ) (ht : 0 < t) (x y : ℂ) :
      ‖chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y‖ ≤ b t := by
    have he : Real.exp (-(c / t) * ‖x - y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hc.le ht.le)) (sq_nonneg _))
    calc
      _ ≤ C * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) :=
        chartCompactResidualKernel_gaussian_bound A H hA hH hApos hHpos θ χ hχ ht x y
      _ ≤ b t := by
        unfold chartFrozenHeatGaussian
        dsimp only [b]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (div_nonneg hc.le (mul_nonneg Real.pi_pos.le ht.le)) he)
          (mul_nonneg hC.le (by positivity))
  have he : ∀ᶠ t in 𝓝 t₀, b t < b t₀ + 1 :=
    hbc (Iio_mem_nhds (lt_add_one (b t₀)))
  apply continuousAt_planeL2_compact_kernel
    (chartCompactResidualKernel A H hA hH hApos hHpos θ χ)
    (fun t => chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t f)
    f (tsupport θ) (tsupport χ) θ.hasCompactSupport χ.hasCompactSupport
    (measurable_chartCompactResidualKernel A H hA hH hApos hHpos θ χ)
    (fun t x y hy => chartCompactResidualKernel_source_zero A H hA hH hApos hHpos θ χ t x hy)
    (fun t x y hx => chartCompactResidualKernel_target_zero A H hA hH hApos hHpos θ χ t hx y)
    (fun t => chartCompactResidualSchurFamily_ae_eq_integral A H hA hH hApos hHpos θ χ hχ t f)
    (B := b t₀ + 1) (by positivity)
  · filter_upwards [Ioi_mem_nhds ht₀, he] with t ht hbt
    exact fun x y => (hk t ht x y).trans hbt.le
  · exact fun x y => (hk t₀ ht₀ x y).trans (le_add_of_nonneg_right zero_le_one)
  · intro x y
    have hcK := (continuousOn_chartCompactResidualKernel A H hA hH hApos hHpos θ χ).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (t₀, x, y) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from
        ⟨ht₀, mem_univ _⟩))
    exact hcK.comp (f := fun t : ℝ => (t, x, y)) (x := t₀)
      (continuous_id.prodMk continuous_const).continuousAt

theorem chartCompactResidualSchurFamily_aestronglyMeasurable
    (f : Lp ℂ 2 (volume : Measure ℂ)) (T : ℝ) :
    AEStronglyMeasurable (fun t => chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t f)
      (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun t => chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t f)
      (Ioo 0 T) := fun t ht =>
    (chartCompactResidualSchurFamily_continuousAt A H hA hH hApos hHpos θ χ hχ f ht.1).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

theorem chartCompactResidualSchurFamily_integrableOn
    (f : Lp ℂ 2 (volume : Measure ℂ)) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => chartCompactResidualSchurFamily A H hA hH hApos hHpos θ χ hχ t f) (Ioo 0 T) := by
  have hp : IntegrableOn (fun t : ℝ => 1 + (Real.sqrt t)⁻¹) (Ioo 0 T) :=
    (integrable_const 1).add (integrableOn_chartHeatTime_inv_sqrt hT)
  apply ((hp.const_mul (chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ)).mul_const ‖f‖).mono'
    (chartCompactResidualSchurFamily_aestronglyMeasurable A H hA hH hApos hHpos θ χ hχ f T)
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => by
    rw [chartCompactResidualSchurFamily_eq A H hA hH hApos hHpos θ χ hχ t ht.1]
    simpa only [one_div] using
      ((chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht.1).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right
          (chartCompactResidualOperator_norm_le A H hA hH hApos hHpos θ χ hχ t ht.1) (norm_nonneg f)))

end ArithCoh.Archimedean
