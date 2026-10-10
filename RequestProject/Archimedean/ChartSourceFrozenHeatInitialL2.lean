module

public import RequestProject.Archimedean.ChartSourceFrozenHeatInitialScaling
public import Mathlib.MeasureTheory.Integral.Prod

/-! The literal source-frozen Gaussian converges in the compactly supported
plane L2 norm. Its uniform domination follows from the positive coefficient
bounds and Gaussian normalization, rather than an assumed operator limit. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem norm_integral_chartSourceFrozenHeat_le
    {A : ℂ → ℝ} {f : ℂ → ℂ} {α β M t : ℝ}
    (hα : 0 < α) (_hM : 0 ≤ M) (ht : 0 < t)
    (hAlo : ∀ z, α ≤ A z) (hAhi : ∀ z, A z ≤ β)
    (hfbound : ∀ z, ‖f z‖ ≤ M) (x : ℂ) :
    ‖∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * f y‖ ≤
      (β / α) * M := by
  have hβ : 0 < β := (hα.trans_le (hAlo x)).trans_le (hAhi x)
  have hε : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [← Real.sq_sqrt ht.le, integral_chartSourceFrozenHeat_rescale A f x hε]
  let B : ℂ → ℝ := fun z => ((β / α) * M) * chartFrozenHeatGaussian α 1 z
  have hB : Integrable B :=
    (integrable_chartFrozenHeatGaussian hα (show (0 : ℝ) < 1 by norm_num)).const_mul _
  have hn := norm_integral_le_of_norm_le hB (ae_of_all _ (fun z => show
      ‖(chartFrozenHeatGaussian (A (x + Real.sqrt t • z)) 1 z : ℂ) *
        f (x + Real.sqrt t • z)‖ ≤ B z from by
    have hp := chartFrozenHeatGaussian_nonneg
      (hα.trans_le (hAlo (x + Real.sqrt t • z))) (show (0 : ℝ) < 1 by norm_num) z
    have hg := chartFrozenHeatGaussian_mono_bound hα
      (show (0 : ℝ) < 1 by norm_num) (hAlo (x + Real.sqrt t • z))
      (hAhi (x + Real.sqrt t • z)) z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    calc
      _ ≤ ((β / α) * chartFrozenHeatGaussian α 1 z) * M :=
        mul_le_mul hg (hfbound _) (norm_nonneg _)
          (mul_nonneg (div_nonneg hβ.le hα.le)
            (chartFrozenHeatGaussian_nonneg hα (by norm_num) z))
      _ = B z := by dsimp only [B]; ring))
  simpa only [B, integral_const_mul, integral_chartFrozenHeatGaussian hα
    (show (0 : ℝ) < 1 by norm_num), mul_one] using hn

theorem stronglyMeasurable_chartSourceFrozenHeat_integral
    {A : ℂ → ℝ} {f : ℂ → ℂ} (hA : Measurable A) (hf : Measurable f) (t : ℝ) :
    StronglyMeasurable (fun x : ℂ => ∫ y : ℂ,
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * f y) := by
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  have ha : Measurable (fun p : ℂ × ℂ => A p.2) := hA.comp measurable_snd
  have hg : Measurable (fun p : ℂ × ℂ => f p.2) := hf.comp measurable_snd
  unfold Function.uncurry chartFrozenHeatGaussian
  fun_prop

theorem tendsto_chartSourceFrozenHeat_initial_L2
    {Ω : Opens ℂ} (ψ : 𝓓(Ω, ℂ))
    {A : ℂ → ℝ} {f : ℂ → ℂ} {α β M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (hAlo : ∀ z, α ≤ A z) (hAhi : ∀ z, A z ≤ β)
    (hfbound : ∀ z, ‖f z‖ ≤ M) (hAmeas : Measurable A) (hfmeas : Measurable f)
    (hAx : ∀ x ∈ tsupport ψ, ContinuousAt A x)
    (hfx : ∀ x ∈ tsupport ψ, ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ x : ℂ,
      ‖ψ x * ((∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * f y)
        - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := (β / α) * M + M
  let W : ℂ → ℝ := fun x => ‖ψ x‖ ^ 2 * K ^ 2
  let F : ℝ → ℂ → ℝ := fun t x =>
    ‖ψ x * ((∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * f y)
      - f x)‖ ^ 2
  have hWc : Continuous W :=
    (ψ.contDiff.continuous.norm.pow 2).mul continuous_const
  have hWs : HasCompactSupport W := by
    apply ψ.hasCompactSupport.mono
    intro x hx
    change W x ≠ 0 at hx
    change ψ x ≠ 0
    intro hz
    apply hx
    simp only [W, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hWi : Integrable W := hWc.integrable_of_hasCompactSupport hWs
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) := by
    have hi := stronglyMeasurable_chartSourceFrozenHeat_integral hAmeas hfmeas t
    exact ((ψ.contDiff.continuous.stronglyMeasurable.mul
      (hi.sub hfmeas.stronglyMeasurable)).norm.pow 2).aestronglyMeasurable
  have hbound (t : ℝ) (ht : 0 < t) (x : ℂ) : ‖F t x‖ ≤ W x := by
    have hn := (norm_sub_le (∫ y : ℂ,
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * f y) (f x)).trans
        (add_le_add (norm_integral_chartSourceFrozenHeat_le hα hM ht hAlo hAhi hfbound x)
          (hfbound x))
    dsimp only [F, W]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _)
  have hlim (x : ℂ) : Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 0) := by
    by_cases hx : x ∈ tsupport ψ
    · have hi := tendsto_chartSourceFrozenHeat_initial_time hα hM hAlo hAhi hfbound
        hAmeas hfmeas (hAx x hx) (hfx x hx)
      have hp : Tendsto (fun _ : ℝ => ψ x) (𝓝[>] 0) (𝓝 (ψ x)) := tendsto_const_nhds
      have hf0 : Tendsto (fun _ : ℝ => f x) (𝓝[>] 0) (𝓝 (f x)) := tendsto_const_nhds
      simpa only [F, sub_self, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((hp.mul (hi.sub hf0)).norm.pow 2)
    · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simpa only [F, hz, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hd := tendsto_integral_filter_of_dominated_convergence W
    (Eventually.of_forall hmeas)
    (htpos.mono (fun t ht => ae_of_all _ (hbound t ht))) hWi
    (ae_of_all _ hlim)
  simpa only [F, integral_zero] using hd

end ArithCoh.Archimedean
