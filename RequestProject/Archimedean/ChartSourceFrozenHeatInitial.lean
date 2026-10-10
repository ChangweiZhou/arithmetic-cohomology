module

public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The source-frozen normalized Gaussian is an actual approximate identity
after its planar rescaling. The coefficient is allowed to be merely measurable
away from the target point, so chartwise positive bounded extensions apply. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Archimedean

theorem tendsto_chartSourceFrozenHeat_rescaled
    {A : ℂ → ℝ} {f : ℂ → ℂ} {α β M : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M)
    (hAlo : ∀ z, α ≤ A z) (hAhi : ∀ z, A z ≤ β)
    (hfbound : ∀ z, ‖f z‖ ≤ M) (hAmeas : Measurable A) (hfmeas : Measurable f)
    {x : ℂ} (hAx : ContinuousAt A x) (hfx : ContinuousAt f x) :
    Tendsto (fun ε : ℝ => ∫ z : ℂ,
      (chartFrozenHeatGaussian (A (x + ε • z)) 1 z : ℂ) * f (x + ε • z))
      (𝓝 0) (𝓝 (f x)) := by
  let F : ℝ → ℂ → ℂ := fun ε z =>
    (chartFrozenHeatGaussian (A (x + ε • z)) 1 z : ℂ) * f (x + ε • z)
  let B : ℂ → ℝ := fun z => ((β / α) * M) * chartFrozenHeatGaussian α 1 z
  have hβ : 0 < β := (hα.trans_le (hAlo x)).trans_le (hAhi x)
  have hmeas (ε : ℝ) : AEStronglyMeasurable (F ε) := by
    have ha := hAmeas.comp (show Measurable (fun z : ℂ => x + ε • z) by fun_prop)
    have hf := hfmeas.comp (show Measurable (fun z : ℂ => x + ε • z) by fun_prop)
    apply Measurable.aestronglyMeasurable
    dsimp only [F]
    unfold chartFrozenHeatGaussian
    fun_prop
  have hbound (ε : ℝ) (z : ℂ) : ‖F ε z‖ ≤ B z := by
    have hpos := chartFrozenHeatGaussian_nonneg
      (hα.trans_le (hAlo (x + ε • z))) (show (0 : ℝ) < 1 by norm_num) z
    have hgauss := chartFrozenHeatGaussian_mono_bound hα
      (show (0 : ℝ) < 1 by norm_num) (hAlo (x + ε • z)) (hAhi (x + ε • z)) z
    dsimp only [F, B]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc
      _ ≤ ((β / α) * chartFrozenHeatGaussian α 1 z) * M :=
        mul_le_mul hgauss (hfbound _) (norm_nonneg _)
          (mul_nonneg (div_nonneg hβ.le hα.le)
            (chartFrozenHeatGaussian_nonneg hα (show (0 : ℝ) < 1 by norm_num) z))
      _ = _ := by ring
  have hB : Integrable B :=
    (integrable_chartFrozenHeatGaussian hα (show (0 : ℝ) < 1 by norm_num)).const_mul _
  have hlim (z : ℂ) : Tendsto (fun ε => F ε z) (𝓝 0)
      (𝓝 ((chartFrozenHeatGaussian (A x) 1 z : ℂ) * f x)) := by
    have hz : Tendsto (fun ε : ℝ => x + ε • z) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun ε : ℝ => x + ε • z) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    have ha := hAx.tendsto.comp hz
    have hf := hfx.tendsto.comp hz
    have hg : Continuous (fun a : ℝ => (chartFrozenHeatGaussian a 1 z : ℂ)) := by
      unfold chartFrozenHeatGaussian
      fun_prop
    exact ((hg.tendsto (A x)).comp ha).mul hf
  have h := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hmeas)
    (Eventually.of_forall (fun ε => ae_of_all _ (hbound ε))) hB
    (ae_of_all _ hlim)
  have hint : (∫ z : ℂ, (chartFrozenHeatGaussian (A x) 1 z : ℂ) * f x) = f x := by
    rw [integral_mul_const, integral_complex_ofReal,
      integral_chartFrozenHeatGaussian (hα.trans_le (hAlo x)) (show (0 : ℝ) < 1 by norm_num)]
    simp
  rw [hint] at h
  exact h

end ArithCoh.Archimedean
