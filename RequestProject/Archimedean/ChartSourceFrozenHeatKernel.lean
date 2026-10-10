module

public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability

/-! The literal normalized plane Gaussian and its source-frozen cutoff
kernel. Normalization follows from the proved planar Gaussian integral. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartFrozenHeatGaussian (a t : ℝ) (z : ℂ) : ℝ :=
  (a / (Real.pi * t)) * Real.exp (-(a / t) * ‖z‖ ^ 2)

@[simp] theorem chartFrozenHeatGaussian_zero_time (a : ℝ) (z : ℂ) :
    chartFrozenHeatGaussian a 0 z = 0 := by
  simp [chartFrozenHeatGaussian]

theorem chartFrozenHeatGaussian_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (z : ℂ) :
    0 ≤ chartFrozenHeatGaussian a t z := by
  unfold chartFrozenHeatGaussian
  positivity

theorem integrable_chartFrozenHeatGaussian {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Integrable (chartFrozenHeatGaussian a t) :=
  (integrable_chartHeatGaussian_plane (div_pos ha ht)).const_mul (a / (Real.pi * t))

theorem integral_chartFrozenHeatGaussian {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ z : ℂ, chartFrozenHeatGaussian a t z) = 1 := by
  unfold chartFrozenHeatGaussian
  rw [integral_const_mul, integral_chartHeatGaussian_plane (div_pos ha ht)]
  field_simp [ha.ne', ht.ne', Real.pi_ne_zero] <;> ring

theorem chartFrozenHeatGaussian_mono_bound {α a β t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hlo : α ≤ a) (hhi : a ≤ β) (z : ℂ) :
    chartFrozenHeatGaussian a t z ≤ (β / α) * chartFrozenHeatGaussian α t z := by
  have ha : 0 < a := hα.trans_le hlo
  have hβ : 0 < β := ha.trans_le hhi
  have hexp : Real.exp (-(a / t) * ‖z‖ ^ 2) ≤
      Real.exp (-(α / t) * ‖z‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (div_le_div_of_nonneg_right hlo ht.le)) (sq_nonneg _)
  calc
    _ ≤ (β / (Real.pi * t)) * Real.exp (-(α / t) * ‖z‖ ^ 2) := by
      apply mul_le_mul
        (div_le_div_of_nonneg_right hhi (mul_pos Real.pi_pos ht).le) hexp
        (Real.exp_nonneg _)
      exact div_nonneg hβ.le (mul_pos Real.pi_pos ht).le
    _ = _ := by
      unfold chartFrozenHeatGaussian
      field_simp [hα.ne', ht.ne', Real.pi_ne_zero] <;> ring

def chartSourceFrozenHeatKernel {Ω : Opens ℂ} (a : ℂ → ℝ)
    (ψ χ : 𝓓(Ω, ℝ)) (t : ℝ) (x y : ℂ) : ℝ :=
  (ψ x * χ y) * chartFrozenHeatGaussian (a y) t (x - y)

@[simp] theorem chartSourceFrozenHeatKernel_zero_time {Ω : Opens ℂ}
    (a : ℂ → ℝ) (ψ χ : 𝓓(Ω, ℝ)) (x y : ℂ) :
    chartSourceFrozenHeatKernel a ψ χ 0 x y = 0 := by
  simp [chartSourceFrozenHeatKernel]

theorem chartSourceFrozenHeatKernel_target_zero {Ω : Opens ℂ}
    (a : ℂ → ℝ) (ψ χ : 𝓓(Ω, ℝ)) (t : ℝ) {x : ℂ}
    (hx : x ∉ tsupport ψ) (y : ℂ) :
    chartSourceFrozenHeatKernel a ψ χ t x y = 0 := by
  simp only [chartSourceFrozenHeatKernel, image_eq_zero_of_notMem_tsupport hx, zero_mul]

theorem chartSourceFrozenHeatKernel_source_zero {Ω : Opens ℂ}
    (a : ℂ → ℝ) (ψ χ : 𝓓(Ω, ℝ)) (t : ℝ) (x : ℂ) {y : ℂ}
    (hy : y ∉ tsupport χ) : chartSourceFrozenHeatKernel a ψ χ t x y = 0 := by
  simp only [chartSourceFrozenHeatKernel, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul]

end ArithCoh.Archimedean
