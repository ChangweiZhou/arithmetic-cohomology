module

public import RequestProject.Archimedean.ChartFrozenHeatGaussianDerivatives
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

/-! The literal frozen Gaussian solves the constant-coefficient complex heat
equation. Both Wirtinger operators below are actual real Fréchet derivatives. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

def chartPlaneDbar (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (fderiv ℝ f x 1 + Complex.I * fderiv ℝ f x Complex.I) / 2

def chartPlaneDpartial (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (fderiv ℝ f x 1 - Complex.I * fderiv ℝ f x Complex.I) / 2

theorem chartPlaneDpartial_mul {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    chartPlaneDpartial (fun z => f z * g z) x =
      f x * chartPlaneDpartial g x + g x * chartPlaneDpartial f x := by
  unfold chartPlaneDpartial
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem chartPlaneDpartial_affine (c x y : ℂ) :
    chartPlaneDpartial (fun z : ℂ => c * (z - y)) x = c := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_mul c
  simp only [id_eq] at h
  unfold chartPlaneDpartial
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_one]
  rw [show Complex.I * (c * Complex.I) = -c by
    calc
      Complex.I * (c * Complex.I) = c * (Complex.I * Complex.I) := by ring
      _ = -c := by simp]
  ring

theorem chartFrozenHeatGaussian_mixed (a t : ℝ) (x y : ℂ) :
    chartPlaneDpartial (fun z => chartPlaneDbar
      (fun w : ℂ => (chartFrozenHeatGaussian a t (w - y) : ℂ)) z) x =
      (((a / t) ^ 2 * ‖x - y‖ ^ 2 - a / t : ℝ) : ℂ) *
        (chartFrozenHeatGaussian a t (x - y) : ℂ) := by
  have hbar : (fun z => chartPlaneDbar
      (fun w : ℂ => (chartFrozenHeatGaussian a t (w - y) : ℂ)) z) =
      (fun z => -((a / t : ℝ) : ℂ) * (z - y) *
        (chartFrozenHeatGaussian a t (z - y) : ℂ)) := by
    funext z
    exact chartFrozenHeatGaussian_dbar a t z y
  rw [hbar]
  have hf := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_mul (-((a / t : ℝ) : ℂ))
  simp only [id_eq] at hf
  have hg := chartFrozenHeatGaussian_hasFDerivAt a t x y
  rw [chartPlaneDpartial_mul hf.differentiableAt hg.differentiableAt,
    chartPlaneDpartial_affine]
  change _ * ((fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x 1 -
    Complex.I * fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x Complex.I) / 2) + _ = _
  rw [chartFrozenHeatGaussian_dpartial]
  have hz : (x - y) * star (x - y) = ((‖x - y‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.normSq_eq_norm_sq] using Complex.mul_conj (x - y)
  push_cast at hz
  push_cast
  linear_combination (((a : ℂ) / (t : ℂ)) ^ 2 *
    (chartFrozenHeatGaussian a t (x - y) : ℂ)) * hz

theorem chartFrozenHeatGaussian_heat (a : ℝ) (ha : a ≠ 0) {t : ℝ}
    (ht : t ≠ 0) (x y : ℂ) :
    HasDerivAt (fun s : ℝ => (chartFrozenHeatGaussian a s (x - y) : ℂ))
      (((a⁻¹ : ℝ) : ℂ) * chartPlaneDpartial (fun z => chartPlaneDbar
        (fun w : ℂ => (chartFrozenHeatGaussian a t (w - y) : ℂ)) z) x) t := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (chartFrozenHeatGaussian_hasDerivAt_time a ht (x - y))
  rw [chartFrozenHeatGaussian_mixed]
  convert h using 1
  simp only [Complex.ofRealCLM_apply]
  push_cast
  field_simp [ha, ht]
  <;> ring

end ArithCoh.Archimedean
