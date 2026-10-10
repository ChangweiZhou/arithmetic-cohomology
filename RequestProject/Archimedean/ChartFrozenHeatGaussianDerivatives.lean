module
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-! Literal derivatives of the normalized source-frozen plane Gaussian.
The formulas use the real Fréchet derivative and the two actual coordinate
directions; no heat equation or weighted-operator normalization is assumed. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

theorem chartFrozenHeatGaussian_hasDerivAt_time (a : ℝ) {t : ℝ}
    (ht : t ≠ 0) (z : ℂ) :
    HasDerivAt (fun s : ℝ => chartFrozenHeatGaussian a s z)
      (chartFrozenHeatGaussian a t z * (-1 / t + a * ‖z‖ ^ 2 / t ^ 2)) t := by
  have hi := (hasDerivAt_id t).inv ht
  have hp := hi.const_mul (a / Real.pi)
  have he := (((hi.const_mul a).neg).mul_const (‖z‖ ^ 2)).exp
  have hh := hp.mul he
  have hf : (fun s : ℝ => chartFrozenHeatGaussian a s z) =
      (fun s : ℝ => ((a / Real.pi) * s⁻¹) * Real.exp (-(a * s⁻¹) * ‖z‖ ^ 2)) := by
    funext s
    unfold chartFrozenHeatGaussian
    congr 1 <;> ring
  rw [hf]
  convert hh using 1
  unfold chartFrozenHeatGaussian
  dsimp only [Pi.inv_apply, Pi.neg_apply, id_eq]
  simp only [div_eq_mul_inv]
  field_simp [ht, Real.pi_ne_zero]

theorem chartFrozenHeatGaussian_hasFDerivAt (a t : ℝ) (x y : ℂ) :
    HasFDerivAt (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ))
      (Complex.ofRealCLM.comp
        ((-(2 * a / t) * chartFrozenHeatGaussian a t (x - y)) • innerSL ℝ (x - y))) x := by
  have hu := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have hg := (((hu.norm_sq).const_mul (-(a / t))).exp).const_mul (a / (Real.pi * t))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hg
  change HasFDerivAt (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) _ x at hc
  convert hc using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
    chartFrozenHeatGaussian, Complex.ofReal_mul, id_eq]
  push_cast
  ring

theorem chartFrozenHeatGaussian_fderiv_apply (a t : ℝ) (x y v : ℂ) :
    fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x v =
      ((-(2 * a / t) * chartFrozenHeatGaussian a t (x - y) *
        inner ℝ (x - y) v : ℝ) : ℂ) := by
  rw [(chartFrozenHeatGaussian_hasFDerivAt a t x y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]

theorem chartFrozenHeatGaussian_dbar (a t : ℝ) (x y : ℂ) :
    (fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x 1 +
      Complex.I * fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x Complex.I) / 2 =
      -((a / t : ℝ) : ℂ) * (x - y) * (chartFrozenHeatGaussian a t (x - y) : ℂ) := by
  have h1 : inner ℝ (x - y) (1 : ℂ) = (x - y).re := by simp [Complex.inner]
  have hi : inner ℝ (x - y) Complex.I = (x - y).im := by
    simp [Complex.inner, Complex.mul_re]
    ring
  rw [chartFrozenHeatGaussian_fderiv_apply, chartFrozenHeatGaussian_fderiv_apply, h1, hi]
  have hz : ((x - y).re : ℂ) + Complex.I * ((x - y).im : ℂ) = x - y := by
    simpa only [mul_comm Complex.I] using Complex.re_add_im (x - y)
  calc
    _ = -((a / t : ℝ) : ℂ) *
        (((x - y).re : ℂ) + Complex.I * ((x - y).im : ℂ)) *
          (chartFrozenHeatGaussian a t (x - y) : ℂ) := by
      push_cast
      ring
    _ = _ := by rw [hz]

theorem chartFrozenHeatGaussian_dpartial (a t : ℝ) (x y : ℂ) :
    (fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x 1 -
      Complex.I * fderiv ℝ (fun z : ℂ => (chartFrozenHeatGaussian a t (z - y) : ℂ)) x Complex.I) / 2 =
      -((a / t : ℝ) : ℂ) * star (x - y) * (chartFrozenHeatGaussian a t (x - y) : ℂ) := by
  have h1 : inner ℝ (x - y) (1 : ℂ) = (x - y).re := by simp [Complex.inner]
  have hi : inner ℝ (x - y) Complex.I = (x - y).im := by
    simp [Complex.inner, Complex.mul_re]
    ring
  rw [chartFrozenHeatGaussian_fderiv_apply, chartFrozenHeatGaussian_fderiv_apply, h1, hi]
  have hz : ((x - y).re : ℂ) - Complex.I * ((x - y).im : ℂ) = star (x - y) := by
    apply Complex.ext <;> simp <;> ring
  calc
    _ = -((a / t : ℝ) : ℂ) *
        (((x - y).re : ℂ) - Complex.I * ((x - y).im : ℂ)) *
          (chartFrozenHeatGaussian a t (x - y) : ℂ) := by
      push_cast
      ring
    _ = _ := by rw [hz]

end ArithCoh.Archimedean
