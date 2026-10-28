module

public import RequestProject.Archimedean.ChartLogNormIntegrability
public import RequestProject.Archimedean.ChartWeightedAdjointEnergy
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Actual derivatives of the logarithmic norm away from its pole

The derivative is computed from one half the logarithm of the squared norm.
The real coordinate coefficients and the Wirtinger factor remain explicit.
No weak identity is inferred merely from these off-pole pointwise formulas.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace ArithCoh.Archimedean

/-- The actual real Fréchet derivative at a nonzero point. -/
theorem chartLogNorm_hasFDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt chartLogNorm
      (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z)) z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hlog := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.log hn
  have hreal : HasFDerivAt (fun w : ℂ => Real.log ‖w‖)
      ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z) z := by
    convert hlog.const_mul (2 : ℝ)⁻¹ using 1
    · funext w
      rw [Real.log_pow]
      ring
    · ext w
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  exact Complex.ofRealCLM.hasFDerivAt.comp z hreal

theorem chartLogNorm_fderiv_one {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ chartLogNorm z 1 = ((z⁻¹).re : ℂ) := by
  rw [(chartLogNorm_hasFDerivAt hz).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    Complex.inner, one_mul, Complex.conj_re, Complex.inv_re]
  congr 1
  rw [Complex.normSq_eq_norm_sq]
  ring

theorem chartLogNorm_fderiv_I {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ chartLogNorm z I = -((z⁻¹).im : ℂ) := by
  rw [(chartLogNorm_hasFDerivAt hz).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    Complex.inner, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.conj_im, zero_mul, one_mul, zero_sub, neg_neg, Complex.inv_im,
    ← Complex.ofReal_neg]
  congr 1
  rw [Complex.normSq_eq_norm_sq]
  ring

/-- The exact one-half coefficient of the literal Cauchy pole. -/
theorem chartLogNorm_localDpartial {z : ℂ} (hz : z ≠ 0) :
    localDpartial chartLogNorm z = (2 : ℂ)⁻¹ * z⁻¹ := by
  unfold localDpartial
  rw [chartLogNorm_fderiv_one hz, chartLogNorm_fderiv_I hz]
  congr 1
  calc
    ((z⁻¹).re : ℂ) - I * (-((z⁻¹).im : ℂ)) =
        ((z⁻¹).re : ℂ) + ((z⁻¹).im : ℂ) * I := by ring
    _ = z⁻¹ := Complex.re_add_im _

/-- A horizontal slice avoids the pole if its transverse coordinate is nonzero. -/
theorem chartLogNorm_hasDerivAt_horizontal (x y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ => chartLogNorm ((t : ℂ) + y * I))
      ((((x : ℂ) + y * I)⁻¹).re : ℂ) x := by
  have hz : (x : ℂ) + y * I ≠ 0 := by
    intro h
    exact hy (by simpa using congrArg Complex.im h)
  have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + y * I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have h := (chartLogNorm_hasFDerivAt hz).comp_hasDerivAt x hline
  change HasDerivAt (fun t : ℝ => chartLogNorm ((t : ℂ) + y * I)) _ x at h
  rw [← (chartLogNorm_hasFDerivAt hz).fderiv, chartLogNorm_fderiv_one hz] at h
  exact h

/-- The vertical counterpart, including the sign in the imaginary reciprocal. -/
theorem chartLogNorm_hasDerivAt_vertical (x y : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => chartLogNorm ((x : ℂ) + t * I))
      (-((((x : ℂ) + y * I)⁻¹).im : ℂ)) y := by
  have hz : (x : ℂ) + y * I ≠ 0 := by
    intro h
    exact hx (by simpa using congrArg Complex.re h)
  have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have h := (chartLogNorm_hasFDerivAt hz).comp_hasDerivAt y hline
  change HasDerivAt (fun t : ℝ => chartLogNorm ((x : ℂ) + t * I)) _ y at h
  rw [← (chartLogNorm_hasFDerivAt hz).fderiv, chartLogNorm_fderiv_I hz] at h
  exact h

end ArithCoh.Archimedean
