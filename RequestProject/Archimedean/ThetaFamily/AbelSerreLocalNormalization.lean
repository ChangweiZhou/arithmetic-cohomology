module

public import RequestProject.Archimedean.ChartForms
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Two literal normalization identities for the pending global integral
comparison. The Dolbeault wedge equals the full real differential wedge, and
exp(2πi f) has normalized logarithmic differential df. No global integral
lattice image or surjectivity is asserted here. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.ThetaFamily

/-- The existing factor 2i cancels the Wirtinger factor 1/2 exactly, leaving
the original real differential wedged with the complementary one-form. -/
theorem abelLocalDbar_wedge_eq_differential_wedge (f : ℂ → ℂ) (z t : ℂ) :
    orientedCoefficient (wedgeOne (localDbarForm f z) (form10 t)) =
      orientedCoefficient (wedgeOne (fderiv ℝ f z) (form10 t)) := by
  rw [localDbarForm, complementary_wedge_coefficient]
  simp only [localDbar, dbarCoefficient_apply, orientedCoefficient, wedgeOne_apply,
    form10, ContinuousLinearMap.smul_apply, smul_eq_mul, dz_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- With the integral exponential convention, the normalized logarithmic
real differential is literally the original real differential. -/
theorem abelNormalizedExponential_fderiv (f : ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    (((2 : ℂ) * Real.pi * Complex.I) *
      Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * f z))⁻¹ •
      fderiv ℝ (fun w => Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * f w)) z =
        fderiv ℝ f z := by
  let a : ℂ := (2 : ℂ) * Real.pi * Complex.I
  have ha : a ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h := (hf.hasFDerivAt.const_mul a).cexp
  rw [h.fderiv]
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (a * Complex.exp (a * f z))⁻¹ *
    (Complex.exp (a * f z) * (a * (fderiv ℝ f z) v)) = (fderiv ℝ f z) v
  field_simp [ha, Complex.exp_ne_zero]
  <;> ring

end ArithCoh.Archimedean.ThetaFamily
