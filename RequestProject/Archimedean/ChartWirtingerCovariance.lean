module

public import RequestProject.Archimedean.ChartForms
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Covariance of the literal chart Wirtinger differential

The coefficient is the previously defined `(D₁ + i Dᵢ)/2`. Precomposing
with a complex-differentiable coordinate map multiplies this coefficient by
the conjugate of its complex derivative. The corresponding equality of
actual continuous real-linear one-forms is ordinary pullback by the real
derivative. No transition law or bundle gluing is assumed here.

These statements concern the scalar differential and its `(0,1)` one-form.
They make no square-zero assertion about the scalar-current endomorphism.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

private theorem realLinear_apply_re_im (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
  calc
    A w = A (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg A hw
    _ = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
      rw [map_add, map_smul, map_smul]
      simp only [Complex.real_smul]

/-- The anti-holomorphic coefficient of a real-linear map transforms by the
conjugate factor under precomposition with complex multiplication. -/
theorem dbarCoefficient_comp_complex_smul (A : ℂ →L[ℝ] ℂ) (a : ℂ) :
    dbarCoefficient (A.comp (a • (1 : ℂ →L[ℝ] ℂ))) =
      dbarCoefficient A * star a := by
  have hconj : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hlinear : A a + Complex.I * A (a * Complex.I) =
      (A 1 + Complex.I * A Complex.I) * star a := by
    rw [realLinear_apply_re_im A a, realLinear_apply_re_im A (a * Complex.I), hconj]
    simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_neg]
    ring_nf; simp [Complex.I_sq]; ring
  simp only [dbarCoefficient_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  rw [hlinear, mul_assoc]

/-- The genuine Wirtinger chain rule, with the conjugate coordinate factor
derived from the actual real derivative and the fixed coefficient convention. -/
theorem localDbar_comp_of_hasDerivAt {f g : ℂ → ℂ} {z a : ℂ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : HasDerivAt g a z) :
    localDbar (f ∘ g) z = localDbar f (g z) * star a := by
  unfold localDbar
  rw [(hf.hasFDerivAt.comp z hg.complexToReal_fderiv).fderiv]
  exact dbarCoefficient_comp_complex_smul (fderiv ℝ f (g z)) a

/-- Pullback of the actual anti-holomorphic coordinate one-form under a
complex-linear tangent map. -/
theorem form01_comp_complex_smul (b a : ℂ) :
    (form01 b).comp (a • (1 : ℂ →L[ℝ] ℂ)) = form01 (b * star a) := by
  ext1 v
  change b * star (a * v) = (b * star a) * star v
  rw [star_mul]
  ring

/-- The literal `(0,1)` differential obeys pullback by the actual real
derivative of a complex-differentiable change of coordinates. -/
theorem localDbarForm_comp_of_hasDerivAt {f g : ℂ → ℂ} {z a : ℂ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : HasDerivAt g a z) :
    localDbarForm (f ∘ g) z =
      (localDbarForm f (g z)).comp (fderiv ℝ g z) := by
  unfold localDbarForm
  rw [localDbar_comp_of_hasDerivAt hf hg, hg.complexToReal_fderiv.fderiv]
  exact (form01_comp_complex_smul (localDbar f (g z)) a).symm

end ArithCoh.Archimedean
