module

public import RequestProject.Archimedean.ChartWirtingerCovariance
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Covariance of the literal complementary chart differential

For an analytic coordinate map `T`, the coefficient of the pullback of `t dz`
is `t (T z) * deriv T z`. Its Wirtinger differential has coefficient
`localDbar t (T z) * star (deriv T z) * deriv T z`. The derivative factor
has zero anti-holomorphic derivative because `AnalyticAt.deriv` applies.

The final identity is equality of actual continuous alternating real two-forms,
pulled back by the actual real derivative. The existing order `dbarz ∧ dz`
and its positively oriented coefficient `2i` are retained. No support,
topological continuity of pullback, global current, or bundle claim is made.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

/-- A genuine complex derivative has zero anti-holomorphic coefficient. -/
theorem localDbar_of_hasDerivAt {f : ℂ → ℂ} {z a : ℂ}
    (hf : HasDerivAt f a z) : localDbar f z = 0 := by
  have hI : Complex.I * (a * Complex.I) = -a := by
    calc
      Complex.I * (a * Complex.I) = a * (Complex.I * Complex.I) := by ring
      _ = -a := by simp only [Complex.I_mul_I, mul_neg, mul_one]
  unfold localDbar
  rw [hf.complexToReal_fderiv.fderiv]
  simp only [dbarCoefficient_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one, hI, add_neg_cancel, mul_zero]

/-- The Wirtinger product rule follows from the real Frechet product rule and
the complex linearity of the coefficient map. -/
theorem localDbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    localDbar (fun w => f w * g w) z =
      localDbar f z * g z + f z * localDbar g z := by
  unfold localDbar
  rw [fderiv_fun_mul hf hg]
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- A complex-differentiable second factor contributes no Wirtinger term. -/
theorem localDbar_mul_of_hasDerivAt {f g : ℂ → ℂ} {z a : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : HasDerivAt g a z) :
    localDbar (fun w => f w * g w) z = localDbar f z * g z := by
  rw [localDbar_mul hf hg.complexToReal_fderiv.differentiableAt,
    localDbar_of_hasDerivAt hg, mul_zero, add_zero]

/-- Literal pullback of the complementary coordinate one-form by complex
multiplication. -/
theorem form10_comp_complex_smul (t a : ℂ) :
    (form10 t).comp (a • (1 : ℂ →L[ℝ] ℂ)) = form10 (t * a) := by
  ext1 v
  change t * (a * v) = (t * a) * v
  ring

/-- Weighted composition is exactly the complementary coefficient law.
Analyticity supplies a complex derivative of the derivative factor itself. -/
theorem localDbar_comp_mul_deriv_of_analyticAt {t T : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℝ t (T z)) (hT : AnalyticAt ℂ T z) :
    localDbar (fun w => t (T w) * deriv T w) z =
      localDbar t (T z) * star (deriv T z) * deriv T z := by
  have hcoord : HasDerivAt T (deriv T z) z := hT.differentiableAt.hasDerivAt
  have hfactor : HasDerivAt (deriv T) (deriv (deriv T) z) z :=
    hT.deriv.differentiableAt.hasDerivAt
  have hcomp : DifferentiableAt ℝ (t ∘ T) z :=
    (ht.hasFDerivAt.comp z hcoord.complexToReal_fderiv).differentiableAt
  change localDbar (fun w => (t ∘ T) w * deriv T w) z = _
  rw [localDbar_mul_of_hasDerivAt hcomp hfactor,
    localDbar_comp_of_hasDerivAt ht hcoord]

/-- The complementary differential is the literal pullback of its target
two-form by the real derivative, in the retained `dbarz ∧ dz` order. -/
theorem localDbarComplementary_comp_mul_deriv_of_analyticAt
    {t T : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℝ t (T z)) (hT : AnalyticAt ℂ T z) :
    localDbarComplementary (fun w => t (T w) * deriv T w) z =
      (localDbarComplementary t (T z)).compContinuousLinearMap (fderiv ℝ T z) := by
  have hcoord : HasDerivAt T (deriv T z) z := hT.differentiableAt.hasDerivAt
  unfold localDbarComplementary
  rw [localDbar_comp_mul_deriv_of_analyticAt ht hT, hcoord.complexToReal_fderiv.fderiv]
  ext v
  change
    (localDbar t (T z) * star (deriv T z) * deriv T z) * star (v 0) * v 1 -
      (localDbar t (T z) * star (deriv T z) * deriv T z) * star (v 1) * v 0 =
    localDbar t (T z) * star (deriv T z * v 0) * (deriv T z * v 1) -
      localDbar t (T z) * star (deriv T z * v 1) * (deriv T z * v 0)
  simp only [star_mul]
  ring

end ArithCoh.Archimedean
