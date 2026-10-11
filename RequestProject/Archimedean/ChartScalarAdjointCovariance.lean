module

public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
public import RequestProject.Archimedean.ChartWeightedAdjointEnergy

/-!
# The actual scalar formal adjoint has the area Jacobian covariance

The conjugate of the already proved complementary one-form calculation gives
the partial derivative of a genuine pulled-back (0,1)-coefficient. The area
Jacobian cancels its exact norm-square factor. This is a differential identity;
the global smooth scalar and Hilbert-adjoint domain still need construction.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

/-- Conjugation exchanges the literal Wirtinger operators, with both factors
one half retained. -/
theorem localDpartial_eq_star_localDbar_star {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    localDpartial f z = star (localDbar (fun w => star (f w)) z) := by
  have hd (v : ℂ) : fderiv ℝ (fun w => star (f w)) z v = star (fderiv ℝ f z v) := by
    change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f) z v = _
    rw [(Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
    rfl
  simp only [localDpartial, localDbar, dbarCoefficient_apply, hd]
  simp [sub_eq_add_neg]

/-- The derivative of the pulled-back anti-holomorphic coefficient is a
literal two-form density and transforms by the positive area Jacobian. -/
theorem localDpartial_comp_mul_conj_deriv_of_analyticAt {t T : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℝ t (T z)) (hT : AnalyticAt ℂ T z) :
    localDpartial (fun w => t (T w) * star (deriv T w)) z =
      (Complex.normSq (deriv T z) : ℂ) * localDpartial t (T z) := by
  let q := fun w => t (T w) * star (deriv T w)
  have htstar : DifferentiableAt ℝ (fun w => star (t w)) (T z) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (T z) ht.hasFDerivAt).differentiableAt
  have hq : DifferentiableAt ℝ q z :=
    ((ht.hasFDerivAt.comp z hT.differentiableAt.hasDerivAt.complexToReal_fderiv).differentiableAt).mul
      ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
        hT.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv).differentiableAt)
  have hconj : (fun w => star (q w)) = (fun w => star (t (T w)) * deriv T w) := by
    funext w
    simp only [q, star_mul, star_star]
    ring
  change localDpartial q z = _
  rw [localDpartial_eq_star_localDbar_star hq, hconj,
    localDbar_comp_mul_deriv_of_analyticAt htstar hT]
  rw [localDpartial_eq_star_localDbar_star ht]
  simp only [star_mul, star_star]
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

end ArithCoh.Archimedean
