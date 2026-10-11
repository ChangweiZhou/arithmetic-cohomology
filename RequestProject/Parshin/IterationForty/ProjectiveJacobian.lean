import RequestProject.Parshin.IterationForty.CollisionClassification
import RequestProject.Parshin.IterationForty.ArchimedeanScaling
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Actual homogeneous plane polynomial and formal partial derivatives. The
Jacobian criterion is pointwise; a smooth proper scheme and genus/Hodge basis
are not constructed here. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationForty
variable {k : Type*} [Field k]

def picardPlane (a b c : k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4 -
    MvPolynomial.C a * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 3 -
    MvPolynomial.C c * MvPolynomial.X 2 ^ 4

lemma picard_plane_eval (a b c x y z : k) :
    MvPolynomial.eval ![x,y,z] (picardPlane a b c) =
      y ^ 3 * z - x ^ 4 - a * x ^ 2 * z ^ 2 - b * x * z ^ 3 - c * z ^ 4 := by
  simp [picardPlane]

lemma picard_plane_partial_zero (a b c x y z : k) :
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 (picardPlane a b c)) =
      -4 * x ^ 3 - 2 * a * x * z ^ 2 - b * z ^ 3 := by
  simp [picardPlane, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X]
  ring

lemma picard_plane_partial_one (a b c x y z : k) :
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 (picardPlane a b c)) =
      3 * y ^ 2 * z := by
  simp [picardPlane, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X]
  ring

lemma picard_plane_partial_two (a b c x y z : k) :
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 (picardPlane a b c)) =
      y ^ 3 - 2 * a * x ^ 2 * z - 3 * b * x * z ^ 2 - 4 * c * z ^ 3 := by
  simp [picardPlane, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X]
  ring

/-- No nonzero homogeneous point on the actual plane equation annihilates all
three actual formal partial derivatives, including the point at infinity. -/
theorem picard_projective_jacobian {a b c : k} (h3 : (3 : k) ≠ 0)
    (hDisc : (quartic a b c).discr ≠ 0) (x y z : k)
    (hPoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hEq : MvPolynomial.eval ![x,y,z] (picardPlane a b c) = 0) :
    ¬(MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 (picardPlane a b c)) = 0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 (picardPlane a b c)) = 0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 (picardPlane a b c)) = 0) := by
  rintro ⟨hx,hy,hzder⟩
  rw [picard_plane_eval] at hEq
  rw [picard_plane_partial_zero] at hx
  rw [picard_plane_partial_one] at hy
  rw [picard_plane_partial_two] at hzder
  by_cases hz : z = 0
  · subst z
    have hx0 : x = 0 := by
      have he : x ^ 4 = 0 := by simpa using hEq
      exact (pow_eq_zero_iff (by decide)).mp he
    subst x
    have hyne : y ≠ 0 := by simpa using hPoint
    have he : y ^ 3 = 0 := by simpa using hzder
    exact pow_ne_zero 3 hyne he
  · have hy0 : y = 0 := (pow_eq_zero_iff (by decide)).mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hz)).resolve_left h3)
    rw [hy0] at hEq
    have hroot : (quartic a b c).IsRoot (x / z) := by
      simp only [Polynomial.IsRoot, quartic, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hz]
      linear_combination -hEq
    have hdroot : (quartic a b c).derivative.IsRoot (x / z) := by
      simp [Polynomial.IsRoot, quartic, Polynomial.derivative_pow]
      field_simp [hz]
      linear_combination -hx
    exact quartic_no_repeated_root hDisc (x / z) ⟨hroot,hdroot⟩

theorem rescaled_quartic_discriminant (u : k) :
    (quartic 0 u 1).discr = 256 - 27 * u ^ 4 := by
  rw [quartic_discriminant]
  norm_num [quarticDiscriminant]

/-- Actual complex plane-polynomial Jacobian along the full compact rescaled
segment. This still does not identify its metric with Faltings delta. -/
theorem rescaled_projective_jacobian {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (x y z : ℂ) (hPoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hEq : MvPolynomial.eval ![x,y,z] (picardPlane 0 (u : ℂ) 1) = 0) :
    ¬(MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 (picardPlane 0 (u : ℂ) 1)) = 0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 (picardPlane 0 (u : ℂ) 1)) = 0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 (picardPlane 0 (u : ℂ) 1)) = 0) := by
  have hp := compact_segment_discriminant_pos hu
  have hd : (quartic 0 (u : ℂ) 1).discr ≠ 0 := by
    rw [rescaled_quartic_discriminant]
    have hr : (256 - 27 * u ^ 4 : ℝ) ≠ 0 := ne_of_gt hp
    exact_mod_cast hr
  exact picard_projective_jacobian (by norm_num) hd x y z hPoint hEq

end ArithCoh.Parshin.IterationForty
