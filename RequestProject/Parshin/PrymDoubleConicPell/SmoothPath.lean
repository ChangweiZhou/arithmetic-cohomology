import RequestProject.Parshin.PrymDoubleConicPell.Boundary
import RequestProject.Parshin.PrymDoubleConic.Compatibility
import Mathlib.Data.Complex.Basic

/-!
Jacobian certificates on the actual complex plane-pencil equations for
every positive-index Pell parameter. These certify the displayed affine
and infinity charts, without asserting an unconstructed scheme family.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymDoubleConicPell

open PrymDoubleConic.Certificates

theorem parameter_positive (n : ℕ) : 0 < parameter (n+1) := by
  have hv := denominator_pos (n+1)
  have hu : (0:ℝ) < (pell (n+1)).2 := by exact_mod_cast pell_numerator_positive n
  unfold parameter
  positivity

theorem criticalReal_parameter_negative (n : ℕ) :
    PrymDoubleConic.criticalReal (parameter n) < 0 := by
  rw [criticalReal_factor]
  have hT := (parameter_range n).2
  have hR := cofactorValue_pos (parameter n) (parameter_range n).1 hT.le
  exact mul_neg_of_neg_of_pos (by linarith) hR

private theorem criticalValue_complex_ofReal (T : ℝ) :
    ((p T:ℝ):ℂ) = p (T:ℂ) := by simp [p]

theorem criticalValue_parameter_ne_zero (n : ℕ) : p (parameter n:ℂ) ≠ 0 := by
  intro hp
  have hr : p (parameter n:ℝ) = 0 := by
    apply Complex.ofReal_injective
    simpa only [criticalValue_complex_ofReal, Complex.ofReal_zero] using hp
  rw [← PrymDoubleConic.criticalReal_eq_certified] at hr
  exact (ne_of_lt (criticalReal_parameter_negative n)) hr

/-- Every complex affine point of the displayed plane curve has a
nonzero equation or first partial. The zero-index plane elimination
degenerates to a double conic, so the statement uses n+1. -/
theorem pell_affine_jacobian_certificate (n : ℕ) (x y : ℂ) :
    affinePencil (parameter (n+1):ℂ) x y ≠ 0 ∨
      affineGradientX (parameter (n+1):ℂ) x y ≠ 0 ∨
      affineGradientY (parameter (n+1):ℂ) x y ≠ 0 := by
  by_contra h
  push_neg at h
  have hT : (parameter (n+1):ℂ) ≠ 0 := by
    exact_mod_cast (parameter_positive n).ne'
  obtain ⟨hA, hC, hvalue⟩ := (affine_singular_iff hT).mp h
  apply criticalValue_parameter_ne_zero (n+1)
  rw [hvalue]
  exact critical_value_annihilates hA hC

theorem pell_infinity_jacobian_certificate (n : ℕ) (x : ℂ) :
    infinityGradientX x (parameter (n+1):ℂ) ≠ 0 ∨
      infinityGradientY x (parameter (n+1):ℂ) ≠ 0 ∨
      infinityGradientZ x (parameter (n+1):ℂ) ≠ 0 :=
  infinity_no_singular x _

theorem pell_remaining_infinity_jacobian_certificate (n : ℕ) {X : ℂ} (hX : X ≠ 0) :
    -(parameter (n+1):ℂ)*4*X^3 ≠ 0 := by
  have hT : (parameter (n+1):ℂ) ≠ 0 := by
    exact_mod_cast (parameter_positive n).ne'
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hT) (by norm_num))
    (pow_ne_zero _ hX)

end ArithCoh.Parshin.PrymDoubleConicPell
