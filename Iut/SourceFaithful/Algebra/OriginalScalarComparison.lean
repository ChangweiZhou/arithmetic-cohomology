import Iut.SourceFaithful.Algebra.OriginalScalarDefinitions
import Mathlib.Algebra.Field.Power
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Scalar comparison of the original `localEquation` normalization in chart `-j`
against chart `0`. The factor `(r^(2*ell))^j` is retained on the right-hand side.
Only `z^(2*ell) = r^(2*ell)` is used (no `z = r`, no `delta = 1`). This is a local
scalar kernel only; it makes no claim about Gate A, E or hJoint. -/

namespace GateAOriginalScalarComparison
variable {F : Type*} [Field F]

lemma tauAt_zero_eq (ell : ℕ) (r z tau : Fˣ) :
    tauAt ell 0 r z tau = r * (tau ^ ell)⁻¹ := by
  simp [tauAt, tauLaurent, chartUnit]

lemma tauAt_succ_eq (ell k : ℕ) (r z tau : Fˣ) :
    tauAt ell (k + 1) r z tau = r ^ (k ^ 2) * (tau ^ ell * (z / r) ^ (k + 1)) ^ (2 * k + 1) := by
  have h1 : ((-((k + 1 : ℕ) : ℤ) + 1) ^ 2) = ((k ^ 2 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (-(2 * (-((k + 1 : ℕ) : ℤ)) + 1)) = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [tauAt, tauLaurent, chartUnit, h1, h2, zpow_natCast]

lemma originalGaussian_succ_eq (ell k : ℕ) (z : Fˣ) :
    originalGaussian ell (k + 1) z = (z ^ (ell * (k + 1) ^ 2))⁻¹ := by
  have h : (-((ell : ℤ) * ((k + 1 : ℕ) : ℤ) ^ 2)) = -((ell * (k + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [originalGaussian, h, zpow_neg, zpow_natCast]

theorem core_cross_succ (ell k : ℕ) (r z tau : Fˣ) (hell : Odd ell)
    (htau : tau ^ 2 = -1) (hz : z ^ (2 * ell) = r ^ (2 * ell)) :
    ((-1 : Fˣ) ^ (k + 1)) * (r * (tau ^ ell)⁻¹) ^ ell * z ^ (ell * (k + 1) ^ 2)
      = (r ^ (2 * ell)) ^ (k + 1) *
        (r ^ (k ^ 2) * (tau ^ ell * (z / r) ^ (k + 1)) ^ (2 * k + 1)) ^ ell := by
  set w := z / r with hw
  have hzw : z = w * r := by rw [hw, div_mul_cancel]
  have hw2 : w ^ (2 * ell) = 1 := by
    rw [hw, div_pow, hz, div_self']
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  have hT : tau ^ (ell * ell * (2 * k + 2)) = (-1) ^ (k + 1) := by
    have : ell * ell * (2 * k + 2) = 2 * (ell * ell * (k + 1)) := by ring
    rw [this, pow_mul, htau, pow_mul, (hell.mul hell).neg_one_pow]
  have hW : w ^ (ell * ((k + 1) * k)) = 1 := by
    have : ell * ((k + 1) * k) = 2 * ell * m := by rw [Nat.mul_comm (k+1), hm]; ring
    rw [this, pow_mul, hw2, one_pow]
  clear_value w
  subst hzw
  apply Units.ext
  push_cast
  have hT' := congrArg Units.val hT
  have hW' := congrArg Units.val hW
  push_cast at hT' hW'
  have hsq : ((-1 : F) ^ (k + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have ht0 : ((tau : F) ^ ell) ^ ell ≠ 0 := pow_ne_zero _ (pow_ne_zero _ tau.ne_zero)
  have key : ((r : F) / (tau : F) ^ ell) ^ ell
      = (r : F) ^ ell * (tau : F) ^ (ell * ell * (2 * k + 1)) * (-1) ^ (k + 1) := by
    rw [div_pow, div_eq_iff ht0]
    linear_combination (-((r : F) ^ ell * (-1) ^ (k + 1))) * hT' + (-(r : F) ^ ell) * hsq
  rw [← div_eq_mul_inv, key]
  have h1 : ((w : F) * r) ^ (ell * (k + 1) ^ 2) = ((w : F) ^ ell * (r : F) ^ ell) ^ ((k + 1) ^ 2) := by
    rw [pow_mul, mul_pow]
  have h2 : ((r : F) ^ (2 * ell)) ^ (k + 1) = (((r : F) ^ ell) ^ 2) ^ (k + 1) := by
    simp only [← pow_mul]; congr 1; ring
  have h3 : ((r : F) ^ k ^ 2 * ((tau : F) ^ ell * (w : F) ^ (k + 1)) ^ (2 * k + 1)) ^ ell
      = ((r : F) ^ ell) ^ k ^ 2 * ((tau : F) ^ (ell * ell)) ^ (2 * k + 1) *
        ((w : F) ^ ell) ^ ((k + 1) * (2 * k + 1)) := by
    rw [mul_pow, mul_pow, mul_pow, ← mul_assoc]
    simp only [← pow_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> congr 1 <;> ring
  have h4 : (tau : F) ^ (ell * ell * (2 * k + 1)) = ((tau : F) ^ (ell * ell)) ^ (2 * k + 1) :=
    pow_mul _ _ _
  rw [pow_mul] at hT' hW'
  rw [h1, h2, h3, h4]
  generalize (r : F) ^ ell = R at *
  generalize (w : F) ^ ell = W at *
  generalize (tau : F) ^ (ell * ell) = T at *
  linear_combination
    (R ^ (1 + (k + 1) ^ 2) * T ^ (2 * k + 1) * W ^ ((k + 1) ^ 2)) * hsq
    - (R ^ (1 + (k + 1) ^ 2) * T ^ (2 * k + 1) * W ^ ((k + 1) ^ 2)) * hW'


/-- **Denominator-free (cross-multiplied) form.** This is the core statement; the
quotient form and the explicit-coordinate forms below are derived from it. -/
theorem original_scalar_comparison_cross (ell j : ℕ) (r z tau : Fˣ) (hell : Odd ell)
    (htau : tau ^ 2 = -1) (hz : z ^ (2 * ell) = r ^ (2 * ell)) :
    ((-1 : Fˣ) ^ j) * (tauAt ell 0 r z tau) ^ ell
      = (r ^ (2 * ell)) ^ j * originalGaussian ell j z * (tauAt ell j r z tau) ^ ell := by
  cases j with
  | zero => simp [originalGaussian]
  | succ k =>
    rw [tauAt_zero_eq, tauAt_succ_eq, originalGaussian_succ_eq, mul_right_comm,
      eq_mul_inv_iff_mul_eq]
    exact core_cross_succ ell k r z tau hell htau hz

/-- **Requested theorem.** Original `localEquation` normalization in chart `-j`,
relative to chart `0`, with the monomial factor `(r^(2*ell))^j` retained. -/
theorem original_scalar_comparison (ell j : ℕ) (r z tau : Fˣ) (hell : Odd ell)
    (htau : tau ^ 2 = -1) (hz : z ^ (2 * ell) = r ^ (2 * ell)) :
    ((-1 : Fˣ) ^ j) * (tauAt ell 0 r z tau / tauAt ell j r z tau) ^ ell
      = (r ^ (2 * ell)) ^ j * originalGaussian ell j z := by
  rw [div_pow, ← mul_div_assoc, div_eq_iff_eq_mul]
  exact original_scalar_comparison_cross ell j r z tau hell htau hz

/-- The literal chart coordinate equals `tau^ell * z^j / r^j`. -/
theorem chartUnit_eq (ell j : ℕ) (r z tau : Fˣ) :
    chartUnit ell j r z tau = tau ^ ell * z ^ j / r ^ j := by
  rw [chartUnit, div_pow, mul_div_assoc]

/-- Requested theorem with the coordinates written explicitly as
`x_j = tau^ell * z^j / r^j` (and `x_0 = tau^ell * z^0 / r^0`). -/
theorem original_scalar_comparison_explicit (ell j : ℕ) (r z tau : Fˣ) (hell : Odd ell)
    (htau : tau ^ 2 = -1) (hz : z ^ (2 * ell) = r ^ (2 * ell)) :
    ((-1 : Fˣ) ^ j) *
      (tauLaurent (-((0 : ℕ) : ℤ)) r (tau ^ ell * z ^ 0 / r ^ 0) /
        tauLaurent (-(j : ℤ)) r (tau ^ ell * z ^ j / r ^ j)) ^ ell
      = (r ^ (2 * ell)) ^ j * originalGaussian ell j z := by
  rw [← chartUnit_eq, ← chartUnit_eq]
  exact original_scalar_comparison ell j r z tau hell htau hz

/-- Cross-multiplied form with the coordinates written explicitly as
`x_j = tau^ell * z^j / r^j`. -/
theorem original_scalar_comparison_cross_explicit (ell j : ℕ) (r z tau : Fˣ) (hell : Odd ell)
    (htau : tau ^ 2 = -1) (hz : z ^ (2 * ell) = r ^ (2 * ell)) :
    ((-1 : Fˣ) ^ j) * (tauLaurent (-((0 : ℕ) : ℤ)) r (tau ^ ell * z ^ 0 / r ^ 0)) ^ ell
      = (r ^ (2 * ell)) ^ j * originalGaussian ell j z *
        (tauLaurent (-(j : ℤ)) r (tau ^ ell * z ^ j / r ^ j)) ^ ell := by
  rw [← chartUnit_eq, ← chartUnit_eq]
  exact original_scalar_comparison_cross ell j r z tau hell htau hz

end GateAOriginalScalarComparison

#print axioms GateAOriginalScalarComparison.original_scalar_comparison
#print axioms GateAOriginalScalarComparison.original_scalar_comparison_cross
#print axioms GateAOriginalScalarComparison.original_scalar_comparison_explicit
#print axioms GateAOriginalScalarComparison.original_scalar_comparison_cross_explicit
#print axioms GateAOriginalScalarComparison.chartUnit_eq
#print axioms GateAOriginalScalarComparison.core_cross_succ
