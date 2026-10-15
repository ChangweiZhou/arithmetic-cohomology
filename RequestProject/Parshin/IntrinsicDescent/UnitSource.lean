import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.UnitSource

/-- On the integral source cubic, the ordered-Prym denominator is nonzero
in every residue field of characteristic different from two. This is the
algebraic residue-field input to its unramifiedness on the unit-source locus. -/
theorem ordered_denominator {K : Type*} [Field K] (z w : K) (h2 : (2:K) ≠ 0)
    (hsource : z^3+w*z^2+144*z+16*w=0) : z^2+16 ≠ 0 := by
  intro hz
  have h128 : (128:K) ≠ 0 := by
    have hh : (128:K)=(2:K)^7 := by ring
    rw [hh]
    exact pow_ne_zero _ h2
  have hmul : (128:K)*z=0 := by linear_combination hsource-(z+w)*hz
  have hzero : z=0 := (mul_eq_zero.mp hmul).resolve_left h128
  rw [hzero] at hz
  have h16 : (16:K) ≠ 0 := by
    have hh : (16:K)=(2:K)^4 := by ring
    rw [hh]
    exact pow_ne_zero _ h2
  exact h16 (by simpa using hz)

end ArithCoh.Parshin.IntrinsicDescent.UnitSource
