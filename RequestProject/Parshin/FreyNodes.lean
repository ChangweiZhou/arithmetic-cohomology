module
public import RequestProject.Parshin.Multipoint
public import Mathlib.Tactic.LinearCombination

/-! # Algebra of the primitive odd-prime charts

These are the actual coordinate equations in the second source. Hensel lifting
of a unit square root, identification of these étale charts on the stable model,
and the interpretation of UV=q as node thickness v(q) are standard geometric
inputs deferred with the foundational theory. The polynomial identities and
the sum of the two thicknesses are proved here.
-/
set_option autoImplicit false

@[expose] public section
namespace ArithCoh.Parshin
section Field
variable {K : Type*} [Field K]

theorem frey_node_chart {X Y q : K} (hX : X ≠ 0)
    (hcurve : Y^4 = X*(X-1)*(X-q^2)) :
    X*(q^2/X) = q^2 ∧ (Y^2/X)^2 = (X-1)*(1-q^2/X) := by
  constructor
  · field_simp
  · field_simp
    linear_combination hcurve

/-- The unit square root converts each branch into UV=q. -/
theorem frey_node_uniformizers {X Y q s ξ : K} (hX : X ≠ 0) (hs : s ≠ 0)
    (hξ : Y^2 = X*ξ) (hroot : s^2 = ξ) :
    (Y/s)^2 = X ∧ (q/(Y/s))^2 = q^2/X ∧ (Y/s)*(q/(Y/s)) = q := by
  have hy : Y ≠ 0 := by
    intro hy
    have hz : X*s^2 = 0 := by rw [hroot, ← hξ, hy]; simp
    exact (mul_ne_zero hX (pow_ne_zero 2 hs)) hz
  have hU : Y/s ≠ 0 := div_ne_zero hy hs
  have hU2 : (Y/s)^2 = X := by
    field_simp
    rw [hξ, hroot]
    ring
  refine ⟨hU2, ?_, ?_⟩
  · rw [div_pow, hU2]
  · field_simp

theorem two_node_branches {ξ i : K} (hξ : ξ^2 = -1) (hi : i^2 = -1) :
    ξ = i ∨ ξ = -i := by
  have hprod : (ξ-i)*(ξ+i) = 0 := by linear_combination hξ-hi
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem two_node_branches_distinct {i : K} (hchar : (2:K) ≠ 0)
    (hi : i^2 = -1) : i ≠ -i := by
  have hin : i ≠ 0 := by intro h; rw [h] at hi; simp at hi
  intro h
  have hz : (2:K)*i = 0 := by linear_combination h
  exact (mul_ne_zero hchar hin) hz
end Field

/-- Both nodes have v(q)=v(k)/2, so their total retains the full multiplicity. -/
theorem two_node_thickness {qval kval : ℝ} (hsquare : 2*qval = kval) :
    qval+qval = kval := by linarith
end ArithCoh.Parshin
