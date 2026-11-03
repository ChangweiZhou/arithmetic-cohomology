import Mathlib.Tactic

/-! Numerical consequences of an independently supplied Gross–Schoen ledger.
The real variables below are measurements, not definitions of geometric heights.
The adelic height formula, graph realizations and archimedean compactness estimate
are explicit inputs; none is postulated as a new axiom. -/

set_option autoImplicit false
open scoped BigOperators
namespace ArithCoh.Parshin.IndependentRegulator

noncomputable def localCycleCost (order graphLambda : ℝ) : ℝ :=
  21 * (order / 18 - graphLambda)

theorem smooth_contact_cost (m : ℝ) :
    localCycleCost (2*m) 0 = (7/3)*m := by
  unfold localCycleCost
  ring

theorem separating_node_cost (n : ℝ) :
    localCycleCost (6*n) ((2/7)*n) = n := by
  unfold localCycleCost
  ring

theorem irreducible_node_cost (n : ℝ) :
    localCycleCost (2*n) ((3/28)*n) = n/12 := by
  unfold localCycleCost
  ring

/-- The displayed three-type table produces a positive finite-place ledger.
Weights can encode the normalized logarithms of residue-field norms. -/
theorem finite_three_type_ledger {ι : Type*} [Fintype ι]
    (w m sep irr : ι → ℝ) :
    (∑ v, w v * (localCycleCost (2*m v) 0 +
      localCycleCost (6*sep v) ((2/7)*sep v) +
      localCycleCost (2*irr v) ((3/28)*irr v))) =
    (7/3)*(∑ v, w v*m v) + ∑ v, w v*(sep v+irr v/12) := by
  simp_rw [smooth_contact_cost, separating_node_cost, irreducible_node_cost]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem finite_node_remainder_nonneg {ι : Type*} [Fintype ι]
    (w sep irr : ι → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hs : ∀ v, 0 ≤ sep v) (hi : ∀ v, 0 ≤ irr v) :
    0 ≤ ∑ v, w v*(sep v+irr v/12) := by
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (hw v) (add_nonneg (hs v) (div_nonneg (hi v) (by norm_num)))

/-- Contact is bounded using an independent cycle-height upper bound, not a
contact bound hidden inside a hypothesis. The archimedean lower bound is separate. -/
theorem contact_bound_of_independent_height (H G nodes arch B C : ℝ)
    (ledger : G = (7/3)*H + nodes + arch)
    (node_nonneg : 0 ≤ nodes) (arch_lower : -C ≤ arch)
    (independent_upper : G ≤ B) : H ≤ (3/7)*(B+C) := by
  linarith

theorem contact_bound_from_height_ledger (H G nodes arch C : ℝ)
    (ledger : G = (7/3)*H + nodes + arch)
    (node_nonneg : 0 ≤ nodes) (arch_lower : -C ≤ arch) :
    H ≤ (3/7)*G + (3/7)*C := by
  linarith

/-- The ledger itself permits arbitrarily large contact; no independent
height upper bound follows from rearranging it. -/
theorem ledger_has_unbounded_contact (B : ℝ) :
    ∃ H G : ℝ, B < H ∧ G = (7/3)*H + 0 + 0 := by
  exact ⟨B+1, (7/3)*(B+1), by linarith, by ring⟩

/-- Igusa's divisor coefficients are twice the Petri–Mumford coefficients. -/
theorem igusa_is_twice_mumford (hodge H D0 D1 : ℝ)
    (mumford : 9*hodge = H+D0+3*D1) :
    18*hodge = 2*H+2*D0+6*D1 := by linarith

/-- A product-formula balance alone has no one-sided contact bound. -/
theorem balanced_account_has_unbounded_contact (B : ℝ) :
    ∃ H arch : ℝ, B < H ∧ 2*H+arch = 0 := by
  exact ⟨B+1, -2*(B+1), by linarith, by ring⟩

end ArithCoh.Parshin.IndependentRegulator
