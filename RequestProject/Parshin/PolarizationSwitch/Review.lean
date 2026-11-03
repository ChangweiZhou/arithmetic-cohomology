import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Formal deductions from REVIEW.md. Geometry, stable lattices, local field
valuations and the completed score are not supplied by this module. The four
cluster labels represent the conjugate quartic roots with equal normalized
weight, as established by the external D4 field calculation. -/
namespace ArithCoh.Parshin.PolarizationSwitch.Review

/-- Labels 0,1 are the rational roots; labels 2,...,5 are quartic roots. -/
def inCluster (c : Fin 4) (r : Fin 6) : Bool :=
  decide (r.val < 2 ∨ r.val = c.val + 2)

def mixedCount (a b : Fin 6) : ℕ :=
  (Finset.univ.filter fun c : Fin 4 => inCluster c a ≠ inCluster c b).card

/-- Every root-pair class has mixed weight at most three quarters. -/
theorem all_pairs_cap : ∀ a b : Fin 6, a < b → mixedCount a b ≤ 3 := by
  decide

theorem selected_pair_attains_cap : mixedCount 0 2 = 3 := by decide

theorem rational_pair_unmixed : mixedCount 0 1 = 0 := by decide

theorem rational_quartic_pairs : ∀ a b : Fin 6,
    a.val < 2 → 2 ≤ b.val → mixedCount a b = 3 := by decide

theorem quartic_pairs_half : ∀ a b : Fin 6,
    2 ≤ a.val → a < b → mixedCount a b = 2 := by decide

def rootPairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem pair_inventory : rootPairs.card = 15 ∧
    (rootPairs.filter fun p => mixedCount p.1 p.2 = 0).card = 1 ∧
    (rootPairs.filter fun p => mixedCount p.1 p.2 = 3).card = 8 ∧
    (rootPairs.filter fun p => mixedCount p.1 p.2 = 2).card = 6 := by decide

/-- D4 cyclic order is (2,4,3,5); the rational roots are fixed. -/
def rotation : Fin 6 → Fin 6 := ![0, 1, 4, 5, 3, 2]
def reflection : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]
def orderedPair (a b : Fin 6) : Fin 6 × Fin 6 := (min a b, max a b)
def pairOrbit (a b : Fin 6) : Finset (Fin 6 × Fin 6) :=
  (Finset.univ : Finset (Fin 4 × Bool)).image fun g =>
    let act := fun r => (rotation^[g.1.val]) (if g.2 then reflection r else r)
    orderedPair (act a) (act b)

theorem dihedral_relations :
    (∀ r, (rotation^[4]) r = r) ∧
    (∀ r, reflection (reflection r) = r) ∧
    (∀ r, reflection (rotation (reflection r)) = (rotation^[3]) r) := by decide

/-- The five orbits partition all fifteen nonzero root-pair classes. -/
theorem five_orbit_partition :
    pairOrbit 0 1 ∪ pairOrbit 0 2 ∪ pairOrbit 1 2 ∪
      pairOrbit 2 3 ∪ pairOrbit 2 4 = rootPairs := by decide

theorem five_orbit_sizes :
    (pairOrbit 0 1).card = 1 ∧ (pairOrbit 0 2).card = 4 ∧
    (pairOrbit 1 2).card = 4 ∧ (pairOrbit 2 3).card = 2 ∧
    (pairOrbit 2 4).card = 4 := by decide

theorem orbit_mixed_count_constant : ∀ a b : Fin 6,
    ∀ p ∈ pairOrbit a b, mixedCount p.1 p.2 = mixedCount a b := by decide

/-- Repeating all conjugate places through an extension preserves their weight. -/
theorem extension_does_not_improve_weight (m n : ℕ) (hn : 0 < n) :
    ((m * n : ℕ) : ℚ) / (4 * n) = (m : ℚ) / 4 := by
  have h : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  push_cast
  field_simp

noncomputable def measuredCost : ℝ :=
  (2 * Real.log 11 + Real.log 71 + Real.log 89 + Real.log 449) / 24

theorem measuredCost_pos : 0 < measuredCost := by
  have h11 := Real.log_pos (by norm_num : (1 : ℝ) < 11)
  have h71 := Real.log_pos (by norm_num : (1 : ℝ) < 71)
  have h89 := Real.log_pos (by norm_num : (1 : ℝ) < 89)
  have h449 := Real.log_pos (by norm_num : (1 : ℝ) < 449)
  unfold measuredCost
  positivity

/-- Even residue-weighted norm valuation does not imply even local valuation. -/
theorem norm_parity_counterexample :
    Even ((2 : ℕ) * 1) ∧ ¬ Even (1 : ℕ) := by decide

/-- Four, two, two and two residue-weight units over a quadratic extension
of the degree-24 coefficient field give exactly the stated normalized cost. -/
theorem seven_place_sum :
    (4 * Real.log 11 + 2 * Real.log 71 + 2 * Real.log 89 +
      2 * Real.log 449) / 48 = measuredCost := by
  unfold measuredCost
  ring

theorem selected_finite_entries (H D0 d : ℝ)
    (hH : H = measuredCost) (hD0 : D0 = 0) (hd : measuredCost ≤ d) :
    H - 2 * D0 - (9 / 4) * d ≤ -(5 / 4) * measuredCost := by
  rw [hH, hD0]
  linarith

theorem selected_field_penalty (d : ℝ) (hd : measuredCost ≤ d) :
    -3 * d ≤ -3 * measuredCost := by linarith

/-- These are source contributions, with no assumption on new node lengths. -/
theorem source_partition (S : ℝ) :
    (3 / 4) * S + (1 / 4) * S = S := by ring

/-- A measured negative entry alone does not determine the completed score. -/
theorem unmeasured_remainder_can_change_sign :
    ∃ r₁ r₂ : ℝ,
      -(5 / 4) * measuredCost + r₁ < 0 ∧
      0 < -(5 / 4) * measuredCost + r₂ := by
  refine ⟨0, (5 / 2) * measuredCost, ?_, ?_⟩ <;>
    nlinarith [measuredCost_pos]

end ArithCoh.Parshin.PolarizationSwitch.Review
