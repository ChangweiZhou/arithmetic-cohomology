import CollapsedHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The common-assignment logic in IUT III, Remark 3.12.2(ii)

The paper's rough scalar example uses a single symbol `*`, a native assignment
`* ↦ -h`, and a set-valued assignment `* ↦ Iic (-2*h + epsilon)`. The proof
requires these to constrain the *same* assignment after the labels are removed.

This file checks that scalar reasoning and records its exact logical strength.
It does not identify genuine IUT constructions with these scalar predicates.
In particular, separate well-defined assignments are weaker than a compatible
common assignment. No geometric IPL/SHE/closed-loop theorem is proved here.
-/

namespace IutPaperRoute

abbrev Assignment := Unit → ℝ

def nativeSpec (qDegree : ℝ) (f : Assignment) : Prop := f () = qDegree

def thetaSpec (bound : ℝ) (f : Assignment) : Prop := f () ≤ bound

/-- The separate scalar constructions exist for every pair of numbers. -/
theorem separate_assignments_exist (qDegree bound : ℝ) :
    (∃ f : Assignment, nativeSpec qDegree f) ∧
      (∃ g : Assignment, thetaSpec bound g) :=
  ⟨⟨fun _ => qDegree, rfl⟩, ⟨fun _ => bound, le_rfl⟩⟩

/-- The paper's scalar `AND` has the needed consequence when it means a
compatible pair of specifications of one assignment. -/
theorem common_assignment_iff_bound (qDegree bound : ℝ) :
    (∃ f : Assignment, nativeSpec qDegree f ∧ thetaSpec bound f) ↔
      qDegree ≤ bound := by
  constructor
  · rintro ⟨f, hq, hb⟩
    exact hq ▸ hb
  · intro h
    exact ⟨fun _ => qDegree, rfl, h⟩

/-- This is the scalar meaning of a relative construction preserving the native
assignment. Its existence remains a substantial hypothesis, not a logical rule. -/
def CompatibleConstruction (qDegree bound : ℝ) : Prop :=
  ∀ f : Assignment, nativeSpec qDegree f → thetaSpec bound f

/-- An honesty check: in the scalar reduction, the compatibility construction
has exactly the strength of the desired comparison. Genuine upstream geometry
must supply it independently; it cannot be inferred from separate existence. -/
theorem compatible_construction_iff_bound (qDegree bound : ℝ) :
    CompatibleConstruction qDegree bound ↔ qDegree ≤ bound := by
  constructor
  · intro h
    exact h (fun _ => qDegree) rfl
  · intro h f hf
    change f () = qDegree at hf
    change f () ≤ bound
    rw [hf]
    exact h

theorem common_assignment_iff_pointed_quotient (qDegree bound : ℝ) :
    (∃ f : Assignment, nativeSpec qDegree f ∧ thetaSpec bound f) ↔
      degreeClass bound qDegree = degreeClass bound bound :=
  (common_assignment_iff_bound qDegree bound).trans
    (pilot_class_iff_bound bound qDegree).symm

/-- The final numerical calculation of the paper's rough example, p.191. -/
theorem toy_height_bound (h epsilon : ℝ)
    (hcompatible : ∃ f : Assignment,
      nativeSpec (-h) f ∧ thetaSpec (-2 * h + epsilon) f) : h ≤ epsilon := by
  have hnum := (common_assignment_iff_bound (-h) (-2 * h + epsilon)).mp hcompatible
  linarith

/-- A bound by the hull need not be an exact degree realized by an actual
algorithm output. This distinguishes the source's hull comparison from our
earlier, stronger realization contract. -/
theorem hull_comparison_without_exact_output :
    (-1 : ℝ) ≤ 0 ∧ ¬ (∃ x ∈ ({0} : Set ℝ), x = -1) := by
  norm_num

end IutPaperRoute
