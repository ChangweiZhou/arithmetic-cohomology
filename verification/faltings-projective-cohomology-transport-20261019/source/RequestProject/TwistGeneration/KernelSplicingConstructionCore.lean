module

public import Mathlib.Algebra.Homology.ExactSequence

/-! Exact recursive extension by an actual epimorphism onto the leftmost kernel.
This is a packaging lemma for the constructive recursion, not a resolution hypothesis
in a final existence theorem. -/
@[expose] public section
noncomputable section
universe v u
open CategoryTheory Limits

namespace ArithCoh.TwistGeneration
variable {C : Type u} [Category.{v} C] [Abelian C] {n : ℕ}
    (S : ComposableArrows C (n + 2)) {E : C} (p : E ⟶ S.left)

/-- Replace the leftmost object A→B by kernel(p)→E→B for a map p:E→A. -/
def replaceLeftByKernel : ComposableArrows C (n + 3) :=
  (S.δ₀.precomp (p ≫ S.map' 0 1)).precomp (kernel.ι p)

end ArithCoh.TwistGeneration
