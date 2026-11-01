module

public import RequestProject.SheafCohomology.H1CriterionCore

/-! Original affine injective-quotient and dimension-shift declarations on literal sheaf sections and cohomology groups.
Verification status is recorded by source-bound receipts under verification/.
Positive Cech comparison and finite-model determinant claims are outside this source cut. -/

@[expose] public section
noncomputable section
universe u v w

namespace ArithCoh.AffineAcyclic

open CategoryTheory Opposite Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- If `0 → F → I → Q → 0` is short exact with `I` injective and `H^q(U, Q) = 0`, then
`H^{q+1}(U, F) = 0`. -/
theorem Hsucc_subsingleton_of_injective_quotient {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}
    (hS : S.ShortExact) [Injective S.X₂] (U : C) (q : ℕ) (hQ : Subsingleton (S.X₃.H' q U)) :
    Subsingleton (S.X₁.H' (q + 1) U) := by
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : x₁.comp (Ext.mk₀ S.f) (add_zero (q + 1)) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ h0 (rfl : q + 1 = q + 1)
  rw [← hx₃, show x₃ = 0 from Subsingleton.elim (h := hQ) _ _, Ext.zero_comp]

end ArithCoh.AffineAcyclic
