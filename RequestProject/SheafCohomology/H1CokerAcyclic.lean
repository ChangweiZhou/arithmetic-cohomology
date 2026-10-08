module

public import RequestProject.Curves.H1Coker

/-!
# First sheaf cohomology from a presentation acyclic in degree one

For a short exact sequence `0 → F → A → Q → 0`, the vanishing of `H¹(U, A)`
is sufficient to identify `H¹(U, F)` with the cokernel of `A(U) → Q(U)`.
The middle sheaf need not be injective. The proof uses the actual long
exact `Ext` sequence and the existing identification of `H⁰` with sections.

The vanishing hypothesis below is explicit and applies only to the chosen
object `U`. This module proves no acyclicity assertion about analytic sheaves.
-/

@[expose] public noncomputable section

universe w v u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact) (U : C)

/-- The connecting map is onto whenever the middle sheaf has vanishing
first cohomology at the chosen object. -/
theorem connectingSections_surjective_of_H1_subsingleton
    (hA : Subsingleton (S.X₂.H' 1 U)) :
    Function.Surjective (connectingSections hS U) := by
  intro x₁
  have h0 : x₁.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := hA.elim _ _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ h0 (zero_add 1)
  refine ⟨H0AddEquiv S.X₃ U x₃, ?_⟩
  change ((H0AddEquiv S.X₃ U).symm (H0AddEquiv S.X₃ U x₃)).comp
    hS.extClass (zero_add 1) = x₁
  rw [AddEquiv.symm_apply_apply, hx₃]

/-- For a short exact presentation whose middle sheaf has vanishing `H¹`
at `U`, the quotient of sections by the image is additively equivalent to
the actual derived-functor first sheaf cohomology group. -/
def H1_equiv_coker_sections_of_H1_subsingleton
    (hA : Subsingleton (S.X₂.H' 1 U)) :
    (S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range) ≃+ S.X₁.H' 1 U :=
  (QuotientAddGroup.quotientAddEquivOfEq (connectingSections_ker hS U).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (connectingSections_surjective_of_H1_subsingleton hS U hA))

end ArithCoh.SheafCoh
