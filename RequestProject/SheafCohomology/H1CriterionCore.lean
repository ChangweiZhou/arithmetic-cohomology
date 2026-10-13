module

public import RequestProject.SheafCohomology.H0SectionsCore
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# A criterion for the vanishing of `H¹(U, F)`

Let `0 → F → I → Q → 0` be a short exact sequence of abelian sheaves with `I` injective. If the
map on sections `I(U) → Q(U)` is surjective, then `H¹(U, F) = 0`. Here `H¹` is Mathlib's
derived-functor sheaf cohomology `F.H' 1 U = Ext¹(ℤ[U], F)`.

The proof uses the long exact `Ext` sequence (`Ext.covariant_sequence_exact₁`), the vanishing of
`Ext¹` into an injective object (`Ext.eq_zero_of_injective`), and `H⁰ = sections`
(`H0AddEquiv`, with naturality `H0AddEquiv_comp_mk₀`).
-/

@[expose] public section

noncomputable section

universe w v u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- **Vanishing criterion for `H¹`.** If `0 → F → I → Q → 0` is short exact with `I` injective and
`I(U) → Q(U)` is surjective, then `H¹(U, F) = 0`. -/
theorem H1_subsingleton_of_surjective {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}
    (hS : S.ShortExact) [Injective S.X₂] (U : C)
    (hsurj : Function.Surjective (S.g.val.app (op U))) :
    Subsingleton (S.X₁.H' 1 U) := by
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : x₁.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ h0 (zero_add 1)
  obtain ⟨p, hp⟩ := hsurj (H0AddEquiv S.X₃ U x₃)
  set x₂ := (H0AddEquiv S.X₂ U).symm p
  have hx₂ : x₂.comp (Ext.mk₀ S.g) (add_zero 0) = x₃ := by
    apply (H0AddEquiv S.X₃ U).injective
    rw [H0AddEquiv_comp_mk₀, AddEquiv.apply_symm_apply, hp]
  rw [← hx₃, ← hx₂, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

end ArithCoh.SheafCoh
