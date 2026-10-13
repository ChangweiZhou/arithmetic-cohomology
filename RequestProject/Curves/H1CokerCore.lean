module

public import RequestProject.SheafCohomology.H1CriterionCore

/-!
# Round 4C: `H¹(U, F)` as the cokernel of an injective presentation on sections

Let `0 → F → I → Q → 0` be a short exact sequence of abelian sheaves on a site with `I`
injective.  The long exact `Ext` sequence

  `H⁰(U, I) → H⁰(U, Q) → H¹(U, F) → H¹(U, I) = 0`

together with `H⁰ = sections` (`H0AddEquiv`) gives

* `H1_equiv_coker_sections : Q(U) ⧸ range (I(U) → Q(U)) ≃+ H¹(U, F)`;
* `sections_g_surjective_of_H1_subsingleton`: if `H¹(U, F) = 0` then `I(U) → Q(U)` is onto
  (the converse of the Round-3B criterion `H1_subsingleton_of_surjective`).

Here `H¹` is Mathlib's derived-functor sheaf cohomology `Sheaf.H'`; nothing is Čech.
-/

@[expose] public section

noncomputable section

universe w v u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact) (U : C)

/-- The map on sections `I(U) → Q(U)`, as an additive map. -/
def sectionsG : S.X₂.val.obj (op U) →+ S.X₃.val.obj (op U) := (S.g.val.app (op U)).hom

/-- The connecting map `Q(U) → H¹(U, F)` of the long exact `Ext` sequence, precomposed with
`H⁰ = sections`. -/
def connectingSections : S.X₃.val.obj (op U) →+ S.X₁.H' 1 U where
  toFun q := ((H0AddEquiv S.X₃ U).symm q).comp hS.extClass (zero_add 1)
  map_zero' := by simp
  map_add' a b := by rw [map_add, Ext.add_comp]

lemma connectingSections_ker :
    (connectingSections hS U).ker = (sectionsG (S := S) U).range := by
  ext q
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hq
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS _ (zero_add 1) hq
    refine ⟨H0AddEquiv S.X₂ U x₂, ?_⟩
    have := H0AddEquiv_comp_mk₀ U x₂ S.g
    rw [hx₂, AddEquiv.apply_symm_apply] at this
    exact this.symm
  · rintro ⟨p, rfl⟩
    change (((H0AddEquiv S.X₃ U).symm (S.g.val.app (op U) p))).comp hS.extClass (zero_add 1) = 0
    have h : (H0AddEquiv S.X₃ U).symm (S.g.val.app (op U) p) =
        ((H0AddEquiv S.X₂ U).symm p).comp (Ext.mk₀ S.g) (add_zero 0) := by
      apply (H0AddEquiv S.X₃ U).injective
      rw [H0AddEquiv_comp_mk₀, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rw [h, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

lemma connectingSections_surjective [Injective S.X₂] :
    Function.Surjective (connectingSections hS U) := by
  intro x₁
  have h0 : x₁.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ h0 (zero_add 1)
  refine ⟨H0AddEquiv S.X₃ U x₃, ?_⟩
  change ((H0AddEquiv S.X₃ U).symm (H0AddEquiv S.X₃ U x₃)).comp hS.extClass (zero_add 1) = x₁
  rw [AddEquiv.symm_apply_apply, hx₃]

/-- **`H¹` as a cokernel on sections.** For `0 → F → I → Q → 0` short exact with `I`
injective, `Q(U) ⧸ range (I(U) → Q(U)) ≃+ H¹(U, F)`. -/
def H1_equiv_coker_sections [Injective S.X₂] :
    (S.X₃.val.obj (op U) ⧸ (sectionsG (S := S) U).range) ≃+ S.X₁.H' 1 U :=
  (QuotientAddGroup.quotientAddEquivOfEq (connectingSections_ker hS U).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (connectingSections_surjective hS U))

include hS in
/-- **Converse of the `H¹` vanishing criterion.** If `H¹(U, F) = 0` and `I` is injective, then
`I(U) → Q(U)` is surjective. -/
theorem sections_g_surjective_of_H1_subsingleton [Injective S.X₂]
    (h : Subsingleton (S.X₁.H' 1 U)) : Function.Surjective (S.g.val.app (op U)) := by
  intro q
  have : q ∈ (connectingSections hS U).ker := by
    rw [AddMonoidHom.mem_ker]; exact Subsingleton.elim _ _
  rw [connectingSections_ker] at this
  exact this

end ArithCoh.SheafCoh
