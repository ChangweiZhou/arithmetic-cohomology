module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! Existing extension-class naturality for the original supported H0 row. -/
@[expose] public noncomputable section
universe w v u
open CategoryTheory Category Limits DerivedCategory Pretriangulated
namespace ArithCoh.SheafCoh
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Naturality of the extension class of a short exact sequence.** For a morphism
`φ : S ⟶ S'` of short exact sequences, `e_S · φ₁ = φ₃ · e_{S'}` in `Ext¹(S.X₃, S'.X₁)`. -/
theorem extClass_naturality {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') :
    hS.extClass.comp (Abelian.Ext.mk₀ φ.τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ φ.τ₃).comp hS'.extClass (zero_add 1) := by
  letI := HasDerivedCategory.standard C
  ext
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShortComplex.ShortExact.extClass_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  obtain ⟨c, hc1, hc2⟩ := complete_distinguished_triangle_morphism _ _
    hS.singleTriangle_distinguished hS'.singleTriangle_distinguished
    ((singleFunctor C 0).map φ.τ₁) ((singleFunctor C 0).map φ.τ₂)
    (by simp [← Functor.map_comp, φ.comm₁₂])
  let c' : hS.singleTriangle.obj₃ ⟶ hS'.singleTriangle.obj₃ := (singleFunctor C 0).map φ.τ₃
  have hc : c = c' := by
    rw [← sub_eq_zero]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hS.singleTriangle_distinguished (c - c') (by
      simp only [Preadditive.comp_sub, hc1, c']
      simp [← Functor.map_comp, φ.comm₂₃])
    rw [hg]
    have : g = 0 := by
      dsimp at g
      have : TStructure.t.IsLE (((singleFunctor C 0).obj S.X₁)⟦(1:ℤ)⟧) (-1) :=
        TStructure.t.isLE_shift _ 0 1 (-1)
      exact TStructure.t.zero g (-1) 0
    rw [this, comp_zero]
  subst hc
  simpa [c'] using hc2

end ArithCoh.SheafCoh
