import Mathlib.CategoryTheory.Adjunction.Mates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Cancellation through the second mates correspondence

SOURCE ONLY, UNCOMPILED, NOT ACCEPTED. This is a pure adjunction lemma.
The transformations `c` and `d` need not be invertible. In the module
application they are the actual pushforward section-cancellation maps.
-/

noncomputable section
set_option autoImplicit false
universe v₁ v₂ u₁ u₂
open CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}
  {P : C ⥤ C} {Q : D ⥤ D}

/-- A normalization of the second mate gives the corresponding normalization
of the original square. Only the hom-set equivalence and its unit triangle
are used; no faithfulness, epimorphism, or invertibility is assumed. -/
theorem mateEquiv_cancel (adj : L ⊣ R)
    (α : TwoSquare P L L Q) (c : P ⟶ 𝟭 C) (d : Q ⟶ 𝟭 D)
    (h : ∀ X : D,
      (CategoryTheory.mateEquiv adj adj α).app X ≫ R.map (d.app X) =
        c.app (R.obj X)) (Y : C) :
    α.app Y ≫ d.app (L.obj Y) = L.map (c.app Y) := by
  have hunit :
      P.map (adj.unit.app Y) ≫ (CategoryTheory.mateEquiv adj adj α).app (L.obj Y) =
        adj.unit.app (P.obj Y) ≫ R.map (α.app Y) := by
    simpa only [Functor.id_obj, Functor.comp_obj] using
      (CategoryTheory.unit_mateEquiv adj adj α Y)
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply,
    R.map_comp, ← Category.assoc,
    ← hunit, Category.assoc, h,
    adj.unit_naturality]
  simpa only [Functor.id_map] using c.naturality (adj.unit.app Y)

end ArithCoh.RelativeCanonical
