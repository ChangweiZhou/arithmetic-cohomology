import Mathlib.CategoryTheory.Adjunction.CompositionIso
/-! SOURCE ONLY. Mate formulas for the SAME canonical pullback-composition
comparison. These are the categorical consumers for all-level source line maps. -/
namespace Iut.SourceFaithful.AdjunctionCompositeMates
open CategoryTheory
universe u₀ u₁ u₂ v₀ v₁ v₂
variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂]
  {L : C₀ ⥤ C₁} {P : C₁ ⥤ C₀} {M : C₁ ⥤ C₂} {Q : C₂ ⥤ C₁}
  {H : C₀ ⥤ C₂} {R : C₂ ⥤ C₀}

/-- Taking the mate of actual consecutive maps is composing their mates. -/
theorem comp_homEquiv_maps (a : L ⊣ P) (b : M ⊣ Q)
    {X : C₀} {Y : C₁} {Z : C₂} (u : L.obj X ⟶ Y) (v : M.obj Y ⟶ Z) :
    (a.comp b).homEquiv X Z (M.map u ≫ v) =
      a.homEquiv X Y u ≫ P.map (b.homEquiv Y Z v) := by
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv X (Q.obj Z) (b.homEquiv (L.obj X) Z (M.map u ≫ v)) = _
  exact (congrArg (fun z ↦ a.homEquiv X (Q.obj Z) z)
    (b.homEquiv_naturality_left u v)).trans
      (a.homEquiv_naturality_right u (b.homEquiv Y Z v))

/-- The inverse of the actual canonical left-adjoint composition Iso has the
original right-composition comparison as its mate, for arbitrary coefficients. -/
theorem compIso_inv_adjoint (a : L ⊣ P) (b : M ⊣ Q) (c : H ⊣ R)
    (ρ : Q ⋙ P ≅ R) (X : C₀) (Z : C₂) (h : M.obj (L.obj X) ⟶ Z) :
    c.homEquiv X Z
        ((Adjunction.leftAdjointCompIso a b c ρ).inv.app X ≫ h) =
      (a.comp b).homEquiv X Z h ≫ ρ.hom.app Z := by
  let compIso := Adjunction.leftAdjointCompIso a b c ρ
  have hu := CategoryTheory.unit_conjugateEquiv (a.comp b) c compIso.inv X
  have ht := Adjunction.conjugateEquiv_leftAdjointCompIso_inv a b c ρ
  have hu' : c.unit.app X ≫ R.map (compIso.inv.app X) =
      (a.comp b).unit.app X ≫ ρ.hom.app (M.obj (L.obj X)) := by
    simpa only [compIso, ht, Functor.comp_obj, Functor.id_obj] using hu.symm
  have hn : P.map (Q.map h) ≫ ρ.hom.app Z =
      ρ.hom.app (M.obj (L.obj X)) ≫ R.map h := ρ.hom.naturality h
  calc
    _ = (c.unit.app X ≫ R.map (compIso.inv.app X)) ≫ R.map h := by
      rw [Adjunction.homEquiv_apply, R.map_comp, Category.assoc]
    _ = ((a.comp b).unit.app X ≫ ρ.hom.app (M.obj (L.obj X))) ≫ R.map h :=
      congrArg (fun z ↦ z ≫ R.map h) hu'
    _ = (a.comp b).unit.app X ≫ (P.map (Q.map h) ≫ ρ.hom.app Z) :=
      (Category.assoc _ _ _).trans (congrArg (fun z ↦ (a.comp b).unit.app X ≫ z) hn.symm)
    _ = (a.comp b).homEquiv X Z h ≫ ρ.hom.app Z := by
      change (a.comp b).unit.app X ≫ ((Q ⋙ P).map h ≫ ρ.hom.app Z) = _
      exact (Category.assoc _ _ _).symm
end Iut.SourceFaithful.AdjunctionCompositeMates
#print axioms Iut.SourceFaithful.AdjunctionCompositeMates.comp_homEquiv_maps
#print axioms Iut.SourceFaithful.AdjunctionCompositeMates.compIso_inv_adjoint
