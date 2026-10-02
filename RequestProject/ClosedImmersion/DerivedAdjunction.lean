module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Additive

/-! Exact adjunctions induce additive equivalences on Mathlib's actual Ext,
with naturality in the coefficient object. -/

@[expose] public section
noncomputable section
universe w

set_option synthInstance.maxHeartbeats 2000
set_option maxErrors 10

namespace ArithCoh.ClosedImmersion
open CategoryTheory CategoryTheory.Limits

section ExactAdjunction

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  [L.Additive] [R.Additive]

/-- Apply an additive adjunction degreewise to cochain complexes. -/
def exactAdjunctionOnComplexes :
    L.mapHomologicalComplex (ComplexShape.up ℤ) ⊣
      R.mapHomologicalComplex (ComplexShape.up ℤ) where
  unit := (Functor.mapHomologicalComplexIdIso C _).inv ≫
    NatTrans.mapHomologicalComplex adj.unit _
  counit := NatTrans.mapHomologicalComplex adj.counit _ ≫
    (Functor.mapHomologicalComplexIdIso D _).hom
  left_triangle_components K := by
    ext n
    change L.map (𝟙 _ ≫ adj.unit.app _) ≫ (adj.counit.app _ ≫ 𝟙 _) = 𝟙 _
    simpa using adj.left_triangle_components (K.X n)
  right_triangle_components K := by
    ext n
    change (𝟙 _ ≫ adj.unit.app _) ≫ R.map (adj.counit.app _ ≫ 𝟙 _) = 𝟙 _
    simpa using adj.right_triangle_components (K.X n)

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]

/-- Localize an exact adjunction at quasi-isomorphisms. -/
def exactAdjunctionOnDerived : L.mapDerivedCategory ⊣ R.mapDerivedCategory := by
  letI : CatCommSq (L.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q L.mapDerivedCategory :=
    ⟨L.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (R.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q R.mapDerivedCategory :=
    ⟨R.mapDerivedCategoryFactors.symm⟩
  exact (exactAdjunctionOnComplexes adj).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    L.mapDerivedCategory R.mapDerivedCategory

variable [HasExt.{w} C] [HasExt.{w} D]

/-- The actual Ext adjunction for an adjoint pair of exact functors, in every degree. -/
def exactAdjunctionExtAddEquiv (A : C) (B : D) (q : ℕ) :
    Abelian.Ext (L.obj A) B q ≃+ Abelian.Ext A (R.obj B) q :=
  Abelian.Ext.homAddEquiv.trans
    ((Linear.homCongr ℤ ((L.mapDerivedCategorySingleFunctor 0).app A).symm
      (Iso.refl _)).toAddEquiv.trans
      (((exactAdjunctionOnDerived adj).homAddEquiv
        ((DerivedCategory.singleFunctor C 0).obj A)
        (((DerivedCategory.singleFunctor D 0).obj B)⟦(q : ℤ)⟧)).trans
        ((Linear.homCongr ℤ (Iso.refl _)
          (((R.mapDerivedCategory.commShiftIso (q : ℤ)).app
              ((DerivedCategory.singleFunctor D 0).obj B)) ≪≫
            (shiftFunctor _ (q : ℤ)).mapIso
              ((R.mapDerivedCategorySingleFunctor 0).app B))).toAddEquiv.trans
          Abelian.Ext.homAddEquiv.symm)))

lemma exactAdjunctionExtAddEquiv_hom (A : C) (B : D) (q : ℕ)
    (x : Abelian.Ext (L.obj A) B q) :
    (exactAdjunctionExtAddEquiv adj A B q x).hom =
      (exactAdjunctionOnDerived adj).unit.app ((DerivedCategory.singleFunctor C 0).obj A) ≫
        R.mapDerivedCategory.map ((L.mapDerivedCategorySingleFunctor 0).hom.app A ≫ x.hom) ≫
        (R.mapDerivedCategory.commShiftIso (q : ℤ)).hom.app
          ((DerivedCategory.singleFunctor D 0).obj B) ≫
        ((R.mapDerivedCategorySingleFunctor 0).hom.app B)⟦(q : ℤ)⟧' := by
  change Abelian.Ext.homAddEquiv (exactAdjunctionExtAddEquiv adj A B q x) = _
  simp [exactAdjunctionExtAddEquiv, Linear.homCongr_apply, Adjunction.homEquiv_unit]

/-- Naturality of the actual Ext adjunction in the coefficient object. -/
lemma exactAdjunctionExtAddEquiv_naturality_right (A : C) {B B' : D} (q : ℕ)
    (x : Abelian.Ext (L.obj A) B q) (φ : B ⟶ B') :
    exactAdjunctionExtAddEquiv adj A B' q (x.comp (Abelian.Ext.mk₀ φ) (add_zero q)) =
      (exactAdjunctionExtAddEquiv adj A B q x).comp
        (Abelian.Ext.mk₀ (R.map φ)) (add_zero q) := by
  apply Abelian.Ext.homAddEquiv.injective
  change (exactAdjunctionExtAddEquiv adj A B' q
    (x.comp (Abelian.Ext.mk₀ φ) (add_zero q))).hom =
      ((exactAdjunctionExtAddEquiv adj A B q x).comp
        (Abelian.Ext.mk₀ (R.map φ)) (add_zero q)).hom
  rw [exactAdjunctionExtAddEquiv_hom]
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀,
    exactAdjunctionExtAddEquiv_hom]
  have h := congrArg
    (fun k => (shiftFunctor (DerivedCategory C) (q : ℤ)).map k)
    ((R.mapDerivedCategorySingleFunctor 0).hom.naturality φ)
  dsimp only [Functor.comp_map] at h
  simp only [Functor.map_comp] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [Functor.commShiftIso_hom_naturality_assoc, h]

/-- Coefficient naturality for the inverse direction of the Ext adjunction. -/
lemma exactAdjunctionExtAddEquiv_symm_naturality_right (A : C) {B B' : D} (q : ℕ)
    (x : Abelian.Ext A (R.obj B) q) (φ : B ⟶ B') :
    (exactAdjunctionExtAddEquiv adj A B' q).symm
        (x.comp (Abelian.Ext.mk₀ (R.map φ)) (add_zero q)) =
      ((exactAdjunctionExtAddEquiv adj A B q).symm x).comp
        (Abelian.Ext.mk₀ φ) (add_zero q) := by
  apply (exactAdjunctionExtAddEquiv adj A B' q).injective
  rw [AddEquiv.apply_symm_apply, exactAdjunctionExtAddEquiv_naturality_right,
    AddEquiv.apply_symm_apply]

end ExactAdjunction

end ArithCoh.ClosedImmersion
