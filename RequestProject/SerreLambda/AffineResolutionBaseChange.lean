module

public import RequestProject.SerreLambda.AffineResolutionExt
public import RequestProject.SerreLambda.EquationYonedaBaseChange

/-!
# Flat scalar extension of actual affine projective resolutions

The resolution below is the existing `CategoryTheory.Functor.mapProjectiveResolution`.
Projectivity is supplied by the actual extension/restriction adjunction,
and flatness supplies exactness.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex HomComplex

namespace ArithCoh.SerreLambda

universe u
variable {B S : Type u} [CommRing B] [CommRing S]

instance equationExtendScalars_preservesProjectiveObjects (ρ : B →+* S) :
    (ModuleCat.extendScalars.{u,u,u} ρ).PreservesProjectiveObjects :=
  CategoryTheory.Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (ModuleCat.extendRestrictScalarsAdj ρ)

/-- Flat scalar extension of the original resolution, using the standard
functorial projective-resolution construction. -/
def affineResolutionExtendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) :
    ProjectiveResolution ((ModuleCat.extendScalars.{u,u,u} ρ).obj X) := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  exact (ModuleCat.extendScalars.{u,u,u} ρ).mapProjectiveResolution P

@[simp] theorem affineResolutionExtendScalars_complex (ρ : B →+* S) (hρ : ρ.Flat)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) :
    (affineResolutionExtendScalars ρ hρ P).complex =
      ((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.down ℕ)).obj
        P.complex := rfl

@[simp] theorem affineResolutionExtendScalars_π_f_zero
    (ρ : B →+* S) (hρ : ρ.Flat)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) :
    (affineResolutionExtendScalars ρ hρ P).π.f 0 =
      (ModuleCat.extendScalars.{u,u,u} ρ).map (P.π.f 0) := by
  simp [affineResolutionExtendScalars, CategoryTheory.Functor.mapProjectiveResolution,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, CategoryTheory.Functor.map_id]

/-- The actual mapped cocycle condition. -/
theorem affineResolutionExtendScalars_closed (ρ : B →+* S) (hρ : ρ.Flat)
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    (affineResolutionExtendScalars ρ hρ P).complex.d (q + 1) q ≫
      (ModuleCat.extendScalars.{u,u,u} ρ).map f = 0 := by
  change (ModuleCat.extendScalars.{u,u,u} ρ).map (P.complex.d (q + 1) q) ≫
    (ModuleCat.extendScalars.{u,u,u} ρ).map f = 0
  rw [← CategoryTheory.Functor.map_comp, hf, CategoryTheory.Functor.map_zero]

def affineResolutionExtendScalars_cochainXIsoAux (ρ : B →+* S)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) (i : Option ℕ) :
    HomologicalComplex.extend.X
        (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.down ℕ)).obj
          P.complex) i ≅
      (ModuleCat.extendScalars.{u,u,u} ρ).obj
        (HomologicalComplex.extend.X P.complex i) :=
  match i with
  | some _ => Iso.refl _
  | none => ((ModuleCat.extendScalars.{u,u,u} ρ).mapZeroObject).symm

theorem affineResolutionExtendScalars_cochainXIsoAux_d (ρ : B →+* S)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) (i j : Option ℕ) :
    (affineResolutionExtendScalars_cochainXIsoAux ρ P i).hom ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).map
          (HomologicalComplex.extend.d P.complex i j) =
      HomologicalComplex.extend.d
          (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.down ℕ)).obj
            P.complex) i j ≫
        (affineResolutionExtendScalars_cochainXIsoAux ρ P j).hom := by
  cases i <;> cases j <;>
    simp [affineResolutionExtendScalars_cochainXIsoAux,
      HomologicalComplex.extend.d]

/-- The concrete interchange between extending the mapped ℕ-resolution by
zero and mapping its ℤ-cochain extension. -/
def affineResolutionExtendScalars_cochainIso (ρ : B →+* S) (hρ : ρ.Flat)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) :
    (affineResolutionExtendScalars ρ hρ P).cochainComplex ≅
      ((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).obj
        P.cochainComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => affineResolutionExtendScalars_cochainXIsoAux ρ P
      (ComplexShape.embeddingDownNat.r i))
    (fun i j _ => affineResolutionExtendScalars_cochainXIsoAux_d ρ P
      (ComplexShape.embeddingDownNat.r i) (ComplexShape.embeddingDownNat.r j))

theorem affineResolutionExtendScalars_cochainXIsoAux_hom_comp
    (ρ : B →+* S) {X : ModuleCat.{u} B} (P : ProjectiveResolution X)
    (i : Option ℕ) (q : ℕ) (hi : i = some q) :
    (affineResolutionExtendScalars_cochainXIsoAux ρ P i).hom ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).map
          (HomologicalComplex.extend.XIso P.complex hi).hom =
      (HomologicalComplex.extend.XIso
        (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.down ℕ)).obj
          P.complex) hi).hom := by
  subst hi
  simp [affineResolutionExtendScalars_cochainXIsoAux,
    HomologicalComplex.extend.XIso]

@[reassoc]
theorem affineResolutionExtendScalars_cochainIso_hom_f (ρ : B →+* S) (hρ : ρ.Flat)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) (q : ℕ) :
    (affineResolutionExtendScalars_cochainIso ρ hρ P).hom.f (-q) ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).map
          (P.cochainComplexXIso (-q) q rfl).hom =
      ((affineResolutionExtendScalars ρ hρ P).cochainComplexXIso (-q) q rfl).hom :=
  affineResolutionExtendScalars_cochainXIsoAux_hom_comp ρ P _ q
    (ComplexShape.embeddingDownNat.r_eq_some rfl)

@[reassoc]
theorem affineResolutionExtendScalars_cochainIso_hom_comp_π'
    (ρ : B →+* S) (hρ : ρ.Flat)
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) :
    (affineResolutionExtendScalars_cochainIso ρ hρ P).hom ≫
        ((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map P.π' ≫
        ((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app X =
      (affineResolutionExtendScalars ρ hρ P).π' := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, CategoryTheory.Functor.mapHomologicalComplex_map_f,
    ProjectiveResolution.π'_f_zero, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.assoc]
  have hc := affineResolutionExtendScalars_cochainIso_hom_f ρ hρ P 0
  change (affineResolutionExtendScalars_cochainIso ρ hρ P).hom.f 0 ≫
      (ModuleCat.extendScalars.{u,u,u} ρ).map (P.cochainComplexXIso 0 0 rfl).hom =
    ((affineResolutionExtendScalars ρ hρ P).cochainComplexXIso 0 0 rfl).hom at hc
  rw [reassoc_of% hc]
  simp [affineResolutionExtendScalars, CategoryTheory.Functor.mapProjectiveResolution,
    ChainComplex.single₀, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, CategoryTheory.Functor.map_id, Category.comp_id]
  change (ModuleCat.extendScalars.{u,u,u} ρ).map (P.π.f 0) ≫
      (ModuleCat.extendScalars.{u,u,u} ρ).map (𝟙 X) ≫
      𝟙 ((ModuleCat.extendScalars.{u,u,u} ρ).obj X) =
    (ModuleCat.extendScalars.{u,u,u} ρ).map (P.π.f 0) ≫
      𝟙 ((ModuleCat.extendScalars.{u,u,u} ρ).obj X)
  rw [(ModuleCat.extendScalars.{u,u,u} ρ).map_id X]
  cat_disch

/-- The literal shifted cochain morphism used by `ProjectiveResolution.extMk`. -/
def affineResolutionExtRepresentative
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    P.cochainComplex ⟶ ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj W)⟦(q : ℤ)⟧ :=
  Cocycle.equivHomShift.symm
    (Cocycle.toSingleMk ((P.cochainComplexXIso (-q) q rfl).hom ≫ f)
      (by simp) (-(q + 1 : ℕ)) (by omega)
      (by
        rw [P.cochainComplex_d _ _ (q + 1) q rfl rfl]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, hf, comp_zero]))

/-- Only the actual degree `-q` component survives in the representative. -/
@[reassoc]
theorem affineResolutionExtRepresentative_f
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    (affineResolutionExtRepresentative P f hf).f (-q) ≫
        (((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj W).shiftFunctorObjXIso
          (q : ℤ) (-q) 0 (by simp)).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 W).hom =
      (P.cochainComplexXIso (-q) q rfl).hom ≫ f := by
  simp only [affineResolutionExtRepresentative, Cocycle.equivHomShift_symm_apply,
    Cocycle.homOf_f, Cocycle.rightShift_coe, Cocycle.toSingleMk_coe]
  rw [Cochain.rightShift_v _ _ _ _ _ _ _ 0 (by simp), Cochain.toSingleMk_v]
  simp

theorem affineResolutionExtendScalars_XIsoOfEq_hom (ρ : B →+* S)
    (K : CochainComplex (ModuleCat.{u} B) ℤ) {i j : ℤ} (h : i = j) :
    ((((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).obj K).XIsoOfEq h).hom =
      (ModuleCat.extendScalars.{u,u,u} ρ).map (K.XIsoOfEq h).hom := by
  subst h
  simp [HomologicalComplex.XIsoOfEq, CategoryTheory.Functor.map_id]

/-- Componentwise preservation of the exact cocycle used by `extMk`. -/
theorem affineResolutionExtRepresentative_extendScalars
    (ρ : B →+* S) (hρ : ρ.Flat)
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    (affineResolutionExtendScalars_cochainIso ρ hρ P).hom ≫
        ShiftedHom.map (affineResolutionExtRepresentative P f hf)
          ((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)) ≫
        (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app W)
          ⟦(q : ℤ)⟧' =
      affineResolutionExtRepresentative (affineResolutionExtendScalars ρ hρ P)
        ((ModuleCat.extendScalars.{u,u,u} ρ).map f)
        (affineResolutionExtendScalars_closed ρ hρ P f hf) := by
  ext i : 1
  by_cases hi : i = -(q : ℤ)
  · subst i
    apply (cancel_mono
      ((((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj
          ((ModuleCat.extendScalars.{u,u,u} ρ).obj W)).shiftFunctorObjXIso
            (q : ℤ) (-q) 0 (by simp)).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          ((ModuleCat.extendScalars.{u,u,u} ρ).obj W)).hom)).1
    simp only [Category.assoc, affineResolutionExtRepresentative_f]
    simp only [HomologicalComplex.comp_f, ShiftedHom.map,
      CategoryTheory.Functor.mapHomologicalComplex_map_f,
      CategoryTheory.Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      CochainComplex.shiftFunctor_map_f', Category.id_comp, Category.comp_id,
      Category.assoc, CochainComplex.shiftFunctorObjXIso]
    have ht := HomologicalComplex.XIsoOfEq_hom_naturality
      (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app W)
      (show -(q : ℤ) + q = 0 by simp)
    rw [reassoc_of% ht, affineResolutionExtendScalars_XIsoOfEq_hom,
      CategoryTheory.Functor.mapCochainComplexSingleFunctor,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← CategoryTheory.Functor.map_comp_assoc]
    have hr := affineResolutionExtRepresentative_f P f hf
    dsimp only [CochainComplex.shiftFunctorObjXIso] at hr
    have hpack {U V T Z : ModuleCat.{u} B} {A : ModuleCat.{u} S}
        (a : A ⟶ (ModuleCat.extendScalars.{u,u,u} ρ).obj U)
        (r : U ⟶ V) (g : V ⟶ T) (h : T ⟶ Z) :
        a ≫ (ModuleCat.extendScalars.{u,u,u} ρ).map r ≫
            𝟙 ((ModuleCat.extendScalars.{u,u,u} ρ).obj V) ≫
            (ModuleCat.extendScalars.{u,u,u} ρ).map g ≫
            (ModuleCat.extendScalars.{u,u,u} ρ).map h =
          a ≫ (ModuleCat.extendScalars.{u,u,u} ρ).map (r ≫ g ≫ h) := by
      simp [CategoryTheory.Functor.map_comp]
    calc
      _ = (affineResolutionExtendScalars_cochainIso ρ hρ P).hom.f (-q) ≫
          (ModuleCat.extendScalars.{u,u,u} ρ).map
            ((affineResolutionExtRepresentative P f hf).f (-q) ≫
              (((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj W).XIsoOfEq
                (show -(q : ℤ) + q = 0 by simp)).hom ≫
              (HomologicalComplex.singleObjXSelf (.up ℤ) 0 W).hom) := hpack _ _ _ _
      _ = _ := by
        rw [hr, CategoryTheory.Functor.map_comp,
          affineResolutionExtendScalars_cochainIso_hom_f_assoc]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      ((ModuleCat.extendScalars.{u,u,u} ρ).obj W) (i + q) (by omega)).eq_of_tgt _ _

/-- The existing `extMk_hom` formula with the literal representative named,
so later functoriality calculations do not unfold the Hom-complex constructor. -/
theorem affineResolutionExtRepresentative_hom
    [HasDerivedCategory (ModuleCat.{u} B)]
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    (P.extMk f (q + 1) rfl hf).hom =
      inv (DerivedCategory.Q.map P.π') ≫
        ShiftedHom.map (affineResolutionExtRepresentative P f hf) DerivedCategory.Q := by
  rw [ProjectiveResolution.extMk_hom]
  simp [affineResolutionExtRepresentative, ShiftedHom.mk₀_comp,
    ShiftedHom.comp_mk₀, DerivedCategory.singleFunctorIsoCompQ, CategoryTheory.Functor.map_id]
  change ShiftedHom.map (affineResolutionExtRepresentative P f hf) DerivedCategory.Q ≫
      (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (q : ℤ)).map
        (𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj W)) =
    ShiftedHom.map (affineResolutionExtRepresentative P f hf) DerivedCategory.Q
  exact (congrArg
    (fun a => ShiftedHom.map (affineResolutionExtRepresentative P f hf) DerivedCategory.Q ≫ a)
    ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} B)) (q : ℤ)).map_id _)).trans
      (Category.comp_id _)

section DerivedComparison

variable (ρ : B →+* S)
  [PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ)]
  [HasDerivedCategory (ModuleCat.{u} B)] [HasDerivedCategory (ModuleCat.{u} S)]


/-- Shifted naturality of the existing derived comparison, kept opaque at
the eventual concrete `extMk` application. -/
theorem affineResolutionExtendScalars_shifted_map_factors
    {K L : CochainComplex (ModuleCat.{u} B) ℤ} {q : ℤ} (r : K ⟶ L⟦q⟧) :
    (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.hom.app K ≫
        ShiftedHom.map (ShiftedHom.map r ((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)))
          DerivedCategory.Q =
      ShiftedHom.map (ShiftedHom.map r DerivedCategory.Q) (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory ≫
        ((ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.hom.app L)⟦q⟧' := by
  rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
  dsimp only [ShiftedHom.map]
  rw [← NatTrans.naturality_assoc, ← NatTrans.shift_app_comm]
  simp only [Category.assoc]

/-- The inverse of the literal mapped augmentation under the existing
factorization of the derived functor. -/
theorem affineResolutionExtendScalars_inverse_π_factors
    {X : ModuleCat.{u} B} (P : ProjectiveResolution X) :
    (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj X) ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory.map (inv (DerivedCategory.Q.map P.π')) ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.hom.app P.cochainComplex =
      inv (DerivedCategory.Q.map (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map P.π')) := by
  apply IsIso.eq_inv_of_hom_inv_id
  have h := (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.inv.naturality P.π'
  change DerivedCategory.Q.map (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map P.π') ≫
      (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.inv.app _ =
    (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.inv.app _ ≫ (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory.map (DerivedCategory.Q.map P.π') at h
  calc
    _ = (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.inv.app P.cochainComplex ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory.map (DerivedCategory.Q.map P.π') ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory.map (inv (DerivedCategory.Q.map P.π')) ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.hom.app P.cochainComplex := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory.map (inv (DerivedCategory.Q.map P.π')) ≫
          (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.hom.app P.cochainComplex) h
    _ = 𝟙 _ := by
      simp [← CategoryTheory.Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

 theorem affineResolutionExtendScalars_single_inv (X : ModuleCat.{u} B) :
    ((ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategorySingleFunctor 0).inv.app X =
      DerivedCategory.Q.map (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).inv.app X) ≫
        (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj X) := by
  simp [CategoryTheory.Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ,
    CategoryTheory.Functor.mapCochainComplexSingleFunctor, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  exact Category.id_comp _

 theorem affineResolutionExtendScalars_single_hom (X : ModuleCat.{u} B) :
    ((ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategorySingleFunctor 0).hom.app X =
      (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj X) ≫
        DerivedCategory.Q.map (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app X) := by
  simp [CategoryTheory.Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ,
    CategoryTheory.Functor.mapCochainComplexSingleFunctor, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  have hid {Y Z T : DerivedCategory (ModuleCat.{u} S)} (a : Y ⟶ Z) (b : Z ⟶ T) :
      𝟙 Y ≫ a ≫ b ≫ 𝟙 T = a ≫ b := by simp
  exact hid _ _

/-- The mapped Ext class is the roof with the actual mapped augmentation and
actual mapped representing morphism. -/
theorem affineResolutionExtRepresentative_mapExactFunctor_hom
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    ((P.extMk f (q + 1) rfl hf).mapExactFunctor (ModuleCat.extendScalars.{u,u,u} ρ)).hom =
      inv (DerivedCategory.Q.map
        (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map P.π' ≫
          ((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app X)) ≫
      ShiftedHom.map (ShiftedHom.map (affineResolutionExtRepresentative P f hf)
        ((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ))) DerivedCategory.Q ≫
      (DerivedCategory.Q.map (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app W))⟦(q : ℤ)⟧' := by
  rw [Ext.mapExactFunctor_hom, affineResolutionExtRepresentative_hom]
  have hm : ShiftedHom.map
      (inv (DerivedCategory.Q.map P.π') ≫
        ShiftedHom.map (affineResolutionExtRepresentative P f hf) DerivedCategory.Q)
      (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory =
    (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory.map (inv (DerivedCategory.Q.map P.π')) ≫
      ShiftedHom.map (ShiftedHom.map (affineResolutionExtRepresentative P f hf)
        DerivedCategory.Q) (ModuleCat.extendScalars.{u,u,u} ρ).mapDerivedCategory := by
    simp only [ShiftedHom.map, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hm, affineResolutionExtendScalars_single_inv,
    affineResolutionExtendScalars_single_hom, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (affineResolutionExtendScalars_shifted_map_factors ρ
    (affineResolutionExtRepresentative P f hf)),
    reassoc_of% (affineResolutionExtendScalars_inverse_π_factors ρ P)]
  apply (cancel_epi (DerivedCategory.Q.map
    (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map P.π' ≫
      ((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app X))).1
  rw [IsIso.hom_inv_id_assoc]
  rw [CategoryTheory.Functor.map_comp]
  have hs := congrArg DerivedCategory.Q.map
    (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom_inv_id_app X)
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hs
  simp only [Category.assoc]
  rw [reassoc_of% hs]
  simp only [Category.id_comp, IsIso.hom_inv_id_assoc]

end DerivedComparison

/-- Exact scalar extension of the class represented by an actual closed
morphism in the original resolution. -/
theorem equationExtExtendScalars_extMk (ρ : B →+* S) (hρ : ρ.Flat)
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X) {q : ℕ}
    (f : P.complex.X q ⟶ W) (hf : P.complex.d (q + 1) q ≫ f = 0) :
    equationExtExtendScalars ρ hρ (P.extMk f (q + 1) rfl hf) =
      (affineResolutionExtendScalars ρ hρ P).extMk
        ((ModuleCat.extendScalars.{u,u,u} ρ).map f) (q + 1) rfl
        (affineResolutionExtendScalars_closed ρ hρ P f hf) := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  letI := HasDerivedCategory.standard (ModuleCat.{u} B)
  letI := HasDerivedCategory.standard (ModuleCat.{u} S)
  apply Ext.homEquiv.injective
  change (Ext.mapExactFunctor (ModuleCat.extendScalars.{u,u,u} ρ)
      (P.extMk f (q + 1) rfl hf)).hom =
    ((affineResolutionExtendScalars ρ hρ P).extMk
      ((ModuleCat.extendScalars.{u,u,u} ρ).map f) (q + 1) rfl
      (affineResolutionExtendScalars_closed ρ hρ P f hf)).hom
  rw [affineResolutionExtRepresentative_mapExactFunctor_hom,
    affineResolutionExtRepresentative_hom]
  apply (cancel_epi (DerivedCategory.Q.map
    (affineResolutionExtendScalars ρ hρ P).π')).1
  rw [IsIso.hom_inv_id_assoc]
  have hp : DerivedCategory.Q.map (affineResolutionExtendScalars ρ hρ P).π' =
      DerivedCategory.Q.map (affineResolutionExtendScalars_cochainIso ρ hρ P).hom ≫
        DerivedCategory.Q.map
          (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map P.π' ≫
            ((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app X) := by
    simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
      congrArg DerivedCategory.Q.map
        (affineResolutionExtendScalars_cochainIso_hom_comp_π' ρ hρ P).symm
  rw [hp]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← affineResolutionExtRepresentative_extendScalars ρ hρ P f hf]
  simp only [ShiftedHom.map, CategoryTheory.Functor.map_comp, Category.assoc,
    CategoryTheory.Functor.commShiftIso_hom_naturality]
  simpa only [Category.assoc] using congrArg
    (fun k => DerivedCategory.Q.map (affineResolutionExtendScalars_cochainIso ρ hρ P).hom ≫
      DerivedCategory.Q.map
        (((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).map
          (affineResolutionExtRepresentative P f hf)) ≫
      DerivedCategory.Q.map
        ((((ModuleCat.extendScalars.{u,u,u} ρ).mapHomologicalComplex (.up ℤ)).commShiftIso
          (q : ℤ)).hom.app ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj W)) ≫ k)
    (DerivedCategory.Q.commShiftIso_hom_naturality
      (((ModuleCat.extendScalars.{u,u,u} ρ).mapCochainComplexSingleFunctor 0).hom.app W) (q : ℤ)).symm

/-- A literal comparison of mapped projective resolutions and a literal
terminal square give the corresponding two-variable naturality of Ext classes. -/
theorem equationExtExtendScalars_extMk_naturality
    (ρ : B →+* S) (hρ : ρ.Flat)
    {X W : ModuleCat.{u} B} (P : ProjectiveResolution X)
    {X' W' : ModuleCat.{u} S} (P' : ProjectiveResolution X')
    (eM : (ModuleCat.extendScalars.{u,u,u} ρ).obj X ⟶ X')
    (κ : (affineResolutionExtendScalars ρ hρ P).complex ⟶ P'.complex)
    (hκ : κ.f 0 ≫ P'.π.f 0 =
      (ModuleCat.extendScalars.{u,u,u} ρ).map (P.π.f 0) ≫ eM)
    (β : (ModuleCat.extendScalars.{u,u,u} ρ).obj W ⟶ W')
    {q : ℕ} (f : P.complex.X q ⟶ W) (f' : P'.complex.X q ⟶ W')
    (hf : P.complex.d (q + 1) q ≫ f = 0)
    (hf' : P'.complex.d (q + 1) q ≫ f' = 0)
    (hterminal : κ.f q ≫ f' = (ModuleCat.extendScalars.{u,u,u} ρ).map f ≫ β) :
    (Ext.mk₀ eM).comp (P'.extMk f' (q + 1) rfl hf') (zero_add q) =
      (equationExtExtendScalars ρ hρ (P.extMk f (q + 1) rfl hf)).comp
        (Ext.mk₀ β) (add_zero q) := by
  let φ : ProjectiveResolution.Hom (affineResolutionExtendScalars ρ hρ P) P' eM :=
    { hom := κ, hom_f_zero_comp_π_f_zero := by simpa using hκ }
  rw [ProjectiveResolution.mk₀_comp_extMk f' (q + 1) rfl hf' φ,
    equationExtExtendScalars_extMk, ProjectiveResolution.extMk_comp_mk₀]
  dsimp [φ]
  congr 1

end ArithCoh.SerreLambda
