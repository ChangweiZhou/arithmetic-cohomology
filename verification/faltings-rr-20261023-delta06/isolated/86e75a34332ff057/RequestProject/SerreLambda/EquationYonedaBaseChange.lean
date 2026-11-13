module

public import RequestProject.SerreLambda.EquationYonedaNaturality
public import RequestProject.SerreLambda.ExtEquationLocalizationTop
public import RequestProject.SerreLambda.RegularSequenceAllCodimensions
public import RequestProject.SerreLambda.RegularSequenceAllCodimensionsContinuation
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Actual Yoneda classes under flat coefficient change

The exact scalar-extension functor is applied to the retained short exact
rows and their actual extension classes. The free-term, syzygy and terminal
functional comparisons are the previously constructed explicit ones.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory CategoryTheory.Pretriangulated

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

universe u
variable {B S : Type u} [CommRing B] [CommRing S]

section ExactFunctor

variable (F : ModuleCat.{u} B ⥤ ModuleCat.{u} S) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem equationExt_mapExactFunctor_mk₀ {X Y : ModuleCat.{u} B} (f : X ⟶ Y) :
    (Ext.mk₀ f).mapExactFunctor F = Ext.mk₀ (F.map f) := by
  unfold Ext.mapExactFunctor Ext.mk₀
  rw [LocalizerMorphism.smallShiftedHomMap_mk₀]
  congr 1
  exact NatIso.naturality_2 (F.mapCochainComplexSingleFunctor 0).symm f

private theorem equationExt_mapExactFunctor_comp
    {X Y Z : ModuleCat.{u} B} {a b c : ℕ} (α : Ext X Y a) (β : Ext Y Z b)
    (h : a + b = c) :
    (α.comp β h).mapExactFunctor F =
      (α.mapExactFunctor F).comp (β.mapExactFunctor F) h := by
  unfold Ext.mapExactFunctor Ext.comp
  exact (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
    (ComplexShape.up ℤ)).smallShiftedHomMap_comp
      ((F.mapCochainComplexSingleFunctor 0).app X)
      ((F.mapCochainComplexSingleFunctor 0).app Y)
      ((F.mapCochainComplexSingleFunctor 0).app Z) α β (by omega)

/-- This compatibility is used below for the actual retained resolution
rows. Its proof compares the genuine distinguished triangles, using the
same heart-vanishing uniqueness as short-exact-class naturality. -/
private theorem equationExt_mapExactFunctor_extClass
    {T : ShortComplex (ModuleCat.{u} B)} (hT : T.ShortExact) :
    hT.extClass.mapExactFunctor F = (hT.map_of_exact F).extClass := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} B)
  letI := HasDerivedCategory.standard (ModuleCat.{u} S)
  let G := F.mapDerivedCategory
  let e := F.mapDerivedCategorySingleFunctor 0
  let U := G.mapTriangle.obj hT.singleTriangle
  have hU : U ∈ distTriang (DerivedCategory (ModuleCat.{u} S)) :=
    G.map_distinguished _ hT.singleTriangle_distinguished
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism U
    (hT.map_of_exact F).singleTriangle hU
    (hT.map_of_exact F).singleTriangle_distinguished
    (e.hom.app T.X₁) (e.hom.app T.X₂) (by
      exact e.hom.naturality T.f)
  let c' : U.obj₃ ⟶ (hT.map_of_exact F).singleTriangle.obj₃ := e.hom.app T.X₃
  have hc : c = c' := by
    rw [← sub_eq_zero]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ U hU (c - c') (by
      rw [Preadditive.comp_sub, hc₁]
      exact sub_eq_zero.mpr (e.hom.naturality T.g).symm)
    rw [hg]
    have hgzero : g = 0 := by
      let e₁ : U.obj₁ ≅ (singleFunctor (ModuleCat.{u} S) 0).obj (F.obj T.X₁) := e.app T.X₁
      haveI : TStructure.t.IsLE U.obj₁ 0 :=
        TStructure.t.isLE_of_iso e₁.symm 0
      haveI : TStructure.t.IsLE (U.obj₁⟦(1 : ℤ)⟧) (-1) :=
        TStructure.t.isLE_shift _ 0 1 (-1)
      haveI : TStructure.t.IsGE (hT.map_of_exact F).singleTriangle.obj₃ 0 := by
        change TStructure.t.IsGE ((singleFunctor (ModuleCat.{u} S) 0).obj (F.obj T.X₃)) 0
        infer_instance
      exact TStructure.t.zero g (-1) 0
    rw [hgzero, comp_zero]
  rw [hc] at hc₂
  apply Ext.homEquiv.injective
  change (hT.extClass.mapExactFunctor F).hom = (hT.map_of_exact F).extClass.hom
  simp only [Ext.mapExactFunctor_hom, ShortComplex.ShortExact.extClass_hom]
  change e.inv.app T.X₃ ≫ U.mor₃ ≫ (e.hom.app T.X₁)⟦(1 : ℤ)⟧' =
    (hT.map_of_exact F).singleδ
  rw [hc₂]
  simp [c']

end ExactFunctor

instance equationExtendScalars_additive (ρ : B →+* S) :
    (ModuleCat.extendScalars.{u,u,u} ρ).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp [ModuleCat.ExtendScalars.map_tmul, TensorProduct.tmul_add]

/-- The existing `Ext.mapExactFunctor` for actual flat scalar extension.
Flatness supplies the exactness instance; no comparison class is postulated. -/
def equationExtExtendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {X Y : ModuleCat.{u} B} {q : ℕ} (e : Ext X Y q) :
    Ext ((ModuleCat.extendScalars.{u,u,u} ρ).obj X) ((ModuleCat.extendScalars.{u,u,u} ρ).obj Y) q := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  exact e.mapExactFunctor (ModuleCat.extendScalars.{u,u,u} ρ)

@[simp] theorem equationExtExtendScalars_mk₀ (ρ : B →+* S) (hρ : ρ.Flat)
    {X Y : ModuleCat.{u} B} (f : X ⟶ Y) :
    equationExtExtendScalars ρ hρ (Ext.mk₀ f) =
      Ext.mk₀ ((ModuleCat.extendScalars.{u,u,u} ρ).map f) := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  exact equationExt_mapExactFunctor_mk₀ (ModuleCat.extendScalars.{u,u,u} ρ) f

theorem equationExtExtendScalars_comp (ρ : B →+* S) (hρ : ρ.Flat)
    {X Y Z : ModuleCat.{u} B} {a b c : ℕ} (α : Ext X Y a) (β : Ext Y Z b)
    (h : a + b = c) :
    equationExtExtendScalars ρ hρ (α.comp β h) =
      (equationExtExtendScalars ρ hρ α).comp (equationExtExtendScalars ρ hρ β) h := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  exact equationExt_mapExactFunctor_comp (ModuleCat.extendScalars.{u,u,u} ρ) α β h

/-- Each actual retained short exact row has the expected Ext class after
flat coefficient change and the previously constructed syzygy identifications. -/
theorem equationResolutionRow_extClass_extendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f)
    (hg : RegularEquationFamily n (ρ ∘ f)) (q : ℕ) :
    (equationExtExtendScalars ρ hρ (equationResolutionRow_shortExact f hf q).extClass).comp
        (Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f (q + 1)).hom) (add_zero 1) =
      (Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f q).hom).comp
        (equationResolutionRow_shortExact (ρ ∘ f) hg q).extClass (zero_add 1) := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  unfold equationExtExtendScalars
  rw [equationExt_mapExactFunctor_extClass]
  exact ArithCoh.SheafCoh.extClass_naturality
    ((equationResolutionRow_shortExact f hf q).map_of_exact (ModuleCat.extendScalars.{u,u,u} ρ))
    (equationResolutionRow_shortExact (ρ ∘ f) hg q)
    (equationResolutionRowExtendScalarsIso ρ hρ f q).hom

/-- The complete retained Yoneda product commutes with actual flat scalar
extension, including its degree-zero starting point and every intervening row. -/
theorem equationExtension_extendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f)
    (hg : RegularEquationFamily n (ρ ∘ f)) (q : ℕ) :
    (equationExtExtendScalars ρ hρ (equationExtension f hf q)).comp
        (Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f q).hom) (add_zero q) =
      (Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f 0).hom).comp
        (equationExtension (ρ ∘ f) hg q) (zero_add q) := by
  induction q with
  | zero => simp [equationExtension]
  | succ q ih =>
    rw [equationExtension, equationExtExtendScalars_comp,
      Ext.comp_assoc_of_third_deg_zero,
      equationResolutionRow_extClass_extendScalars ρ hρ f hf hg,
      ← Ext.comp_assoc_of_second_deg_zero, ih]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)

/-- The normalized positive-codimension class has the actual terminal
functional square after applying the exact coefficient functor. -/
theorem equationTopExtGenerator_extendScalars_hom (ρ : B →+* S) (hρ : ρ.Flat)
    {k : ℕ} (f : Fin (k + 1) → B) (hf : RegularEquationFamily (k + 1) f)
    (hg : RegularEquationFamily (k + 1) (ρ ∘ f)) :
    (equationExtExtendScalars ρ hρ (equationTopExtGenerator f hf)).comp
        (Ext.mk₀ (equationTermExtendScalarsIso ρ 0 0).hom) (add_zero (k + 1)) =
      (Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f 0).hom).comp
        (equationTopExtGenerator (ρ ∘ f) hg) (zero_add (k + 1)) := by
  change (equationExtExtendScalars ρ hρ
      ((equationExtension f hf (k + 1)).comp
        (Ext.mk₀ (equationTopSyzygyHomEquiv f hf
          ((equationTopHomEquiv B (k + 1)).symm 1))) (add_zero (k + 1)))).comp
        (Ext.mk₀ (equationTermExtendScalarsIso ρ 0 0).hom) (add_zero (k + 1)) = _
  rw [equationExtExtendScalars_comp, equationExtExtendScalars_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    equationTopSyzygyFunctional_extendScalars ρ hρ f hf hg,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    equationExtension_extendScalars ρ hρ f hf hg,
    Ext.comp_assoc_of_third_deg_zero]
  rfl

/-- Transport along the actual quotient and coefficient identifications
sends the actual normalized top Ext generator to the normalized generator.
Regularity after flat base change is derived, not assumed. -/
theorem equationTopExtGenerator_extendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {k : ℕ} (f : Fin (k + 1) → B) (hf : RegularEquationFamily (k + 1) f) :
    ((Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f 0).inv).comp
        (equationExtExtendScalars ρ hρ (equationTopExtGenerator f hf))
        (zero_add (k + 1))).comp
      (Ext.mk₀ (equationTermExtendScalarsIso ρ 0 0).hom) (add_zero (k + 1)) =
      equationTopExtGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf) := by
  rw [Ext.comp_assoc_of_third_deg_zero,
    equationTopExtGenerator_extendScalars_hom ρ hρ f hf
      (equationFamily_regular_of_flat ρ hρ f hf),
    Ext.mk₀_comp_mk₀_assoc]
  simp

/-- The retained augmentation provides the same scalar compatibility in
codimension zero; no positive-codimension row is invented for this branch. -/
theorem equationZeroFunctional_extendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    (f : Fin 0 → B) :
    (ModuleCat.extendScalars.{u,u,u} ρ).map
        (ModuleCat.ofHom (zeroEquationQuotientEquiv f).toLinearMap) ≫
      (equationTermExtendScalarsIso ρ 0 0).hom =
    (equationSyzygyExtendScalarsIso ρ hρ f 0).hom ≫
      ModuleCat.ofHom (zeroEquationQuotientEquiv (ρ ∘ f)).toLinearMap := by
  have hB : equationResolutionProjection f 0 ≫
      ModuleCat.ofHom (zeroEquationQuotientEquiv f).toLinearMap = 𝟙 (ModuleCat.of B B) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have hS : equationResolutionProjection (ρ ∘ f) 0 ≫
      ModuleCat.ofHom (zeroEquationQuotientEquiv (ρ ∘ f)).toLinearMap =
      𝟙 (ModuleCat.of S S) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  letI : Epi (equationResolutionProjection f 0) :=
    (ModuleCat.epi_iff_surjective _).2 (equationAugmentation_surjective f)
  apply (cancel_epi ((ModuleCat.extendScalars.{u,u,u} ρ).map
    (equationResolutionProjection f 0))).1
  have hid := (ModuleCat.extendScalars.{u,u,u} ρ).map_id (ModuleCat.of B B)
  erw [← Functor.map_comp_assoc, hB, hid, Category.id_comp,
    ← Category.assoc, equationSyzygyExtendScalarsIso_projection ρ hρ f 0,
    Category.assoc, hS, Category.comp_id]

/-- Actual normalized top Ext generator compatibility in every codimension,
including the genuine quotient-by-zero `Ext⁰` branch. -/
theorem equationExtTopGenerator_extendScalars (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f) :
    ((Ext.mk₀ (equationSyzygyExtendScalarsIso ρ hρ f 0).inv).comp
        (equationExtExtendScalars ρ hρ (equationExtTopGenerator f hf))
        (zero_add n)).comp
      (Ext.mk₀ (equationTermExtendScalarsIso ρ 0 0).hom) (add_zero n) =
      equationExtTopGenerator (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf) := by
  cases n with
  | zero =>
    simp only [equationExtTopGenerator, equationZeroExtGenerator,
      equationExtExtendScalars_mk₀, Ext.mk₀_comp_mk₀]
    rw [Category.assoc, equationZeroFunctional_extendScalars ρ hρ f]
    simp
  | succ k => exact equationTopExtGenerator_extendScalars ρ hρ f hf

end ArithCoh.SerreLambda
