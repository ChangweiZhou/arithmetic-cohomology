import FaltingsRROriginalQuotientDefinitions
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.DRR.Divisor.SheafLinearH0ExactLESCompatible
import RequestProject.TwistGeneration.KernelSequences

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda

namespace ArithCoh.Faltings.RiemannRochConstruction
/-- The same local sheafification/abelian instances used by DerivedTransport,
restored here because that owner's local instances are not exported. -/
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}))

/-- Instantiate the existing standard localization on the actual sheaf category,
including the concrete carrier spelling produced by `abelianKernelSequence`. -/
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/- CHECKED COMPONENT SOURCE downstream insertion fragment, checked, but not a completed δ
square. Place after the actual quotient/support map owner is imported, inside
ArithCoh.Faltings.RiemannRochConstruction with the same C σ variables.
This normalizes ONLY the original support insertion extension under the actual
complexFibreDirectIso pushforward. There is no κ-IsIso hypothesis. -/

open CategoryTheory.Abelian DerivedCategory CategoryTheory.Pretriangulated
open ArithCoh.DRR.Divisor

/-- The extension class of the literal original complex support insertion is
carried by the actual iso pushforward to that same pushed short exact sequence.
The only uniqueness step is the existing negative-degree vanishing used by
extClass_naturality, applied to these concrete distinguished triangles. -/
private theorem arithmeticOriginalIsoPushforward_extClass
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let q := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
    let S := ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
    let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
    let i := (complexFibreDirectIso C σ).hom
    let R : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
    letI : PreservesLimits R :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
    letI : R.Additive := Functor.additive_of_preserves_binary_products R
    letI : PreservesFiniteColimits R :=
      pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
    hS.extClass.mapExactFunctor R = (hS.map_of_exact R).extClass := by
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
  let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  let i := (complexFibreDirectIso C σ).hom
  let R : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
  letI : PreservesLimits R :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : PreservesFiniteColimits R :=
    pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
  letI : HasDerivedCategory.{1} ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
  letI : HasDerivedCategory.{1} ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
  let hR := hS.map_of_exact R
  let F := R.mapDerivedCategory
  let e := R.mapDerivedCategorySingleFunctor 0
  let T := Triangle.mk
    ((singleFunctor _ 0).map (R.map S.f))
    ((singleFunctor _ 0).map (R.map S.g))
    (hS.extClass.mapExactFunctor R).hom
  have eT : T ≅ F.mapTriangle.obj hS.singleTriangle := by
    refine Triangle.isoMk _ _ (e.app S.X₁).symm (e.app S.X₂).symm
      (e.app S.X₃).symm ?_ ?_ ?_
    · simpa only [T, Functor.mapTriangle_obj, Triangle.mk_mor₁,
        ShortComplex.ShortExact.singleTriangle_mor₁, Functor.comp_map]
        using e.inv.naturality S.f
    · simpa only [T, Functor.mapTriangle_obj, Triangle.mk_mor₂,
        ShortComplex.ShortExact.singleTriangle_mor₂, Functor.comp_map]
        using e.inv.naturality S.g
    · simp only [T, Triangle.mk_mor₃, Functor.mapTriangle_obj,
        ShortComplex.ShortExact.singleTriangle_mor₃,
        Ext.mapExactFunctor_hom, ShortComplex.ShortExact.extClass_hom,
        ShiftedHom.map, Iso.symm_hom, Category.assoc]
      have hs : (shiftFunctor
          (DerivedCategory ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}))
          (1 : ℤ)).map (e.hom.app S.X₁) ≫
            (shiftFunctor
              (DerivedCategory ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}))
              (1 : ℤ)).map (e.inv.app S.X₁) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id_app,
          CategoryTheory.Functor.map_id]
      dsimp only [e, F, Iso.app_inv, TopCat.Sheaf,
        AlgebraicGeometry.LocallyRingedSpace.toTopCat] at hs ⊢
      simpa only [Int.natCast_one, CategoryTheory.Functor.comp_obj,
        ShortComplex.ShortExact.singleTriangle, Triangle.mk_obj₁,
        Category.assoc, hs, Category.comp_id]
  have hT := isomorphic_distinguished _ (F.map_distinguished _ hS.singleTriangle_distinguished)
    _ eT
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism
    T hR.singleTriangle hT hR.singleTriangle_distinguished (𝟙 _) (𝟙 _) (by simp [T])
  have hc : c = 𝟙 _ := by
    rw [← sub_eq_zero]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hT (c - 𝟙 _) (by
      simp only [Preadditive.comp_sub, hc₁, Category.id_comp, Category.comp_id]
      change (singleFunctor _ 0).map (R.map S.g) -
        (singleFunctor _ 0).map (R.map S.g) = 0
      exact sub_self _)
    rw [hg]
    have hz : g = 0 := by
      haveI : TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (-1) := by
        change TStructure.t.IsLE (((singleFunctor _ 0).obj (R.obj S.X₁))⟦(1 : ℤ)⟧) (-1)
        exact TStructure.t.isLE_shift _ 0 1 (-1)
      haveI : TStructure.t.IsGE hR.singleTriangle.obj₃ 0 := by
        change TStructure.t.IsGE ((singleFunctor _ 0).obj (R.obj S.X₃)) 0
        infer_instance
      exact TStructure.t.zero g (-1) 0
    rw [hz, comp_zero]
  subst c
  apply Ext.homAddEquiv.injective
  change (hS.extClass.mapExactFunctor R).hom = hR.extClass.hom
  rw [ShortComplex.ShortExact.extClass_hom]
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at hc₂
  exact hc₂

/- The following checked component declarations perform the degree-zero/degree-one product
calculation and then the fixed free-Yoneda precomposition. Whole-source current454 and importing audit456 passed. -/

/-- The actual degree-zero/degree-one Ext product for the iso adjunction and
this original support extension. The mapped class is fixed by the preceding
actual-row normalization, not supplied as a compatibility hypothesis. -/
private theorem arithmeticOriginalIsoAdjunction_connecting_product
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let q := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
    let S := ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
    let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
    let i := (complexFibreDirectIso C σ).hom
    let L : (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pullback AddCommGrpCat.{0} i.base
    let R : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
    letI : PreservesFiniteLimits L := pullbackAb_preservesFiniteLimits i.base
    letI : L.Additive := Functor.additive_of_preserves_binary_products L
    letI : PreservesLimits R :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
    letI : R.Additive := Functor.additive_of_preserves_binary_products R
    letI : PreservesFiniteColimits R :=
      pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
    letI : HasDerivedCategory.{1} ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory.{1} ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
    let adj : L ⊣ R := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base
    let A := freeYoneda (_root_.Opens.grothendieckTopology (directComplexFibre C σ)) ⊤
    ∀ x : Ext (L.obj A) S.X₃ 0,
      exactAdjunctionExtAddEquiv adj A S.X₁ 1
          (x.comp hS.extClass (zero_add 1)) =
        (exactAdjunctionExtAddEquiv adj A S.X₃ 0 x).comp
          (hS.map_of_exact R).extClass (zero_add 1) := by
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
  let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  let i := (complexFibreDirectIso C σ).hom
  let L : (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pullback AddCommGrpCat.{0} i.base
  let R : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
  letI : PreservesFiniteLimits L := pullbackAb_preservesFiniteLimits i.base
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  letI : PreservesLimits R :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : PreservesFiniteColimits R :=
    pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
  letI : HasDerivedCategory.{1} ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
  letI : HasDerivedCategory.{1} ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
  let adj : L ⊣ R := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base
  let A := freeYoneda (_root_.Opens.grothendieckTopology (directComplexFibre C σ)) ⊤
  let F := R.mapDerivedCategory
  let e := R.mapDerivedCategorySingleFunctor 0
  let α := (exactAdjunctionOnDerived adj).unit.app ((singleFunctor _ 0).obj A) ≫
    F.map ((L.mapDerivedCategorySingleFunctor 0).hom.app A)
  dsimp only
  intro x
  have hform (B : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0})
      (n : ℕ) (y : Ext (L.obj A) B n) :
      (exactAdjunctionExtAddEquiv adj A B n y).hom =
        (ShiftedHom.mk₀ (0 : ℤ) rfl α).comp (c := (n : ℤ))
          ((y.hom.map F).comp (c := (n : ℤ))
            (ShiftedHom.mk₀ (0 : ℤ) rfl (e.hom.app B)) (zero_add (n : ℤ)))
          (add_zero (n : ℤ)) := by
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    simp only [exactAdjunctionExtAddEquiv_hom, α, F, e, ShiftedHom.map,
      Functor.map_comp, Category.assoc]
  have hmap : (hS.extClass.mapExactFunctor R).hom =
      (ShiftedHom.mk₀ (0 : ℤ) rfl (e.inv.app S.X₃)).comp (c := (1 : ℤ))
        ((hS.extClass.hom.map F).comp (c := (1 : ℤ))
          (ShiftedHom.mk₀ (0 : ℤ) rfl (e.hom.app S.X₁)) (zero_add (1 : ℤ)))
        (add_zero (1 : ℤ)) := by
    dsimp only [F, e]
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Ext.mapExactFunctor_hom]
    rfl
  rw [← arithmeticOriginalIsoPushforward_extClass C σ E N hN]
  apply Ext.homAddEquiv.injective
  change (exactAdjunctionExtAddEquiv adj A S.X₁ 1
      (x.comp hS.extClass (zero_add 1))).hom =
    ((exactAdjunctionExtAddEquiv adj A S.X₃ 0 x).comp
      (hS.extClass.mapExactFunctor R) (zero_add 1)).hom
  simp only [Ext.comp_hom, hform, hmap, ShiftedHom.map_comp]
  let α₀ := ShiftedHom.mk₀ (0 : ℤ) rfl α
  let x₀ := x.hom.map F
  let c₁ := hS.extClass.hom.map F
  let e₁ := ShiftedHom.mk₀ (0 : ℤ) rfl (e.hom.app S.X₁)
  let e₃ := ShiftedHom.mk₀ (0 : ℤ) rfl (e.hom.app S.X₃)
  let e₃i := ShiftedHom.mk₀ (0 : ℤ) rfl (e.inv.app S.X₃)
  change α₀.comp (c := (1 : ℤ))
      ((x₀.comp (c := (1 : ℤ)) c₁ rfl).comp (c := (1 : ℤ)) e₁ rfl) rfl =
    (α₀.comp (c := (0 : ℤ)) (x₀.comp (c := (0 : ℤ)) e₃ rfl) rfl).comp
      (c := (1 : ℤ))
      (e₃i.comp (c := (1 : ℤ)) (c₁.comp (c := (1 : ℤ)) e₁ rfl) rfl) rfl
  rw [ShiftedHom.comp_assoc x₀ c₁ e₁ (a₁₂ := (1 : ℤ)) (a₂₃ := (1 : ℤ))
      (a := (1 : ℤ)) rfl rfl rfl]
  rw [ShiftedHom.comp_assoc α₀ (x₀.comp (c := (0 : ℤ)) e₃ rfl)
      (e₃i.comp (c := (1 : ℤ)) (c₁.comp (c := (1 : ℤ)) e₁ rfl) rfl)
      (a₁₂ := (0 : ℤ)) (a₂₃ := (1 : ℤ)) (a := (1 : ℤ)) rfl rfl rfl]
  rw [ShiftedHom.comp_assoc x₀ e₃
      (e₃i.comp (c := (1 : ℤ)) (c₁.comp (c := (1 : ℤ)) e₁ rfl) rfl)
      (a₁₂ := (0 : ℤ)) (a₂₃ := (1 : ℤ)) (a := (1 : ℤ)) rfl rfl rfl]
  dsimp only [e₃, e₃i]
  rw [ShiftedHom.mk₀_comp_mk₀_assoc (e.hom.app S.X₃) (e.inv.app S.X₃) rfl,
    e.hom_inv_id_app, ShiftedHom.mk₀_id_comp]

/-- Connecting naturality of the EXISTING closed-embedding H0/H1 equivalences
for the literal original support insertion. This is only the iso-transport
part of the final arithmetic δ square; arithmetic Cech transport is separate. -/
private theorem arithmeticOriginalIsoCohomology_connecting
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let q := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
    let S := ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
    let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
    let i := (complexFibreDirectIso C σ).hom
    let R : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
    letI : PreservesLimits R :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
    letI : R.Additive := Functor.additive_of_preserves_binary_products R
    letI : PreservesFiniteColimits R :=
      pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
    ∀ x : (R.obj S.X₃).H' 0 ⊤,
      closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding S.X₁ 1 ⊤
          (x.comp (hS.map_of_exact R).extClass (zero_add 1)) =
        (closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding S.X₃ 0 ⊤ x).comp
          hS.extClass (zero_add 1) := by
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
  let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  let i := (complexFibreDirectIso C σ).hom
  let L : (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pullback AddCommGrpCat.{0} i.base
  let R : (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} ⥤
        (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0} :=
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
  letI : PreservesFiniteLimits L := pullbackAb_preservesFiniteLimits i.base
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  letI : PreservesLimits R :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : PreservesFiniteColimits R :=
    pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
  letI : HasDerivedCategory.{1} ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
  letI : HasDerivedCategory.{1} ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
      HasDerivedCategory.standard _
  let adj : L ⊣ R := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base
  let A := freeYoneda (_root_.Opens.grothendieckTopology (directComplexFibre C σ)) ⊤
  let e := pullbackFreeYonedaIso i.base ⊤
  dsimp only
  intro x
  have hp := arithmeticOriginalIsoAdjunction_connecting_product C σ E N hN
    ((exactAdjunctionExtAddEquiv adj A S.X₃ 0).symm x)
  rw [AddEquiv.apply_symm_apply] at hp
  have hi := congrArg (exactAdjunctionExtAddEquiv adj A S.X₁ 1).symm hp
  rw [AddEquiv.symm_apply_apply] at hi
  change (Ext.mk₀ e.inv).comp
      ((exactAdjunctionExtAddEquiv adj A S.X₁ 1).symm
        (x.comp (hS.map_of_exact R).extClass (zero_add 1))) (zero_add 1) =
    ((Ext.mk₀ e.inv).comp
      ((exactAdjunctionExtAddEquiv adj A S.X₃ 0).symm x) (zero_add 0)).comp
        hS.extClass (zero_add 1)
  rw [← hi]
  exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm

#print axioms arithmeticOriginalIsoPushforward_extClass
#print axioms arithmeticOriginalIsoAdjunction_connecting_product
#print axioms arithmeticOriginalIsoCohomology_connecting
end ArithCoh.Faltings.RiemannRochConstruction
