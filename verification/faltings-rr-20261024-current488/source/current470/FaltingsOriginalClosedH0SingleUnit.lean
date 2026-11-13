import FaltingsRROriginalQuotientDefinitions
import RequestProject.ClosedImmersion.DerivedTransport

/-! Checked component literal degree-zero unit application for the original
complexFibreDirectIso. This is one boundary of the shared H0/sections readback,
not a new adjunction or a replacement cohomology comparison. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange ArithCoh.SheafCoh
namespace ArithCoh.Faltings.RiemannRochConstruction
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "iσ" => (complexFibreDirectIso C σ).hom
local notation "Xσ" => (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
local notation "Yσ" => (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
private abbrev originalH0L : (Yσ) ⥤ (Xσ) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} (iσ).base
private abbrev originalH0R : (Xσ) ⥤ (Yσ) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} (iσ).base
local notation "Lσ" => originalH0L C σ
local notation "Rσ" => originalH0R C σ
local notation "adjσ" => (show (Lσ) ⊣ (Rσ) from
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (iσ).base)
local instance originalH0DerivedX : HasDerivedCategory.{1} (Xσ) :=
  HasDerivedCategory.standard _
local instance originalH0DerivedY : HasDerivedCategory.{1} (Yσ) :=
  HasDerivedCategory.standard _
local notation "A₀" => freeYoneda
  (Opens.grothendieckTopology (directComplexFibre C σ)) (⊤ : (directComplexFibre C σ).Opens)
local instance originalH0PullLimits : PreservesFiniteLimits (Lσ) :=
  pullbackAb_preservesFiniteLimits (iσ).base
local instance originalH0PullAdditive : (Lσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance originalH0PushLimits : PreservesLimits (Rσ) :=
  (adjσ).rightAdjoint_preservesLimits
local instance originalH0PushAdditive : (Rσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance originalH0PushColimits : PreservesFiniteColimits (Rσ) :=
  pushforwardAb_preservesFiniteColimits (iσ).base (iσ).isClosedEmbedding

/-- The existing localized unit, at the actual original free-Yoneda object,
commutes with the two existing single-complex comparison isomorphisms. -/
private theorem actualOriginalH0Adjunction_singleUnit :
    (exactAdjunctionOnDerived (adjσ)).unit.app
        ((DerivedCategory.singleFunctor (Yσ) 0).obj (A₀)) ≫
      (Rσ).mapDerivedCategory.map
        (((Lσ).mapDerivedCategorySingleFunctor 0).hom.app (A₀)) ≫
      ((Rσ).mapDerivedCategorySingleFunctor 0).hom.app ((Lσ).obj (A₀)) =
    (DerivedCategory.singleFunctor (Yσ) 0).map ((adjσ).unit.app (A₀)) := by
  let P := (CochainComplex.singleFunctor (Yσ) 0).obj (A₀)
  let sL := HomologicalComplex.singleMapHomologicalComplex (Lσ) (ComplexShape.up ℤ) 0
  let sR := HomologicalComplex.singleMapHomologicalComplex (Rσ) (ComplexShape.up ℤ) 0
  let KR := (Rσ).mapHomologicalComplex (ComplexShape.up ℤ)
  let u := (exactAdjunctionOnComplexes (adjσ)).unit.app P
  have hc : u ≫ KR.map (sL.hom.app (A₀)) ≫ sR.hom.app ((Lσ).obj (A₀)) =
      (CochainComplex.singleFunctor (Yσ) 0).map ((adjσ).unit.app (A₀)) := by
    apply HomologicalComplex.from_single_hom_ext
    change (𝟙 _) ≫ (adjσ).unit.app (A₀) ≫
      (Rσ).map (𝟙 _) ≫ 𝟙 _ = (adjσ).unit.app (A₀)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact CategoryTheory.Category.comp_id ((adjσ).unit.app (A₀))
  letI : CatCommSq ((Lσ).mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q (Lσ).mapDerivedCategory :=
    ⟨(Lσ).mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq ((Rσ).mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q (Rσ).mapDerivedCategory :=
    ⟨(Rσ).mapDerivedCategoryFactors.symm⟩
  have hd : (exactAdjunctionOnDerived (adjσ)).unit.app
        ((DerivedCategory.singleFunctor (Yσ) 0).obj (A₀)) =
      DerivedCategory.Q.map u ≫
        (Rσ).mapDerivedCategoryFactors.inv.app
          (((Lσ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        (Rσ).mapDerivedCategory.map ((Lσ).mapDerivedCategoryFactors.inv.app P) := by
    exact Adjunction.localization_unit_app (exactAdjunctionOnComplexes (adjσ))
      DerivedCategory.Q (HomologicalComplex.quasiIso (Yσ) (ComplexShape.up ℤ))
      DerivedCategory.Q (HomologicalComplex.quasiIso (Xσ) (ComplexShape.up ℤ))
      (Lσ).mapDerivedCategory (Rσ).mapDerivedCategory P
  have hL : ((Lσ).mapDerivedCategorySingleFunctor 0).hom.app (A₀) =
      (Lσ).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map (sL.hom.app (A₀)) := by
    simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ,
      P, sL, Category.id_comp, Category.comp_id]
    exact (CategoryTheory.Category.id_comp _).trans
      (congrArg (fun v => (Lσ).mapDerivedCategoryFactors.hom.app P ≫ v)
        (CategoryTheory.Category.comp_id (DerivedCategory.Q.map (sL.hom.app (A₀)))))
  have hR : ((Rσ).mapDerivedCategorySingleFunctor 0).hom.app ((Lσ).obj (A₀)) =
      (Rσ).mapDerivedCategoryFactors.hom.app
          ((CochainComplex.singleFunctor (Xσ) 0).obj ((Lσ).obj (A₀))) ≫
        DerivedCategory.Q.map (sR.hom.app ((Lσ).obj (A₀))) := by
    simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ, sR,
      Category.id_comp, Category.comp_id]
    exact (CategoryTheory.Category.id_comp _).trans
      (congrArg (fun v => (Rσ).mapDerivedCategoryFactors.hom.app
          ((CochainComplex.singleFunctor (Xσ) 0).obj ((Lσ).obj (A₀))) ≫ v)
        (CategoryTheory.Category.comp_id
          (DerivedCategory.Q.map (sR.hom.app ((Lσ).obj (A₀))))))
  rw [hd, hL, hR]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  rw [(Rσ).mapDerivedCategory.map_id
    (((Lσ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj P)]
  let a := sL.hom.app (A₀)
  let b := sR.hom.app ((Lσ).obj (A₀))
  let U := ((Lσ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let V := (CochainComplex.singleFunctor (Xσ) 0).obj ((Lσ).obj (A₀))
  let e := (Rσ).mapDerivedCategoryFactors
  let RD := (Rσ).mapDerivedCategory
  have hn : RD.map (DerivedCategory.Q.map a) ≫ e.hom.app V =
      e.hom.app U ≫ DerivedCategory.Q.map (KR.map a) :=
    e.hom.naturality a
  have ht : (𝟙 _) ≫ RD.map (DerivedCategory.Q.map a) ≫
      e.hom.app V ≫ DerivedCategory.Q.map b =
      e.hom.app U ≫ DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b := by
    calc
      _ = (RD.map (DerivedCategory.Q.map a) ≫ e.hom.app V) ≫
          DerivedCategory.Q.map b :=
        (CategoryTheory.Category.id_comp _).trans
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = (e.hom.app U ≫ DerivedCategory.Q.map (KR.map a)) ≫
          DerivedCategory.Q.map b := congrArg (fun v => v ≫ DerivedCategory.Q.map b) hn
      _ = _ := CategoryTheory.Category.assoc _ _ _
  have he : e.inv.app U ≫ e.hom.app U ≫
      DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b =
      DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b := by
    calc
      _ = (e.inv.app U ≫ e.hom.app U) ≫
          (DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b) :=
        (CategoryTheory.Category.assoc _ _ _).symm
      _ = (𝟙 _) ≫ (DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b) :=
        congrArg (fun v => v ≫
          (DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b))
          (e.inv_hom_id_app U)
      _ = _ := CategoryTheory.Category.id_comp _
  calc
    _ = DerivedCategory.Q.map u ≫ e.inv.app U ≫ e.hom.app U ≫
        DerivedCategory.Q.map (KR.map a) ≫ DerivedCategory.Q.map b :=
      congrArg (fun v => DerivedCategory.Q.map u ≫ e.inv.app U ≫ v) ht
    _ = DerivedCategory.Q.map u ≫ DerivedCategory.Q.map (KR.map a) ≫
        DerivedCategory.Q.map b := congrArg (fun v => DerivedCategory.Q.map u ≫ v) he
    _ = DerivedCategory.Q.map (u ≫ KR.map a ≫ b) :=
      ((DerivedCategory.Q.map_comp u (KR.map a ≫ b)).trans
        (congrArg (fun v => DerivedCategory.Q.map u ≫ v)
          (DerivedCategory.Q.map_comp (KR.map a) b))).symm
    _ = _ := congrArg (fun v => DerivedCategory.Q.map v) hc

#print axioms actualOriginalH0Adjunction_singleUnit
end ArithCoh.Faltings.RiemannRochConstruction
