import FaltingsRRActualResidueSupportFramePoint
import FaltingsRRActualRestrictionDegree
import FaltingsRROriginalQuotientH0TmulOriginal07Check
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition
import RequestProject.SerreLambda.ExtPullbackUnitIsoCoherence
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates
import RequestProject.ClosedImmersion.DerivedTransport

/-! N3 of FRR_ARCH_HALF_PLAN (Phase A1): the unit denominator QB is the norm of
the determinant of the native generic-coordinate evaluation matrix.

* (i) Codex's support point / support embedding are `rfl`-equal to ours.
* (ii) Every entry of `actualRRRestrictionUnitMetricMatrix` is the generic
  embedding τ_j of the corresponding native unit vector r k
  (`= actualHorizontalUnitH0GenericEquiv (DB.basis k)`).
* (iii) `actualRRRestrictionUnitFrameNorm C₀ E σ = ‖det (τ_{e a} (r k))‖` for EVERY
  ordering e of the support.

The degree-zero closed-immersion H0 readback is the generic form of the checked
`originalArithmeticClosedH0_sections` (FaltingsRROriginalArithmeticCurveH0Sections),
with C.embedding replaced by an arbitrary closed immersion. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module Opposite
  TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.ClosedImmersion
open ArithCoh.TwistGeneration
open scoped TensorProduct
local macro "unitReadbackSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
local macro "unitReadbackSectionsApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRROriginalQuotientH0StoredFunctionApplication01
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_support_apply)
local macro "unitReadbackSupportH0Apply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalSupportH0SectionsApplyCheck
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportH0Sections_apply)
local macro "unitReadbackGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitReadbackUnitLine%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportedUnitLine)
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Degree-zero closed-immersion H0 readback (generic closed immersion) -/
section ClosedH0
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
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology Z) AddCommGrpCat.{0}))
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

variable {S T : Scheme.{0}} (i : S ⟶ T) [IsClosedImmersion i]
local notation "Xσ" => S.toTopCat.Sheaf AddCommGrpCat.{0}
local notation "Yσ" => T.toTopCat.Sheaf AddCommGrpCat.{0}
private abbrev frrClosedH0L : (Yσ) ⥤ (Xσ) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} i.base
private abbrev frrClosedH0R : (Xσ) ⥤ (Yσ) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
local notation "Lσ" => frrClosedH0L i
local notation "Rσ" => frrClosedH0R i
local notation "adjσ" => (show (Lσ) ⊣ (Rσ) from
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base)
local instance frrClosedH0DerivedX : HasDerivedCategory.{1} (Xσ) :=
  HasDerivedCategory.standard _
local instance frrClosedH0DerivedY : HasDerivedCategory.{1} (Yσ) :=
  HasDerivedCategory.standard _
local notation "A₀" => freeYoneda (Opens.grothendieckTopology T) (⊤ : T.Opens)
local instance frrClosedH0PullLimits : PreservesFiniteLimits (Lσ) :=
  pullbackAb_preservesFiniteLimits i.base
local instance frrClosedH0PullAdditive : (Lσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance frrClosedH0PushLimits : PreservesLimits (Rσ) :=
  (adjσ).rightAdjoint_preservesLimits
local instance frrClosedH0PushAdditive : (Rσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance frrClosedH0PushColimits : PreservesFiniteColimits (Rσ) :=
  pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding

private theorem frrClosedH0Adjunction_singleUnit :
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

variable (L : S.Modules)
local notation "Fσ" => modAb L

private theorem frrClosedH0Adjunction_mk₀
    (g : (Lσ).obj (A₀) ⟶ (Fσ)) :
    exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0 (Abelian.Ext.mk₀ g) =
      Abelian.Ext.mk₀ ((adjσ).homEquiv (A₀) (Fσ) g) := by
  apply Abelian.Ext.ext
  rw [exactAdjunctionExtAddEquiv_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mk₀_hom]
  let SG := (DerivedCategory.singleFunctor (Xσ) 0).map g
  let eR := ((Rσ).mapDerivedCategorySingleFunctor 0).hom
  let RD := (Rσ).mapDerivedCategory
  have hm := ShiftedHom.map_mk₀ (0 : ℤ) rfl SG RD
  dsimp only [ShiftedHom.map] at hm
  have hmt : RD.map (ShiftedHom.mk₀ (0 : ℤ) rfl SG) ≫
      (RD.commShiftIso (0 : ℤ)).hom.app
        ((DerivedCategory.singleFunctor (Xσ) 0).obj (Fσ)) ≫
      (eR.app (Fσ))⟦(0 : ℤ)⟧' =
      ShiftedHom.mk₀ (0 : ℤ) rfl (RD.map SG ≫ eR.app (Fσ)) := by
    rw [← Category.assoc, hm]
    simp only [ShiftedHom.mk₀, Category.assoc]
    rw [← (shiftFunctorZero' (DerivedCategory (Yσ)) (0 : ℤ) rfl).inv.naturality]
    rfl
  have hn := eR.naturality g
  dsimp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  change (exactAdjunctionOnDerived (adjσ)).unit.app
      ((DerivedCategory.singleFunctor (Yσ) 0).obj (A₀)) ≫
    RD.map (((Lσ).mapDerivedCategorySingleFunctor 0).hom.app (A₀)) ≫
      (RD.map (ShiftedHom.mk₀ (0 : ℤ) rfl SG) ≫
        (RD.commShiftIso (0 : ℤ)).hom.app
          ((DerivedCategory.singleFunctor (Xσ) 0).obj (Fσ)) ≫
        (eR.app (Fσ))⟦(0 : ℤ)⟧') = _
  rw [hmt]
  change _ = ShiftedHom.mk₀ (0 : ℤ) rfl
    ((DerivedCategory.singleFunctor (Yσ) 0).map ((adjσ).homEquiv (A₀) (Fσ) g))
  rw [show RD.map SG ≫ eR.app (Fσ) =
      eR.app ((Lσ).obj (A₀)) ≫
        (DerivedCategory.singleFunctor (Yσ) 0).map ((Rσ).map g) from hn]
  simp only [ShiftedHom.mk₀, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  simpa only [Category.assoc] using congrArg (fun v => v ≫
    (DerivedCategory.singleFunctor (Yσ) 0).map ((Rσ).map g) ≫
    (shiftFunctorZero' (DerivedCategory (Yσ)) (0 : ℤ) rfl).inv.app
      ((DerivedCategory.singleFunctor (Yσ) 0).obj ((Rσ).obj (Fσ))))
      (frrClosedH0Adjunction_singleUnit i)

private theorem frrClosedFreeYoneda_section
    (g : (Lσ).obj (A₀) ⟶ (Fσ)) :
    homEquivSections ⊤ (Fσ) ((pullbackFreeYonedaIso i.base ⊤).inv ≫ g) =
      homEquivSections ⊤ ((Rσ).obj (Fσ)) ((adjσ).homEquiv (A₀) (Fσ) g) := by
  let e : (sectionsTypeFunctor ((Opens.map i.base).obj ⊤)).CorepresentableBy
      ((Lσ).obj (A₀)) :=
    { homEquiv := fun {G} => ((adjσ).homEquiv (A₀) G).trans
        (homEquivSections ⊤ ((Rσ).obj G))
      homEquiv_comp := by
        intro F G φ ψ
        dsimp only [Equiv.trans_apply]
        rw [Adjunction.homEquiv_naturality_right]
        rfl }
  let e' := sectionsCorepresentable ((Opens.map i.base).obj ⊤)
  change e'.homEquiv ((e.uniqueUpToIso e').inv ≫ g) = e.homEquiv g
  rw [e'.homEquiv_comp]
  change (sectionsTypeFunctor ((Opens.map i.base).obj ⊤)).map g
    (e'.homEquiv (e'.homEquiv.symm (e.homEquiv (𝟙 ((Lσ).obj (A₀)))))) =
      e.homEquiv g
  rw [Equiv.apply_symm_apply, ← e.homEquiv_eq]

/-- Degree-zero closed-embedding transport is the identity on global sections. -/
theorem frrClosedImmersionH0_sections
    (x : (modAb (pushforward i L)).H' 0 ⊤) :
    H0AddEquiv (Fσ) ⊤
      (closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding (Fσ) 0 ⊤ x) =
    globalSectionsEquiv i L (H0AddEquiv (modAb (pushforward i L)) ⊤ x) := by
  obtain ⟨f, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective x
  let g := ((adjσ).homEquiv (A₀) (Fσ)).symm f
  have hg : (exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).symm
      (Abelian.Ext.mk₀ f) = Abelian.Ext.mk₀ g := by
    apply (exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).injective
    rw [AddEquiv.apply_symm_apply, frrClosedH0Adjunction_mk₀]
    exact congrArg Abelian.Ext.mk₀ (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f).symm
  change H0AddEquiv (Fσ) ⊤
    ((Abelian.Ext.mk₀ (pullbackFreeYonedaIso i.base ⊤).inv).comp
      ((exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).symm
        (Abelian.Ext.mk₀ f)) (zero_add 0)) =
    H0AddEquiv ((Rσ).obj (Fσ)) ⊤ (Abelian.Ext.mk₀ f)
  rw [hg, Abelian.Ext.mk₀_comp_mk₀]
  change homEquivSections ⊤ (Fσ)
      (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀
        ((pullbackFreeYonedaIso i.base ⊤).inv ≫ g))) =
    homEquivSections ⊤ ((Rσ).obj (Fσ))
      (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f))
  simp only [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.apply_symm_apply]
  rw [frrClosedFreeYoneda_section]
  exact congrArg (homEquivSections ⊤ ((Rσ).obj (Fσ)))
    (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f)

/-- The over-base linear form of the same readback. -/
theorem frrClosedImmersionOverBaseH0_sections {R : Type} [CommRing R]
    (pY : T ⟶ Spec (CommRingCat.of R)) (x : HR (baseHom pY) (pushforward i L) 0) :
    H0AddEquiv (modAb L) ⊤ (closedImmersion_sheafH_overBase_linearEquiv i L 0 pY x) =
      H0AddEquiv (modAb (pushforward i L)) ⊤ x :=
  frrClosedImmersionH0_sections i L x

end ClosedH0

/-- Point evaluation through `isoSpec` (copy of Codex's private
`ResiduePointScalarEvaluation.affinePoint_eval`). -/
theorem frrAffinePoint_eval {X : Scheme.{0}} [IsAffine X]
    (φ : Γ(X,⊤) →+* ℂ) (b : Γ(X,⊤)) :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      ((Spec.map (CommRingCat.ofHom φ) ≫ X.isoSpec.inv).appTop b) = φ b := by
  have hi : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X,⊤)).inv := by
    change (inv X.toSpecΓ).appTop = _
    simp
  have hm : (Spec.map (CommRingCat.ofHom φ) ≫ X.isoSpec.inv).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = CommRingCat.ofHom φ := by
    rw [Scheme.Hom.comp_appTop,hi,← Scheme.ΓSpecIso_inv_naturality]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hc : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
    have hInv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
        (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := by
      rw [Scheme.ΓSpecIso_inv,StructureSheaf.globalSectionsIso_hom]
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp
    rw [Iso.inv_hom_id,hInv,Iso.hom_inv_id]
  rw [hc] at hm
  exact ConcreteCategory.congr_hom hm b

/-! ### Generic unit coherence for the coefficient square -/

/-- Canonical unit maps intertwine the support coefficient comparison with the
first projection's ring map. All schemes and maps are variables. -/
theorem frrUnitCoefficient_generic {X D F Sσ : Scheme.{0}} (ι : D ⟶ X) (jσ : F ⟶ X)
    (i : Sσ ⟶ F) (first : Sσ ⟶ D) (h : i ≫ jσ = first ≫ ι)
    (t : Γ((Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf), ⊤)) :
    ((Scheme.Modules.pullback i).map (pullbackUnitIso jσ).hom ≫ (pullbackUnitIso i).hom).app ⊤
      (((Scheme.Modules.pullbackComp first ι).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
          (Scheme.Modules.pullbackCongr h.symm).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
          (Scheme.Modules.pullbackComp i jσ).inv.app (SheafOfModules.unit X.ringCatSheaf)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction first).unit.app
          ((Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf))).app ⊤ t)) =
      first.app ⊤ ((pullbackUnitIso ι).hom.app ⊤ t) := by
  have hmor : ((Scheme.Modules.pullbackComp first ι).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
          (Scheme.Modules.pullbackCongr h.symm).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
          (Scheme.Modules.pullbackComp i jσ).inv.app (SheafOfModules.unit X.ringCatSheaf)) ≫
        ((Scheme.Modules.pullback i).map (pullbackUnitIso jσ).hom ≫ (pullbackUnitIso i).hom) =
      (Scheme.Modules.pullback first).map (pullbackUnitIso ι).hom ≫
        (pullbackUnitIso first).hom := by
    simp only [Category.assoc]
    rw [pullbackUnitIso_comp_inv i jσ, pullbackUnitIso_congr h.symm, pullbackUnitIso_comp first ι]
  have happ := congrArg (fun (φ : (Scheme.Modules.pullback first).obj
      ((Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf)) ⟶
        SheafOfModules.unit Sσ.ringCatSheaf) => Scheme.Modules.Hom.app φ ⊤
    (((Scheme.Modules.pullbackPushforwardAdjunction first).unit.app
      ((Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf))).app ⊤ t)) hmor
  refine Eq.trans happ ?_
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackMap_unit_top first (pullbackUnitIso ι).hom t,
    pullbackUnitIso_unit_top first]

/-- The same, with the coefficient comparison written as the component of the
natural isomorphism (the shape of `arithmeticComplexSupportPullbackIso`). -/
theorem frrUnitCoefficient_generic_iso {X D F Sσ : Scheme.{0}} (ι : D ⟶ X) (jσ : F ⟶ X)
    (i : Sσ ⟶ F) (first : Sσ ⟶ D) (h : i ≫ jσ = first ≫ ι)
    (t : Γ((Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf), ⊤)) :
    ((Scheme.Modules.pullback i).map (pullbackUnitIso jσ).hom ≫ (pullbackUnitIso i).hom).app ⊤
      ((((Scheme.Modules.pullbackComp first ι ≪≫ Scheme.Modules.pullbackCongr h.symm ≪≫
          (Scheme.Modules.pullbackComp i jσ).symm).app
            (SheafOfModules.unit X.ringCatSheaf)).hom).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction first).unit.app
          ((Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf))).app ⊤ t)) =
      first.app ⊤ ((pullbackUnitIso ι).hom.app ⊤ t) :=
  frrUnitCoefficient_generic ι jσ i first h t

/-! ### The unit readback on the actual support -/
attribute [local instance] coordinateAlgebra
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance unitReadbackGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance unitReadbackGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance unitReadbackGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E

/-- (i) Codex's private support point is OUR original point (rfl). -/
theorem actualHorizontalResidueSupportPoint_eq_original
    (j : actualHorizontalResidueSupportIndex C E σ) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResidueSupportPoint C E σ j = primeHorizontalOriginalPoint C₀ E σ j := rfl

/-- (i′) Codex's private support embedding is OUR original embedding (rfl). -/
theorem actualHorizontalResidueSupportEmbedding_eq_original
    (j : actualHorizontalResidueSupportIndex C E σ) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResidueSupportEmbedding C E σ j =
      primeHorizontalEmbedding K (primeHorizontalGenericField C₀ E) j := rfl

/-- The actual support component followed by the first projection is Codex's
divisor point. -/
theorem actualRRRestrictionSupportPoint_first
    (j : actualHorizontalResidueSupportIndex C E σ) :
    actualRRRestrictionSupportPoint C₀ E σ j ≫ arithmeticComplexSupportFirst C₀ σ E =
      actualHorizontalResidueDivisorPoint C E σ j := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [← cancel_mono E.ι, Category.assoc, ← arithmeticComplexSupportInclusion_first,
    ← actualHorizontalResidueDivisorPoint_arithmetic, ← Category.assoc]
  congr 1
  simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
    primeHorizontalActualSupport_component C₀ E σ j

/-- (B, generic) The unit coordinate of the actual point value of a support
section is the point value of its scalar section. All objects are variables. -/
theorem frrUnitPointCoordinate_generic {Sσ F : Scheme.{0}} (i : Sσ ⟶ F) (M : F.Modules)
    (u : M ≅ SheafOfModules.unit F.ringCatSheaf)
    (r : Spec (CommRingCat.of ℂ) ⟶ Sσ) (q : Spec (CommRingCat.of ℂ) ⟶ F) (hr : r ≫ i = q)
    (s : Γ((Scheme.Modules.pullback i).obj M, ⊤)) :
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullback q).mapIso u ≪≫ pullbackUnitIso q) ≪≫
          geometricComplexUnitFibreIso).toLinearEquiv
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
          ((Scheme.Modules.pullbackComp r i).app M ≪≫
            (Scheme.Modules.pullbackCongr hr).app M)).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
          ((Scheme.Modules.pullback i).obj M)).app ⊤ s))) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (r.appTop ((((Scheme.Modules.pullback i).map u.hom) ≫ (pullbackUnitIso i).hom).app ⊤ s)) := by
  let F₀ := Scheme.Modules.pullbackComp r i ≪≫ Scheme.Modules.pullbackCongr hr
  let e := (Scheme.Modules.pullbackComp r i).app M ≪≫ (Scheme.Modules.pullbackCongr hr).app M
  have hn := F₀.hom.naturality u.hom
  change (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback i).map u.hom) ≫
        F₀.hom.app (SheafOfModules.unit F.ringCatSheaf) =
    e.hom ≫ (Scheme.Modules.pullback q).map u.hom at hn
  have hu : F₀.hom.app (SheafOfModules.unit F.ringCatSheaf) ≫ (pullbackUnitIso q).hom =
      (Scheme.Modules.pullback r).map (pullbackUnitIso i).hom ≫ (pullbackUnitIso r).hom := by
    dsimp only [F₀, Iso.trans_hom, NatTrans.comp_app]
    rw [Category.assoc, pullbackUnitIso_congr hr, pullbackUnitIso_comp r i]
  let U := (Scheme.Modules.pullback i).map u.hom ≫ (pullbackUnitIso i).hom
  have he : e.hom ≫ (Scheme.Modules.pullback q).map u.hom ≫ (pullbackUnitIso q).hom =
      (Scheme.Modules.pullback r).map U ≫ (pullbackUnitIso r).hom := by
    calc
      _ = ((Scheme.Modules.pullback r).map ((Scheme.Modules.pullback i).map u.hom) ≫
            F₀.hom.app (SheafOfModules.unit F.ringCatSheaf)) ≫ (pullbackUnitIso q).hom := by
        rw [← Category.assoc]
        exact congrArg (fun f => f ≫ (pullbackUnitIso q).hom) hn.symm
      _ = (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback i).map u.hom) ≫
            ((Scheme.Modules.pullback r).map (pullbackUnitIso i).hom ≫
              (pullbackUnitIso r).hom) := by rw [Category.assoc, hu]
      _ = _ := by simp only [U, Functor.map_comp, Category.assoc]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
    ((Scheme.Modules.pullback i).obj M)
  change geometricComplexUnitFibreIso.hom
      ((e.hom ≫ (Scheme.Modules.pullback q).map u.hom ≫ (pullbackUnitIso q).hom).app ⊤
        (η.app ⊤ s)) = _
  rw [he]
  change geometricComplexUnitFibreIso.hom
      ((pullbackUnitIso r).hom.app ⊤ (((Scheme.Modules.pullback r).map U).app ⊤ (η.app ⊤ s))) = _
  rw [pullbackMap_unit_top r U s, pullbackUnitIso_unit_top r (U.app ⊤ s),
    geometricComplexUnitFibreIso_hom_apply]
  rfl

local macro "unitReadbackEval%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationEquiv
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- (B) Unit metric coordinate of a point value = the point value of the
support scalar section. -/
theorem frrUnitMetricEvaluation_scalar
    (x : HR (baseHom (complexFibreMap C₀ σ))
      (restrictQuot (arithmeticComplexSupportInclusion C₀ σ E) (complexLine C₀ σ O)) 0)
    (j : actualHorizontalResidueSupportIndex C E σ) :
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ x j =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((actualRRRestrictionSupportPoint C₀ E σ j).appTop
          ((((Scheme.Modules.pullback (arithmeticComplexSupportInclusion C₀ σ E)).map
              (pullbackUnitIso (complexFibreι C₀ σ)).hom ≫
            (pullbackUnitIso (arithmeticComplexSupportInclusion C₀ σ E)).hom).app ⊤)
            ((unitReadbackSections%) C₀ σ E O x))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  unfold actualRRRestrictionUnitMetricEvaluationEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    actualRRRestrictionPointEvaluationEquiv_apply,
    (unitReadbackEval% actualRRRestrictionPointEvaluation_fun) C₀ E σ O j x,
    (unitReadbackEval% actualRRRestrictionSectionsPointFun.eq_1),
    (unitReadbackEval% actualRRRestrictionSupportFibreIso.eq_1)]
  exact frrUnitPointCoordinate_generic (arithmeticComplexSupportInclusion C₀ σ E)
    (complexLine C₀ σ O) (pullbackUnitIso (complexFibreι C₀ σ))
    (actualRRRestrictionSupportPoint C₀ E σ j) (primeHorizontalOriginalPoint C₀ E σ j).val
    (actualRRRestrictionPointEvaluation._proof_5 C₀ E σ j) ((unitReadbackSections%) C₀ σ E O x)

/-- (C) The support scalar section of a pure-tensor unit quotient class is the
first projection of its arithmetic unit section. -/
theorem frrUnitQuotientH0_scalar
    (y : HR (baseHom C.f) (restrictQuot E.ι O) 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (((Scheme.Modules.pullback (arithmeticComplexSupportInclusion C₀ σ E)).map
        (pullbackUnitIso (complexFibreι C₀ σ)).hom ≫
      (pullbackUnitIso (arithmeticComplexSupportInclusion C₀ σ E)).hom).app ⊤)
      ((unitReadbackSections%) C₀ σ E O
        (arithmeticOriginalQuotientH0 C₀ σ E O ((unitReadbackUnitLine%) C₀) (1 ⊗ₜ[𝓞 K] y))) =
    (arithmeticComplexSupportFirst C₀ σ E).appTop
      ((pullbackUnitIso E.ι).hom.app ⊤ (H0AddEquiv (modAb (restrictQuot E.ι O)) ⊤ y)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  rw [(unitReadbackSectionsApply%) C₀ σ E O, (unitReadbackSupportH0Apply%),
    arithmeticOriginalQuotientH0_tmul C₀ σ E O ((unitReadbackUnitLine%) C₀) 1 y,
    map_one, one_smul]
  exact frrUnitCoefficient_generic_iso E.ι (complexFibreι C₀ σ)
    (arithmeticComplexSupportInclusion C₀ σ E) (arithmeticComplexSupportFirst C₀ σ E)
    (arithmeticComplexSupportInclusion_first C₀ σ E)
    (H0AddEquiv (modAb (restrictQuot E.ι O)) ⊤ y)

/-- (E) The unit quotient comparison is the pullback-unit map on sections. -/
theorem frrUnitQuotientEquiv_sections
    (y : HR (baseHom C.f) (restrictQuot E.ι O) 0) :
    (pullbackUnitIso E.ι).hom.app ⊤ (H0AddEquiv (modAb (restrictQuot E.ι O)) ⊤ y) =
      H0AddEquiv (modAb (SheafOfModules.unit E.D.ringCatSheaf)) ⊤
        (originalSupportedUnitQuotientEquiv C₀ E y) := by
  let z := closedImmersion_sheafH_overBase_linearEquiv E.ι
    ((Scheme.Modules.pullback E.ι).obj O) 0 C.f y
  have h1 : originalSupportedUnitQuotientEquiv C₀ E y =
      cohomologyLinearMap (baseHom (E.ι ≫ C.f)) (pullbackUnitIso E.ι).hom 0 z := rfl
  have h2 : H0AddEquiv (modAb (SheafOfModules.unit E.D.ringCatSheaf)) ⊤
      (cohomologyLinearMap (baseHom (E.ι ≫ C.f)) (pullbackUnitIso E.ι).hom 0 z) =
      ((moduleSheafToAb E.D).map (pullbackUnitIso E.ι).hom).val.app (op ⊤)
        (H0AddEquiv (modAb ((Scheme.Modules.pullback E.ι).obj O)) ⊤ z) :=
    H0AddEquiv_comp_mk₀ ⊤ z ((moduleSheafToAb E.D).map (pullbackUnitIso E.ι).hom)
  rw [h1, h2]
  have h3 : H0AddEquiv (modAb ((Scheme.Modules.pullback E.ι).obj O)) ⊤ z =
      H0AddEquiv (modAb (restrictQuot E.ι O)) ⊤ y :=
    frrClosedImmersionOverBaseH0_sections E.ι ((Scheme.Modules.pullback E.ι).obj O) C.f y
  rw [h3]
  rfl

omit [IsIntegral E.D] in
/-- Codex's unit sections map is the literal H0 section map. -/
theorem frrUnitSectionsEquiv_eq_H0
    (y : HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) :
    (actualHorizontalUnitH0SectionsEquiv C E y : Γ(E.D, ⊤)) =
      H0AddEquiv (modAb (SheafOfModules.unit E.D.ringCatSheaf)) ⊤ y := by
  unfold actualHorizontalUnitH0SectionsEquiv
  rfl

/-- The support point followed by the first projection evaluates global
functions of E by Codex's support coordinate map. -/
theorem frrUnitSupportPoint_coordinate (j : actualHorizontalResidueSupportIndex C E σ)
    (t : Γ(E.D, ⊤)) :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      ((actualRRRestrictionSupportPoint C₀ E σ j).appTop
        ((arithmeticComplexSupportFirst C₀ σ E).appTop t)) =
      actualHorizontalResidueSupportCoordinateMap C E σ j t := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
    actualRRRestrictionSupportPoint_first]
  unfold actualHorizontalResidueDivisorPoint
  exact frrAffinePoint_eval _ t

omit [IsIntegral E.D] in
/-- The unit point scalar extension on a pure native tensor. -/
theorem frrUnitPointScalarExtension_tmul
    (y : HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalSupportedUnitPointScalarExtension C₀ E σ ((1 : ℂ) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] y)) =
      arithmeticOriginalQuotientH0 C₀ σ E O ((unitReadbackUnitLine%) C₀)
        (1 ⊗ₜ[𝓞 K] (originalSupportedUnitQuotientEquiv C₀ E).symm y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalSupportedUnitPointScalarExtension
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    LinearEquiv.baseChange_tmul]

/-- (ii, pure tensors) The unit metric evaluation of a pure native unit vector. -/
theorem frrUnitMetricEvaluation_tmul (j : actualHorizontalResidueSupportIndex C E σ)
    (y : HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
        (originalSupportedUnitPointScalarExtension C₀ E σ
          ((1 : ℂ) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] y))) j =
      actualHorizontalResidueSupportEmbedding C E σ j
        (actualHorizontalUnitH0GenericEquiv C E (1 ⊗ₜ[𝓞 K] y)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hR : actualHorizontalResidueSupportEmbedding C E σ j
        (actualHorizontalUnitH0GenericEquiv C E (1 ⊗ₜ[𝓞 K] y)) =
      actualHorizontalResidueSupportCoordinateMap C E σ j
        (H0AddEquiv (modAb (SheafOfModules.unit E.D.ringCatSheaf)) ⊤ y) := by
    rw [actualHorizontalUnitH0GenericEquiv_tmul, ← frrUnitSectionsEquiv_eq_H0]
    rfl
  rw [hR, frrUnitPointScalarExtension_tmul, frrUnitMetricEvaluation_scalar,
    frrUnitQuotientH0_scalar, frrUnitQuotientEquiv_sections]
  refine (frrUnitSupportPoint_coordinate C E σ j _).trans ?_
  exact congrArg (actualHorizontalResidueSupportCoordinateMap C E σ j)
    (congrArg (H0AddEquiv (modAb (SheafOfModules.unit E.D.ringCatSheaf)) ⊤)
      ((originalSupportedUnitQuotientEquiv C₀ E).apply_symm_apply y))

set_option maxHeartbeats 1000000 in
/-- (ii, all native vectors) by K-linearity. -/
theorem frrUnitMetricEvaluation_native (j : actualHorizontalResidueSupportIndex C E σ)
    (v : K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionUnitMetricEvaluationEquiv C₀ E σ
        (originalSupportedUnitPointScalarExtension C₀ E σ ((1 : ℂ) ⊗ₜ[K] v)) j =
      actualHorizontalResidueSupportEmbedding C E σ j (actualHorizontalUnitH0GenericEquiv C E v) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction v using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, Pi.zero_apply]
  | add v w hv hw =>
      rw [TensorProduct.tmul_add, map_add, map_add, Pi.add_apply, hv, hw, map_add, map_add]
  | tmul a y =>
      have ha : (a ⊗ₜ[𝓞 K] y : K ⊗[𝓞 K]
          HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) =
          a • ((1 : K) ⊗ₜ[𝓞 K] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, TensorProduct.tmul_smul, ← algebraMap_smul ℂ a, map_smul, map_smul,
        Pi.smul_apply, smul_eq_mul, frrUnitMetricEvaluation_tmul, map_smul, map_smul,
        Algebra.smul_def]

variable [IsIntegral C.X]

set_option maxHeartbeats 1000000 in
/-- (ii) Every entry of the retained unit metric matrix is the native generic
evaluation of the SAME DB basis vector at the SAME support point. -/
theorem actualRRRestrictionUnitMetricMatrix_eq_embedding
    (a k : Fin (originalSupportedUnitDetData C₀ E).rank) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualRRRestrictionUnitMetricMatrix C₀ E σ a k =
      actualHorizontalResidueSupportEmbedding C E σ
        (actualRRRestrictionUnitPointIndexEquiv C₀ E σ a)
        (actualHorizontalUnitH0GenericEquiv C E ((originalSupportedUnitDetData C₀ E).basis k)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Fintype (primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)) :=
    Fintype.ofFinite _
  have hb : originalSupportedUnitPointBasis C₀ E σ k =
      originalSupportedUnitPointScalarExtension C₀ E σ
        ((1 : ℂ) ⊗ₜ[K] (originalSupportedUnitDetData C₀ E).basis k) := by
    unfold originalSupportedUnitPointBasis
    rw [Basis.map_apply, Basis.baseChange_apply]
  unfold actualRRRestrictionUnitMetricMatrix
  rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm,
    LinearEquiv.coe_coe, hb]
  exact frrUnitMetricEvaluation_native C E σ (actualRRRestrictionUnitPointIndexEquiv C₀ E σ a)
    ((originalSupportedUnitDetData C₀ E).basis k)

/-- (iii) QB is the norm of the native generic evaluation determinant, in EVERY
ordering of the support. -/
theorem actualRRRestrictionUnitFrameNorm_eq_embedding_det
    (e : Fin (originalSupportedUnitDetData C₀ E).rank ≃ actualHorizontalResidueSupportIndex C E σ) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualRRRestrictionUnitFrameNorm C₀ E σ =
      ‖Matrix.det (fun a k => actualHorizontalResidueSupportEmbedding C E σ (e a)
        (actualHorizontalUnitH0GenericEquiv C E ((originalSupportedUnitDetData C₀ E).basis k)))‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  let ι := actualRRRestrictionUnitPointIndexEquiv C₀ E σ
  let π : Equiv.Perm (Fin (originalSupportedUnitDetData C₀ E).rank) := e.trans ι.symm
  have hM : (fun a k => actualHorizontalResidueSupportEmbedding C E σ (e a)
      (actualHorizontalUnitH0GenericEquiv C E ((originalSupportedUnitDetData C₀ E).basis k))) =
      (actualRRRestrictionUnitMetricMatrix C₀ E σ).submatrix π id := by
    funext a k
    rw [Matrix.submatrix_apply, actualRRRestrictionUnitMetricMatrix_eq_embedding]
    simp only [π, ι, Equiv.trans_apply, Equiv.apply_symm_apply, id]
  rw [actualRRRestrictionUnitFrameNorm_eq_det, hM, Matrix.det_permute, norm_mul]
  rw [show ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h], one_mul]

end ArithCoh.Faltings.RiemannRochConstruction
