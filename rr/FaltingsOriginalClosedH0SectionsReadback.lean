import FaltingsOriginalClosedH0SingleUnit

/-! Literal original supported-quotient H0/sections readback. Reuses the
existing Ext adjunction, existing free-Yoneda comparison, and existing H0AddEquiv.
This constructs no replacement cohomology map. Whole-source current471 and importing audit478 passed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion ArithCoh.DRR.Divisor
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
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology Z) AddCommGrpCat.{0}))
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "iσ" => (complexFibreDirectIso C σ).hom
local notation "Xσ" => (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
local notation "Yσ" => (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
private abbrev originalReadbackH0L : (Yσ) ⥤ (Xσ) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} (iσ).base
private abbrev originalReadbackH0R : (Xσ) ⥤ (Yσ) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} (iσ).base
local notation "Lσ" => originalReadbackH0L C σ
local notation "Rσ" => originalReadbackH0R C σ
local notation "adjσ" => (show (Lσ) ⊣ (Rσ) from
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (iσ).base)
local instance originalReadbackH0DerivedX : HasDerivedCategory.{1} (Xσ) :=
  HasDerivedCategory.standard _
local instance originalReadbackH0DerivedY : HasDerivedCategory.{1} (Yσ) :=
  HasDerivedCategory.standard _
local notation "A₀" => freeYoneda
  (Opens.grothendieckTopology (directComplexFibre C σ)) (⊤ : (directComplexFibre C σ).Opens)
local instance originalReadbackH0PullLimits : PreservesFiniteLimits (Lσ) :=
  pullbackAb_preservesFiniteLimits (iσ).base
local instance originalReadbackH0PullAdditive : (Lσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance originalReadbackH0PushLimits : PreservesLimits (Rσ) :=
  (adjσ).rightAdjoint_preservesLimits
local instance originalReadbackH0PushAdditive : (Rσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance originalReadbackH0PushColimits : PreservesFiniteColimits (Rσ) :=
  pushforwardAb_preservesFiniteColimits (iσ).base (iσ).isClosedEmbedding

local macro "actualOriginalSingleUnit%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SingleUnit
    `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalH0Adjunction_singleUnit)

variable (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
local notation "Qσ" => restrictQuot (arithmeticComplexSupportInclusion C σ E)
  (complexLine C σ N)
local notation "Fσ" => modAb (Qσ)

/-- The existing exact adjunction at Ext degree zero is the original sheaf
adjunction, on this actual quotient coefficient. -/
private theorem actualOriginalQuotientH0Adjunction_mk₀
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
      (actualOriginalSingleUnit% C σ)

/-- The existing free-Yoneda comparison preserves the original section.
Only the actual original i and the actual supported quotient occur. -/
private theorem actualOriginalQuotientFreeYoneda_section
    (g : (Lσ).obj (A₀) ⟶ (Fσ)) :
    homEquivSections ⊤ (Fσ) ((pullbackFreeYonedaIso (iσ).base ⊤).inv ≫ g) =
      homEquivSections ⊤ ((Rσ).obj (Fσ)) ((adjσ).homEquiv (A₀) (Fσ) g) := by
  let e : (sectionsTypeFunctor ((Opens.map (iσ).base).obj ⊤)).CorepresentableBy
      ((Lσ).obj (A₀)) :=
    { homEquiv := fun {G} => ((adjσ).homEquiv (A₀) G).trans
        (homEquivSections ⊤ ((Rσ).obj G))
      homEquiv_comp := by
        intro F G φ ψ
        dsimp only [Equiv.trans_apply]
        rw [Adjunction.homEquiv_naturality_right]
        rfl }
  let e' := sectionsCorepresentable ((Opens.map (iσ).base).obj ⊤)
  change e'.homEquiv ((e.uniqueUpToIso e').inv ≫ g) = e.homEquiv g
  rw [e'.homEquiv_comp]
  change (sectionsTypeFunctor ((Opens.map (iσ).base).obj ⊤)).map g
    (e'.homEquiv (e'.homEquiv.symm (e.homEquiv (𝟙 ((Lσ).obj (A₀)))))) =
      e.homEquiv g
  rw [Equiv.apply_symm_apply, ← e.homEquiv_eq]

/-- The retained closed-embedding derived H0 comparison is exactly the
retained global-section comparison on the original supported quotient. -/
private theorem actualOriginalQuotientClosedH0_sections
    (x : (modAb (pushforward (iσ) (Qσ))).H' 0 ⊤) :
    H0AddEquiv (Fσ) ⊤
      (closedEmbedding_sheafH'_equiv (iσ).base (iσ).isClosedEmbedding
        (Fσ) 0 ⊤ x) =
    globalSectionsEquiv (iσ) (Qσ)
      (H0AddEquiv (modAb (pushforward (iσ) (Qσ))) ⊤ x) := by
  obtain ⟨f, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective x
  let g := ((adjσ).homEquiv (A₀) (Fσ)).symm f
  have hg : (exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).symm
      (Abelian.Ext.mk₀ f) = Abelian.Ext.mk₀ g := by
    apply (exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).injective
    rw [AddEquiv.apply_symm_apply, actualOriginalQuotientH0Adjunction_mk₀]
    exact congrArg Abelian.Ext.mk₀ (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f).symm
  change H0AddEquiv (Fσ) ⊤
    ((Abelian.Ext.mk₀ (pullbackFreeYonedaIso (iσ).base ⊤).inv).comp
      ((exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).symm
        (Abelian.Ext.mk₀ f)) (zero_add 0)) =
    H0AddEquiv ((Rσ).obj (Fσ)) ⊤ (Abelian.Ext.mk₀ f)
  rw [hg, Abelian.Ext.mk₀_comp_mk₀]
  change homEquivSections ⊤ (Fσ)
      (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀
        ((pullbackFreeYonedaIso (iσ).base ⊤).inv ≫ g))) =
    homEquivSections ⊤ ((Rσ).obj (Fσ))
      (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f))
  simp only [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.apply_symm_apply]
  rw [actualOriginalQuotientFreeYoneda_section]
  exact congrArg (homEquivSections ⊤ ((Rσ).obj (Fσ)))
    (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f)

#print axioms actualOriginalQuotientH0Adjunction_mk₀
#print axioms actualOriginalQuotientFreeYoneda_section
#print axioms actualOriginalQuotientClosedH0_sections
end ArithCoh.Faltings.RiemannRochConstruction
