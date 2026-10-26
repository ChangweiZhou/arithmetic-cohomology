import RequestProject.ClosedImmersion.ProjectivePushforward

/-! PRIVATE UNCOMPILED SOURCE. Exact source-level application of the already
checked original H0 single-unit/free-Yoneda proof to C.embedding, with the
actual arbitrary coefficient L. No new derived comparison is constructed.
The two prior proof bodies are retained; only their original morphism and
coefficient parameters are specialized to the consumer required by RR. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.SheafCoh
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
  (C : ProjectiveFlatRelativeCurve K)
local instance : IsClosedImmersion C.embedding := C.closed
local notation "iσ" => C.embedding
local notation "Xσ" => C.X.toTopCat.Sheaf AddCommGrpCat.{0}
local notation "Yσ" => (ArithCoh.Projective.space (𝓞 K) C.dimension).toTopCat.Sheaf AddCommGrpCat.{0}
private abbrev originalArithmeticH0L : (Yσ) ⥤ (Xσ) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} (iσ).base
private abbrev originalArithmeticH0R : (Xσ) ⥤ (Yσ) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} (iσ).base
local notation "Lσ" => originalArithmeticH0L C
local notation "Rσ" => originalArithmeticH0R C
local notation "adjσ" => (show (Lσ) ⊣ (Rσ) from
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (iσ).base)
local instance originalH0DerivedX : HasDerivedCategory.{1} (Xσ) :=
  HasDerivedCategory.standard _
local instance originalH0DerivedY : HasDerivedCategory.{1} (Yσ) :=
  HasDerivedCategory.standard _
local notation "A₀" => freeYoneda
  (Opens.grothendieckTopology (ArithCoh.Projective.space (𝓞 K) C.dimension)) (⊤ : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens)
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
private theorem originalArithmeticH0Adjunction_singleUnit :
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

variable (L : C.X.Modules)
local notation "Qσ" => L
local notation "Fσ" => modAb L

/-- The existing exact adjunction at Ext degree zero is the original sheaf
adjunction, on this actual quotient coefficient. -/
private theorem originalArithmeticH0Adjunction_mk₀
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
      (originalArithmeticH0Adjunction_singleUnit C)

/-- The existing free-Yoneda comparison preserves the original section.
Only the actual original i and the actual supported quotient occur. -/
private theorem originalArithmeticFreeYoneda_section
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
private theorem originalArithmeticClosedH0_sections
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
    rw [AddEquiv.apply_symm_apply, originalArithmeticH0Adjunction_mk₀]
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
  rw [originalArithmeticFreeYoneda_section]
  exact congrArg (homEquivSections ⊤ ((Rσ).obj (Fσ)))
    (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f)


/-- Literal H0 section readback of the ORIGINAL arithmetic projective
pushforward equivalence used by the S3B augmentation. -/
theorem originalArithmeticCurveH0_sections
    (x : HR (baseHom (ArithCoh.Projective.structureMap (𝓞 K) C.dimension))
      (pushforward C.embedding L) 0) :
    H0AddEquiv (modAb L) ⊤ (arithmeticCurve_sheafH_linearEquiv C L 0 x) =
      globalSectionsEquiv C.embedding L
        (H0AddEquiv (modAb (pushforward C.embedding L)) ⊤ x) := by
  change H0AddEquiv (modAb L) ⊤
    (closedImmersion_sheafH_over_linearEquiv C.embedding L 0 C.f
      (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) C.overBase x) = _
  have hunder (pS : C.X ⟶ Spec (CommRingCat.of (𝓞 K)))
      (hi : C.embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) C.dimension = pS) :
      closedImmersion_sheafH_over_linearEquiv C.embedding L 0 pS
        (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) hi x =
      closedEmbedding_sheafH'_equiv C.embedding.base C.embedding.isClosedEmbedding
        (modAb L) 0 ⊤ x := by
    subst pS
    rfl
  rw [hunder]
  exact originalArithmeticClosedH0_sections C L x

end ArithCoh.Faltings.RiemannRochConstruction
