import FaltingsRROriginalNormalizedAdjunctionScalarLift
import RequestProject.Archimedean.CommonRefinedAdjunctionSections

/-! PRIVATE SOURCE DRAFT, UNCOMPILED. The SAME common-open differential map
used by the frozen residue vector factors through the SAME original nested
adjunction receiver. All maps below are the canonical maps already used in
CommonRefinedAdjunctionSections; no comparison scalar is an argument. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
open ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
open scoped TensorProduct
local macro "rrSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.CommonRefinedAdjunctionSections
    (`ArithCoh.Archimedean.CommonRefinedAdjunctionSections ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalRRSectionRestriction_map
    {X : Scheme} {T : CommRingCat} (L : X.Modules)
    (f : Spec T ⟶ X) [IsOpenImmersion f]
    (M N : ModuleCat T) (J : L.restrict f ≅ tilde M) (e : M ≅ N)
    (W : X.Opens) (hW : IsAffineOpen W) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec) :
    ((rrSections% sectionRestrictionIso) L f M J W hW α hα).hom ≫
      (tilde.functor Γ(X,W)).map ((ModuleCat.extendScalars α.hom).map e.hom) =
    ((rrSections% sectionRestrictionIso) L f N
      (J ≪≫ (tilde.functor T).mapIso e) W hW α hα).hom := by
  have h1 := (affineTildePullbackIso α).hom.naturality e.hom
  have h2 := (Scheme.Modules.restrictFunctorIsoPullback (Spec.map α)).hom.naturality
    ((tilde.functor T).map e.hom)
  simp only [Functor.comp_map] at h1 h2
  simp only [rrSections% sectionRestrictionIso.eq_1, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [← h1]
  erw [← reassoc_of% h2]
  rfl

private theorem originalRRSectionExtension_map
    {X : Scheme} {T : CommRingCat} (L : X.Modules)
    (f : Spec T ⟶ X) [IsOpenImmersion f]
    (M N : ModuleCat T) (J : L.restrict f ≅ tilde M) (e : M ≅ N)
    (W : X.Opens) (hW : IsAffineOpen W) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec) :
    ((rrSections% sectionExtensionIso) L f M J W hW α hα).hom ≫
      (ModuleCat.extendScalars α.hom).map e.hom =
    ((rrSections% sectionExtensionIso) L f N
      (J ≪≫ (tilde.functor T).mapIso e) W hW α hα).hom := by
  have hs := originalRRSectionRestriction_map L f M N J e W hW α hα
  have hΓ := congrArg ((moduleSpecΓFunctor (R := Γ(X,W))).map) hs
  rw [Functor.map_comp] at hΓ
  simp only [rrSections% sectionExtensionIso.eq_1, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  have h3 := (tilde.toTildeΓNatIso (R := Γ(X,W))).inv.naturality
      ((ModuleCat.extendScalars α.hom).map e.hom)
  simp only [Functor.comp_map, Functor.id_map] at h3
  simp only [Iso.app_inv, Category.assoc]
  rw [← h3, reassoc_of% hΓ]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
variable (r : principalRing C σ i a)
local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
    (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
  (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local notation "T" => localizedRing C σ i a r
local notation "U" => Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)
local notation "f" => principalRestriction C σ i a
local notation "g" => localizationMap C σ i a r
local notation "u" => refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)
local notation "α" => commonRefinementRingMap u W hW hRange
local notation "L" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
attribute [-instance] OreLocalization.instSMulOfIsScalarTower
local instance : Algebra ℂ U := affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

/-- Canonical SAME original omegaAdj sections to the extended literal
normal-dual tensor ambient determinant. -/
def originalRRSectionNestedReceiver :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    Γ(L,W) ≃ₗ[U] (U ⊗[T] nestedAdjunctionModule C σ i f g) :=
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
 
  ((rrSections% sectionExtensionIso) L u (nestedAdjunctionModule C σ i f g)
    (omegaAdjNestedIso C σ i f g k b h) W hW α
    (commonRefinementRingMap_spec_comp u W hW hRange)).toLinearEquiv

/-- The exact differential map used in the residue packet, read through its
original nested receiver. This is functoriality of the EXISTING affine map. -/
theorem originalRRSectionDifferential_factor
    (z : Γ(L,W)) :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange z =
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T U
        ((principalKaehlerReceiverEquiv C σ i a r).toLinearMap.baseChange U
          ((normalizedNestedAdjunction C σ i f g k b h hSmooth q).toLinearMap.baseChange U
            (originalRRSectionNestedReceiver C σ i a r k b h W hW hRange z))) := by
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  have hs := originalRRSectionExtension_map L u
    (nestedAdjunctionModule C σ i f g) (principalDifferentialModule C σ i a r)
    (omegaAdjNestedIso C σ i f g k b h)
    ((normalizedNestedAdjunction C σ i f g k b h hSmooth q).toModuleIso ≪≫
      (principalKaehlerReceiverEquiv C σ i a r).toModuleIso)
    W hW α (commonRefinementRingMap_spec_comp u W hW hRange)
  have hz := ConcreteCategory.congr_hom hs z
  apply congrArg (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T U) at hz
  simp only [actualSectionDifferentialEquiv, originalRRSectionNestedReceiver,
    originalPrincipalAdjunctionIso, originalNormalizedAdjunctionIso,
    Functor.mapIso_trans, Iso.trans_assoc, rrSections% singleEtaleKaehlerEquiv.eq_1,
    LinearEquiv.trans_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    Iso.trans_hom, Functor.map_comp, LinearEquiv.toModuleIso_hom] at hz ⊢
  exact hz.symm

/-- Actual arbitrary extended differential input. The resulting original
section is evaluated by the SAME Ψ as the frozen dfG representative. -/
theorem originalRRSectionDifferential_generatorWedge :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    ∀ (x : U ⊗[T] nestedAmbientModule C σ i f g),
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange
      ((originalRRSectionNestedReceiver C σ i a r k b h W hW hRange).symm
        ((originalRRNormalizedGeneratorWedge C σ i f g k b h).baseChange U x)) =
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T U
      ((principalKaehlerReceiverEquiv C σ i a r).toLinearMap.baseChange U
        ((nestedKaehlerProjection C σ i f g).baseChange U x)) := by
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  intro x
  rw [originalRRSectionDifferential_factor, LinearEquiv.apply_symm_apply,
    originalRRNormalizedAdjunction_scalarExtension_generatorWedge]

/-- Canonical section receiver after scalar extension, cancelling only the
actual intermediate common-open scalar ring. At the point this is the
cotangent FIBRE, not the zero module Ω(ℂ/ℂ). -/
def originalRRSectionScalarNestedReceiver :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    ∀ (R : Type*) [CommRing R] [Algebra U R] [Algebra T R] [IsScalarTower T U R],
    (R ⊗[U] Γ(L,W)) ≃ₗ[R] (R ⊗[T] nestedAdjunctionModule C σ i f g) :=
  fun R _ _ _ _ =>
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  ((originalRRSectionNestedReceiver C σ i a r k b h W hW hRange).baseChange U R _ _).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange T U R R
      (nestedAdjunctionModule C σ i f g))

/-- Original differential readback with the common-open differential fibre
retained. No etaleness of a closed point is asserted or needed. -/
def originalRRNestedScalarDifferentialReadback :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    ∀ (R : Type*) [CommRing R] [Algebra U R] [Algebra T R] [IsScalarTower T U R],
    (R ⊗[T] nestedKaehlerModule C σ i f g) →ₗ[R]
      (R ⊗[U] KaehlerDifferential ℂ U) :=
  fun R _ _ _ _ =>
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T U).toLinearMap.baseChange R).comp
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange T U R R
      (principalDifferentialModule C σ i a r)).symm.toLinearMap.comp
        ((principalKaehlerReceiverEquiv C σ i a r).toLinearMap.baseChange R))

set_option maxHeartbeats 1000000 in
private theorem originalRRSectionScalar_tmul_aux :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    ∀ (R : Type*) [CommRing R] [Algebra U R] [Algebra T R] [IsScalarTower T U R]
      (s : R) (y : U ⊗[T] nestedAdjunctionModule C σ i f g),
    s ⊗ₜ[U] KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T U
        ((principalKaehlerReceiverEquiv C σ i a r).toLinearMap.baseChange U
          ((normalizedNestedAdjunction C σ i f g k b h hSmooth q).toLinearMap.baseChange U y)) =
      originalRRNestedScalarDifferentialReadback C σ i a r W hW hRange R
        ((normalizedNestedAdjunction C σ i f g k b h hSmooth q).toLinearMap.baseChange R
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange T U R R
            (nestedAdjunctionModule C σ i f g)) (s ⊗ₜ[U] y))) := by
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  intro R _ _ _ _ s y
  unfold originalRRNestedScalarDifferentialReadback
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul t v =>
      simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        one_smul, LinearEquiv.coe_coe]
      rw [TensorProduct.smul_tmul, ← LinearEquiv.map_smul
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ T U) t,
        ← TensorProduct.tmul_eq_smul_one_tmul]

set_option maxHeartbeats 1000000 in
/-- Literal scalar extension of the SAME Ψ factorization. -/
theorem originalRRSectionDifferential_scalar_factor :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    ∀ (R : Type*) [CommRing R] [Algebra U R] [Algebra T R] [IsScalarTower T U R],
    ∀ (z : R ⊗[U] Γ(L,W)),
    ((actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange).toLinearMap.baseChange R) z =
      originalRRNestedScalarDifferentialReadback C σ i a r W hW hRange R
        ((normalizedNestedAdjunction C σ i f g k b h hSmooth q).toLinearMap.baseChange R
          (originalRRSectionScalarNestedReceiver C σ i a r k b h W hW hRange R z)) := by
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  intro R _ _ _ _ z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s z =>
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, originalRRSectionDifferential_factor]
      unfold originalRRSectionScalarNestedReceiver
      rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
      exact originalRRSectionScalar_tmul_aux C σ i a r k b h hSmooth q W hW hRange R s _

/-- Actual original adjunction on an arbitrary ambient-stalk input, before
reducing to the point fibre. All conormal and scalar maps are fixed by the
original packet; the projection is the actual cotangent quotient map. -/
theorem originalRRSectionDifferential_scalar_generatorWedge :
    letI : Algebra T U := (α).hom.toAlgebra
    letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
    ∀ (R : Type*) [CommRing R] [Algebra U R] [Algebra T R] [IsScalarTower T U R],
    ∀ (x : R ⊗[T] nestedAmbientModule C σ i f g),
    ((actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange).toLinearMap.baseChange R)
      ((originalRRSectionScalarNestedReceiver C σ i a r k b h W hW hRange R).symm
        ((originalRRNormalizedGeneratorWedge C σ i f g k b h).baseChange R x)) =
      originalRRNestedScalarDifferentialReadback C σ i a r W hW hRange R
        ((nestedKaehlerProjection C σ i f g).baseChange R x) := by
  letI : Algebra T U := (α).hom.toAlgebra
  letI : IsScalarTower ℂ T U := commonRefinementScalarTower u W hW hRange (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale T U := commonRefinementRingMap_formallyEtale u W hW hRange
  intro R _ _ _ _ x
  rw [originalRRSectionDifferential_scalar_factor, LinearEquiv.apply_symm_apply,
    originalRRNormalizedAdjunction_scalarExtension_generatorWedge]

end ArithCoh.Faltings.RiemannRochConstruction
