import RequestProject.Archimedean.ComplexFibreOriginalNormalizedAdjunction
import RequestProject.Archimedean.ComplexFibrePrincipalKaehlerComparison
import RequestProject.Archimedean.BundledDoubleEtaleKaehler

/-!
# Original adjunction on the actual two-stage principal neighborhood

The comparison with differentials of the final localization uses the actual
restriction map and localization map. Formal étaleness comes from these two
localizations. The intermediate normal and quotient data remain the same
literal nested modules used by the normalized original adjunction constructor.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance chartComplexAlgebra_ComplexFibreOriginalPrincipalAdjunction : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i)

abbrev principalRing : CommRingCat :=
  Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a)

abbrev principalRestriction : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ principalRing C σ i a :=
  affineSectionRestriction ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le a)

local instance principalComplexAlgebra : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _

variable (r : principalRing C σ i a)

abbrev localizedRing : CommRingCat := CommRingCat.of (Localization.Away r)

abbrev localizationMap : principalRing C σ i a ⟶ localizedRing C σ i a r :=
  CommRingCat.ofHom (algebraMap (principalRing C σ i a) (Localization.Away r))

local instance localizedComplexAlgebra : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra

/-- Both original affine maps are open immersions because they are the actual
principal localizations, including the first section-ring restriction. -/
instance principalComposite_isOpenImmersion :
    IsOpenImmersion (Spec.map (principalRestriction C σ i a ≫ localizationMap C σ i a r)) := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) (principalRing C σ i a) :=
    (principalRestriction C σ i a).hom.toAlgebra
  letI : IsLocalization.Away a (principalRing C σ i a) :=
    (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).isLocalization_basicOpen a
  haveI : IsOpenImmersion (Spec.map (principalRestriction C σ i a)) :=
    IsOpenImmersion.of_isLocalization (S := principalRing C σ i a) a
  haveI : IsOpenImmersion (Spec.map (localizationMap C σ i a r)) :=
    IsOpenImmersion.of_isLocalization (S := Localization.Away r) r
  rw [Spec.map_comp]
  infer_instance

abbrev principalDifferentialModule : ModuleCat (localizedRing C σ i a r) :=
  ModuleCat.of (localizedRing C σ i a r)
    (KaehlerDifferential ℂ (localizedRing C σ i a r))

/-- The actual nested quotient is identified with differentials of the final
ring by the two canonical localization comparisons. -/
def principalKaehlerReceiverEquiv :
    nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r) ≃ₗ[
      localizedRing C σ i a r] principalDifferentialModule C σ i a r := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) (principalRing C σ i a) :=
    (principalRestriction C σ i a).hom.toAlgebra
  refine @BundledDoubleEtaleKaehler.bundledDoubleEtaleKaehlerEquiv
    (chartRing C.toProjectiveFlatRelativeCurve σ i)
    (principalRing C σ i a) (localizedRing C σ i a r)
    (principalRestriction C σ i a) (localizationMap C σ i a r) _ _ _ ?_ ?_ ?_ ?_
  · exact IsScalarTower.of_algebraMap_eq fun t =>
      (congrArg (fun g => g.hom t)
        (affineSectionScalarMap_restrict (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
          ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le a))).symm
  · letI : Algebra (principalRing C σ i a) (localizedRing C σ i a r) :=
      (localizationMap C σ i a r).hom.toAlgebra
    exact IsScalarTower.of_algebraMap_eq (R := ℂ)
      (S := principalRing C σ i a) (A := localizedRing C σ i a r) fun _ => rfl
  · letI : IsLocalization.Away a (principalRing C σ i a) :=
      (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).isLocalization_basicOpen a
    exact Algebra.FormallyEtale.of_isLocalization (Submonoid.powers a)
  · simpa only [localizationMap, CommRingCat.hom_ofHom, toAlgebra_algebraMap] using
      (Algebra.FormallyEtale.of_isLocalization (R := principalRing C σ i a)
        (Rₘ := Localization.Away r) (Submonoid.powers r))

variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))

/-- The original adjunction line on this actual refinement maps to the Kähler
module of its own ring. No Kähler comparison is supplied as a premise. -/
def originalPrincipalAdjunctionIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).restrict
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
        (principalRestriction C σ i a ≫ localizationMap C σ i a r)) ≅
    tilde (principalDifferentialModule C σ i a r) :=
  originalNormalizedAdjunctionIso C σ i (principalRestriction C σ i a)
      (localizationMap C σ i a r) k b h hSmooth q ≪≫
    (tilde.functor (localizedRing C σ i a r)).mapIso
      (principalKaehlerReceiverEquiv C σ i a r).toModuleIso

/-- The quotient basis has no effect on the normalized original-source map. -/
theorem originalPrincipalAdjunction_quotient_basis_independent
    (q' : Module.Basis (Fin 1) (localizedRing C σ i a r)
      (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r))) :
    originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q =
      originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q' := by
  unfold originalPrincipalAdjunctionIso
  rw [originalNormalizedAdjunction_quotient_basis_independent C σ i
    (principalRestriction C σ i a) (localizationMap C σ i a r) k b h hSmooth q q']

end ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
