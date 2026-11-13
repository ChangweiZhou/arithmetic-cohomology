import RequestProject.Archimedean.AffinePrincipalKaehlerTensorBasis
import RequestProject.Archimedean.ComplexFibreOriginalChartRefinement
import RequestProject.Archimedean.ComplexFibreNormalizedNestedAdjunction

/-!
# Actual principal common refinements for normalized adjunction

Generic-fibre smoothness constructs a principal neighborhood with an actual
rank-one basis of the first scalar extension of the original Kähler module.
A second principal localization reaches an original arithmetic conormal chart.
The quotient basis is then base changed, without flattening the literal nested
module. The final existence theorem assumes neither a basis nor a factorization.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibrePrincipalAdjunctionCover

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance originalSectionAlgebra :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- Sections of the actual first principal open, rather than an abstract ring. -/
abbrev principalSectionRing (a : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    CommRingCat :=
  Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,
    (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a)

/-- The first ring map is the actual structure-sheaf restriction. -/
abbrev principalSectionMap (a : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ principalSectionRing C σ i a :=
  affineSectionRestriction
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le a)

/-- The second ring is the literal principal localization of the first. -/
abbrev principalLocalizationRing (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
    (r : principalSectionRing C σ i a) : CommRingCat :=
  CommRingCat.of (Localization.Away r)

/-- The second ring map is the canonical localization map. -/
abbrev principalLocalizationMap (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
    (r : principalSectionRing C σ i a) :
    principalSectionRing C σ i a ⟶ principalLocalizationRing C σ i a r :=
  CommRingCat.ofHom (algebraMap (principalSectionRing C σ i a) (Localization.Away r))

/-- The restriction-defined map really is the affine presentation of the
principal open. This is a geometric equality of the actual morphisms. -/
theorem principalRefinedChartMap_eq_fromSpec
    (a : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    refinedChartMap C.toProjectiveFlatRelativeCurve σ i (principalSectionMap C σ i a) =
      ((complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).basicOpen a).fromSpec := by
  exact (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).map_fromSpec
      ((complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).basicOpen a)
      (homOfLE ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le a)).op

/-- Both actual principal maps compose to an open immersion. -/
theorem principalComposite_isOpenImmersion
    (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
    (r : principalSectionRing C σ i a) :
    IsOpenImmersion (Spec.map
      (principalSectionMap C σ i a ≫ principalLocalizationMap C σ i a r)) := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (principalSectionRing C σ i a) := (principalSectionMap C σ i a).hom.toAlgebra
  letI : IsLocalization.Away a (principalSectionRing C σ i a) :=
    (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).isLocalization_basicOpen a
  letI : IsOpenImmersion (Spec.map (principalSectionMap C σ i a)) :=
    IsOpenImmersion.of_isLocalization a
  rw [Spec.map_comp]
  infer_instance

/-- The second basis is literally the base change of the first one, on the
same nested carrier consumed by the checked normalized adjunction map. -/
def principalNestedBasis
    (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
    (r : principalSectionRing C σ i a)
    (q0 : letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) (principalSectionRing C σ i a) :=
        (principalSectionMap C σ i a).hom.toAlgebra
      Module.Basis (Fin 1) (principalSectionRing C σ i a)
        (principalSectionRing C σ i a ⊗[chartRing C.toProjectiveFlatRelativeCurve σ i]
          KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))) :
    Module.Basis (Fin 1) (principalLocalizationRing C σ i a r)
      (nestedKaehlerModule C σ i (principalSectionMap C σ i a)
        (principalLocalizationMap C σ i a r)) := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (principalSectionRing C σ i a) := (principalSectionMap C σ i a).hom.toAlgebra
  letI : Algebra (principalSectionRing C σ i a) (principalLocalizationRing C σ i a r) :=
    (principalLocalizationMap C σ i a r).hom.toAlgebra
  exact q0.baseChange (principalLocalizationRing C σ i a r)

/-- Every specified point in the specified original projective chart lies in
an actual two-step principal refinement that factors through an original
conormal chart and has a constructed rank-one nested Kähler basis. -/
theorem exists_principalAdjunctionCover
    (hSmooth : SmoothOfRelativeDimension 1
      (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (x : complexFibre C.toProjectiveFlatRelativeCurve σ)
    (hx : x ∈ complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i) :
    ∃ (a : chartRing C.toProjectiveFlatRelativeCurve σ i),
      x ∈ (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a ∧
      ∃ (r : principalSectionRing C σ i a) (k : C.regularImmersion.ι)
        (point : Spec (principalLocalizationRing C σ i a r))
        (aMap : Spec (principalLocalizationRing C σ i a r) ⟶
          (conormalCover C k).toScheme),
        IsOpenImmersion (Spec.map
          (principalSectionMap C σ i a ≫ principalLocalizationMap C σ i a r)) ∧
        refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (principalSectionMap C σ i a ≫ principalLocalizationMap C σ i a r) point = x ∧
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
            (principalSectionMap C σ i a ≫ principalLocalizationMap C σ i a r) ≫
          complexFibreι C.toProjectiveFlatRelativeCurve σ = aMap ≫ (conormalCover C k).ι) ∧
        Nonempty (Module.Basis (Fin 1) (principalLocalizationRing C σ i a r)
          (nestedKaehlerModule C σ i (principalSectionMap C σ i a)
            (principalLocalizationMap C σ i a r))) := by
  obtain ⟨a, hxa, q0⟩ := exists_affine_principalKaehlerTensorBasis
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreMap_smoothOfRelativeDimensionOne C.toProjectiveFlatRelativeCurve σ hSmooth)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
    (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i) x hx
  let hW := (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).basicOpen a
  let point0 : Spec (principalSectionRing C σ i a) := hW.primeIdealOf ⟨x, hxa⟩
  have hpoint0 : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalSectionMap C σ i a) point0 = x := by
    rw [principalRefinedChartMap_eq_fromSpec]
    exact hW.fromSpec_primeIdealOf ⟨x, hxa⟩
  obtain ⟨k, r, point, aMap, hpoint, hfactor⟩ :=
    complexFibre_exists_originalConormal_refinement C σ i
      (principalSectionMap C σ i a) point0
  refine ⟨a, hxa, r, k, point, aMap,
    principalComposite_isOpenImmersion C σ i a r, ?_, hfactor, ?_⟩
  · change (Spec.map
        (principalSectionMap C σ i a ≫ principalLocalizationMap C σ i a r) ≫
      (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).fromSpec)
        point = x
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.comp_apply, hpoint]
    exact hpoint0
  · exact ⟨principalNestedBasis C σ i a r q0.some⟩

end ArithCoh.Archimedean.ComplexFibrePrincipalAdjunctionCover
