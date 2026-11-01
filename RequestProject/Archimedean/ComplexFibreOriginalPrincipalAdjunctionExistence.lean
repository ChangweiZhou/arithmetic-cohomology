import RequestProject.Archimedean.ComplexFibrePrincipalAdjunctionCover
import RequestProject.Archimedean.ComplexFibreOriginalPrincipalAdjunction

/-!
# Basis-free pointwise existence of the original principal adjunction map

Every point in a chosen original projective chart admits the actual two-step
principal refinement constructed from smoothness and the original conormal
cover. Its original adjunction line is identified with the Kähler module of
the final localization by the named normalized geometric constructor.
Neither the quotient basis nor the conormal factorization is an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction

namespace ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunctionExistence

variable {K : Type} [Field K] [NumberField K]

/-- Pointwise original adjunction to the differentials of the actual refined
ring. The output map is explicitly the named geometric construction applied
to the basis and original-cover factorization constructed by the cover theorem. -/
theorem exists_originalPrincipalAdjunction
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (i : Fin (C.dimension + 1))
    (hSmooth : SmoothOfRelativeDimension 1
      (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (x : complexFibre C.toProjectiveFlatRelativeCurve σ)
    (hx : x ∈ complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i) :
    ∃ (a : chartRing C.toProjectiveFlatRelativeCurve σ i),
      x ∈ (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen a ∧
      ∃ (r : principalRing C σ i a) (k : C.regularImmersion.ι)
        (point : Spec (localizedRing C σ i a r))
        (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
        (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
            (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
          complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
        (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
          (nestedKaehlerModule C σ i (principalRestriction C σ i a)
            (localizationMap C σ i a r)))
        (J : (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).restrict
            (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
              (principalRestriction C σ i a ≫ localizationMap C σ i a r)) ≅
          tilde (principalDifferentialModule C σ i a r)),
        refinedChartMap C.toProjectiveFlatRelativeCurve σ i
          (principalRestriction C σ i a ≫ localizationMap C σ i a r) point = x ∧
        J = originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q := by
  obtain ⟨a, hxa, r, k, point, b, _hOpen, hpoint, h, ⟨q⟩⟩ :=
    ComplexFibrePrincipalAdjunctionCover.exists_principalAdjunctionCover C σ i hSmooth x hx
  exact ⟨a, hxa, r, k, point, b, h, q,
    originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q, hpoint, rfl⟩

end ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunctionExistence
