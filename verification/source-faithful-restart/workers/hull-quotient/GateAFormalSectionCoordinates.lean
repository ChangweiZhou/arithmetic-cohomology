import GateANodePolynomialForward
import GateAFormalChartSections
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAFormalSectionCoordinates
variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

/-- Exact completion form of the literal generic annulus polynomial identity. -/
theorem polynomial_completion (p : MvPolynomial (Fin 2) R) :
    awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q)
      (GateANodePolynomialForward.nodePolynomialMap R I q p) =
    (annulusOverlapChartRingEquiv R I q hI).symm
      (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I)
        (GateANodePolynomialForward.forward R q p)) := by
  apply (annulusOverlapChartRingEquiv R I q hI).injective
  rw [GateAFormalDivisorChartMaps.chartEquiv_structural, RingEquiv.apply_symm_apply]
  exact RingHom.congr_fun (GateANodePolynomialForward.nodePolynomial_forward R I q hI) p

section Sections
variable [IsNoetherianRing R]
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing (awayCompletionIdeal (annulusIdealOfDefinition R I q)
    (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))

/-- On original formal-node global sections, the actual overlap pullback is
exactly the original completion structural map. -/
theorem global_pullback (a : annulusAlgebra R I q) :
    ((annulusOverlapChart R I q).c.app (op ⊤)).hom
      ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm a) =
    (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm
      (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q) a) := by
  apply (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
    (overlapX R I q))).injective
  exact (RingHom.congr_fun
    (GateAFormalChartSections.annulusChartSectionsMap_eq R I q) a).trans
      ((globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
        (overlapX R I q))).apply_symm_apply _).symm
end Sections
end Iut.SourceFaithful.GateAFormalSectionCoordinates
#print axioms Iut.SourceFaithful.GateAFormalSectionCoordinates.polynomial_completion
#print axioms Iut.SourceFaithful.GateAFormalSectionCoordinates.global_pullback
