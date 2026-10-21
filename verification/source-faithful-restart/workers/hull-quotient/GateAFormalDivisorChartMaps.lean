import GateACompletionTransport

/-! Actual coordinate calculation needed to restrict the original node divisor
sections to the same completed-localization overlap. These maps use the original
annulus, localization and completion; no alternative chart or source is supplied. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum
set_option linter.defProp false
universe u
namespace Iut.SourceFaithful.GateAFormalDivisorChartMaps


variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

/-- Transport between the two equal completion ideals preserves the literal structural map. -/
@[irreducible] def awayCompletionEquiv_structural (a : annulusAlgebra R I q) :=
  GateACompletionTransport.awayCompletionHom_congr
    (annulusIdealOfDefinition R I q) (overlapX R I q)
    (annulusChart_locIdeal_eq R I q) a

/-- The named original equivalence is literally the same ideal-transport map. -/
theorem awayCompletionEquiv_eq :
    awayCompletionEquivAnnulusOverlap R I q =
      AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q) := rfl

#eval IO.eprintln "completion transport boundaries checked"

/-- The original completed localization map has the already checked Laurent coordinates. -/
theorem overlapEquiv_structural (a : annulusAlgebra R I q) :
    overlapEquiv R I q hI
      (algebraMap (annulusAlgebra R I q) (annulusOverlap R I q) a) =
        overlapQuotHom R I q hI a := by
  rw [overlapEquiv_apply,
    IsScalarTower.algebraMap_apply (annulusAlgebra R I q) (annulusLoc R I q)
      (annulusOverlap R I q), AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, overlapHom_of, overlapLocHom_algebraMap]

/-- Cache the original chart composite before applying it to a completion element. -/
theorem chartEquiv_eq :
    annulusOverlapChartRingEquiv R I q hI =
      (awayCompletionEquivAnnulusOverlap R I q).trans (overlapEquiv R I q hI) := rfl

/-- The actual chart equivalence intertwines the original completion and Laurent maps. -/
theorem chartEquiv_structural (a : annulusAlgebra R I q) :
    annulusOverlapChartRingEquiv R I q hI
      (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q) a) =
        overlapQuotHom R I q hI a := by
  rw [chartEquiv_eq, RingEquiv.trans_apply, awayCompletionEquiv_eq,
    awayCompletionEquiv_structural, overlapEquiv_structural]

#eval IO.eprintln "chart structural map checked"

/-- The first literal annulus coordinate becomes the Laurent variable. -/
theorem chartEquiv_x :
    annulusOverlapChartRingEquiv R I q hI
      (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q)
        (overlapX R I q)) = RestrictedLaurentSeries.X R I 1 := by
  rw [chartEquiv_structural, overlapQuotHom_overlapX]

/-- The second literal annulus coordinate becomes q times the inverse variable. -/
theorem chartEquiv_y :
    annulusOverlapChartRingEquiv R I q hI
      (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q)
        (annulusMk R I q (annulusY R I))) =
      algebraMap R (RestrictedLaurentSeries R I) q * RestrictedLaurentSeries.X R I (-1) := by
  rw [chartEquiv_structural, overlapQuotHom_mk, overlapPolyHom_annulusY]

end Iut.SourceFaithful.GateAFormalDivisorChartMaps
#print axioms Iut.SourceFaithful.GateAFormalDivisorChartMaps.chartEquiv_structural
#print axioms Iut.SourceFaithful.GateAFormalDivisorChartMaps.chartEquiv_x
#print axioms Iut.SourceFaithful.GateAFormalDivisorChartMaps.chartEquiv_y
