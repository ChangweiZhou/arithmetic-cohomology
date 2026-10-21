import FormalSchemes.SpfGamma
import FormalSchemes.TateOverlapImmersion

/-! The actual formal overlap-chart morphism acts on global sections by its
original completed-localization structural map. This is the required sheaf/ring
naturality input for gluing the original quadratic-divisor coefficients. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAFormalChartSections
section OpenImmersionNaturality
variable {X Y : PresheafedSpace CommRingCat.{u}} (f : X ⟶ Y)
  [PresheafedSpace.IsOpenImmersion f]

/-- Inverse structure-sheaf maps commute with restriction on the literal
image opens. This is the pointwise form used for original node coefficients. -/
theorem invApp_restrict (U V : Opens X) (h : V ≤ U)
    (s : X.presheaf.obj (op U)) :
    (PresheafedSpace.IsOpenImmersion.invApp f V).hom
      ((X.presheaf.map (homOfLE h).op).hom s) =
    (Y.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor f).op.map
      (homOfLE h).op)).hom
      ((PresheafedSpace.IsOpenImmersion.invApp f U).hom s) := by
  exact congrArg (fun k : X.presheaf.obj (op U) ⟶
      Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f).obj V)) =>
        k.hom s)
    (PresheafedSpace.IsOpenImmersion.inv_naturality f (homOfLE h).op)
end OpenImmersionNaturality

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R)
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing R I q (IsNoetherian.noetherian I)
local instance : IsAdicRing
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _ (annulusIdealOfDefinition_fg R I q (IsNoetherian.noetherian I))

/-- The global-section map of the literal original annulus overlap chart. -/
def annulusChartSectionsMap : annulusAlgebra R I q →+*
    awayCompletion (annulusIdealOfDefinition R I q) (overlapX R I q) :=
  globalSectionsMap (annulusIdealOfDefinition R I q)
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))
    (annulusOverlapChart R I q)

theorem annulusChartSectionsMap_eq :
    annulusChartSectionsMap R I q =
      awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q) := by
  exact globalSectionsMap_locallyRingedSpaceMap
    (annulusIdealOfDefinition R I q)
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q))
    (awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q))
    (le_comap_awayCompletionHom (annulusIdealOfDefinition R I q) (overlapX R I q))
end Iut.SourceFaithful.GateAFormalChartSections
#print axioms Iut.SourceFaithful.GateAFormalChartSections.annulusChartSectionsMap_eq

#print axioms Iut.SourceFaithful.GateAFormalChartSections.invApp_restrict
