import GateAFormalSectionCoordinates
import GateADirectOverlapRestriction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.defProp false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAFormalForwardSection
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))
local instance : LocallyRingedSpace.IsOpenImmersion (annulusOverlapChart R I q) :=
  isOpenImmersion_annulusOverlapChart _ _ _ (IsNoetherian.noetherian I)
variable {Y : LocallyRingedSpace.{u}}
  (f : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

/-- Exact original forward-overlap section equation, proved BEFORE specializing
the codomain to the very large native glued chain. Its result type is inferred
from the exact original composition theorem, retaining all original image maps. -/
@[irreducible] def forward_restriction (p : MvPolynomial (Fin 2) R) := by
  have hc := GateADirectOverlapRestriction.restrict_invApp_comp_top
    (annulusOverlapChart R I q).toHom f.toHom
    ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm
      (GateANodePolynomialForward.nodePolynomialMap R I q p))
  have hg := GateAFormalSectionCoordinates.global_pullback R I q
    (GateANodePolynomialForward.nodePolynomialMap R I q p)
  have hp := GateAFormalSectionCoordinates.polynomial_completion R I q
    (IsNoetherian.noetherian I) p
  have hgp := hg.trans (congrArg
    (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm hp)
  have hl := congrArg (fun a =>
    (PresheafedSpace.IsOpenImmersion.invApp
      ((annulusOverlapChart R I q).toHom ≫ f.toHom) ⊤).hom a) hgp
  exact hl.symm.trans hc
end Iut.SourceFaithful.GateAFormalForwardSection
#print axioms Iut.SourceFaithful.GateAFormalForwardSection.forward_restriction
