import GateAFormalBackwardSections
import GateADirectOverlapRestriction
/-! UNVERIFIED DRAFT. Exact backward section restriction through the original
inversion chart, with the coordinate polynomial transported by equality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.defProp false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAFormalBackwardSectionConsumer
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
local instance : IsAdicRing (annulusIdealOfDefinition R I q) :=
  annulus_isAdicRing _ _ _ (IsNoetherian.noetherian I)
local instance : IsAdicRing
    (awayCompletionIdeal (annulusIdealOfDefinition R I q) (overlapX R I q)) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (IsNoetherian.noetherian I))

local instance backward_open : LocallyRingedSpace.IsOpenImmersion
    ((annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q) := by
  letI := LocallyRingedSpace.IsOpenImmersion.ofIso
    (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I))
  letI := isOpenImmersion_annulusOverlapChartY R I q (IsNoetherian.noetherian I)
  exact LocallyRingedSpace.IsOpenImmersion.comp _ _

variable {Y : LocallyRingedSpace.{u}}
  (f : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

@[irreducible] def backward_restriction (p : MvPolynomial (Fin 2) R) := by
  let g := (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
    annulusOverlapChartY R I q
  have hc := GateADirectOverlapRestriction.restrict_invApp_comp_top g.toHom f.toHom
    ((globalSectionsEquiv (annulusIdealOfDefinition R I q)).symm
      (GateANodePolynomialForward.nodePolynomialMap R I q p))
  have hg := GateAFormalBackwardSections.global_pullback R I q
    (IsNoetherian.noetherian I) (GateANodePolynomialForward.nodePolynomialMap R I q p)
  have hp := RingHom.congr_fun
    (GateANodePolynomialBackward.nodePolynomial_backward R I q
      (IsNoetherian.noetherian I)) p
  have hgp := hg.trans (congrArg (fun a =>
    (globalSectionsEquiv (awayCompletionIdeal (annulusIdealOfDefinition R I q)
      (overlapX R I q))).symm
      ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm a)) hp)
  have hl := congrArg (fun a =>
    (PresheafedSpace.IsOpenImmersion.invApp (g.toHom ≫ f.toHom) ⊤).hom a) hgp
  exact hl.symm.trans hc
end Iut.SourceFaithful.GateAFormalBackwardSectionConsumer
#print axioms Iut.SourceFaithful.GateAFormalBackwardSectionConsumer.backward_restriction
