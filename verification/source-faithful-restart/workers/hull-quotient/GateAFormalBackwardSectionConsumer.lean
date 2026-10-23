import GateAFormalBackwardSections
import GateADirectOverlapRestriction
/-! Exact backward section restriction through the original
inversion chart, with the coordinate polynomial transported by equality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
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
  letI := LocallyRingedSpace.IsOpenImmersion.of_isIso
    (annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom
  letI := isOpenImmersion_annulusOverlapChartY R I q (IsNoetherian.noetherian I)
  exact LocallyRingedSpace.IsOpenImmersion.comp _ _

variable {Y : LocallyRingedSpace.{u}}
  (f : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

set_option linter.defProp false in
/-- The original neighboring-node pullback of a polynomial global section is the
global section of its backward Laurent image (original inversion gluing).
Its proposition is inferred from the checked generic equations, so no concrete
normalization of the completed rings is required. -/
@[irreducible] def backward_global (p : MvPolynomial (Fin 2) R) := by
  have hp := RingHom.congr_fun
    (GateANodePolynomialBackward.nodePolynomial_backward R I q (IsNoetherian.noetherian I)) p
  rw [RingHom.comp_apply, RingHom.comp_apply] at hp
  exact (GateAFormalBackwardSections.global_pullback R I q (IsNoetherian.noetherian I) _).trans
    (congrArg (fun a => (globalSectionsEquiv (awayCompletionIdeal
      (annulusIdealOfDefinition R I q) (overlapX R I q))).symm
      ((annulusOverlapChartRingEquiv R I q (IsNoetherian.noetherian I)).symm a)) hp)

/-- Generic: if the pullback of a global section `s` along an open immersion `g`
is `t`, then pushing `t` forward along `g ≫ f` is the restriction of the
pushforward of `s` along `f`. -/
theorem restrict_of_pullback {Z X W : LocallyRingedSpace.{u}} (g : Z ⟶ X) (h : X ⟶ W)
    [LocallyRingedSpace.IsOpenImmersion g] [LocallyRingedSpace.IsOpenImmersion h]
    (s : X.presheaf.obj (op ⊤)) (t : Z.presheaf.obj (op ⊤))
    (hst : (g.c.app (op ⊤)).hom s = t) :
    (PresheafedSpace.IsOpenImmersion.invApp (g.toHom ≫ h.toHom) ⊤).hom t =
      (W.presheaf.map (homOfLE (GateADirectOverlapRestriction.compositeImage_le
        g.toHom h.toHom)).op).hom ((PresheafedSpace.IsOpenImmersion.invApp h.toHom ⊤).hom s) := by
  rw [← hst]
  exact GateADirectOverlapRestriction.restrict_invApp_comp_top g.toHom h.toHom s

set_option linter.defProp false in
/-- Exact backward section restriction through the original inversion chart:
the restriction of the original node section of `p` to the backward overlap is
the section of its backward Laurent image (proposition inferred, see `#check`). -/
@[irreducible] def backward_restriction (p : MvPolynomial (Fin 2) R) :=
  restrict_of_pullback
    ((annulusChartTransitionInvSpf R I q (IsNoetherian.noetherian I)).hom ≫
      annulusOverlapChartY R I q) f _ _ (backward_global R I q p)

#check @backward_restriction
end Iut.SourceFaithful.GateAFormalBackwardSectionConsumer
#print axioms Iut.SourceFaithful.GateAFormalBackwardSectionConsumer.backward_restriction
