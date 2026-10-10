import RequestProject.Parshin.PicardCompletedIntegralClosure.FractionFieldInstance
import RequestProject.Parshin.PicardTerminalGeometry.IntegralClosure

/-!
# Exact A1 endpoint: actual completed cubic normalization

All algebraic prerequisites except *normality of the toric target* are
assembled from concrete maps/proved lemmas: the original monic cubic,
its injection, the finite map, and an actual fraction-field instance.

The one remaining hypothesis is stated precisely. This file does NOT install
it as an axiom or claim that the normality proof is completed.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardCompletedIntegralClosure

open PicardToricIntegration PicardInvariantNormalization

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

/-- For the *actual completed cubic cover*, normality of the already
constructed formal toric node is now the only remaining commutative-algebra
input to a genuine `IsIntegralClosure` instance. Finiteness and equality
of fraction fields are not additional assumptions. -/
theorem actual_completed_picard_integralClosure_of_node_normal
    (s : R) (hs : s ≠ 0) (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c)
    (hNormal : IsIntegrallyClosed (SeriesNode s)) :
    letI : IsDomain (SeriesNode s) :=
      PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
    let f := completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg
    letI : Algebra (CompletedCover s c) (SeriesNode s) := f.toAlgebra
    letI : Algebra (CompletedCover s c) (FractionRing (SeriesNode s)) :=
      ((algebraMap (SeriesNode s) (FractionRing (SeriesNode s))).comp f).toAlgebra
    IsIntegralClosure (SeriesNode s) (CompletedCover s c)
      (FractionRing (SeriesNode s)) := by
  letI : IsDomain (SeriesNode s) :=
    PicardNodeWeierstrass.completed_node_domain_complete_local_pid s hs hm hchar
  let g := gamma.map (completedBaseMap s).toMonoidHom
  let f := completedCoverMap s c g hg
  letI : Algebra (CompletedCover s c) (SeriesNode s) := f.toAlgebra
  letI : Algebra (CompletedCover s c) (FractionRing (SeriesNode s)) :=
    ((algebraMap (SeriesNode s) (FractionRing (SeriesNode s))).comp f).toAlgebra
  -- Make the two composite scalar actions the canonical algebra actions,
  -- not the separate localization-derived smul instances.
  letI : SMul (CompletedCover s c) (FractionRing (SeriesNode s)) :=
    Algebra.toSMul
  letI : SMul (SeriesNode s) (FractionRing (SeriesNode s)) :=
    Algebra.toSMul
  letI : IsScalarTower (CompletedCover s c) (SeriesNode s)
      (FractionRing (SeriesNode s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsFractionRing (CompletedCover s c) (FractionRing (SeriesNode s)) :=
    completed_cover_fractionRing_instance s hs hm hchar c gamma hg
  letI : Module.Finite (CompletedCover s c) (SeriesNode s) :=
    completedCoverMap_finite s c g hg
  letI : IsIntegrallyClosed (SeriesNode s) := hNormal
  exact PicardTerminalGeometry.finite_normal_isIntegralClosure
    (CompletedCover s c) (SeriesNode s) (FractionRing (SeriesNode s))

end ArithCoh.Parshin.PicardCompletedIntegralClosure
