module

public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentLocalization

public import RequestProject.TwistGeneration.AffineDenominators
public import RequestProject.PNCohomology.AffineAcyclic
public import RequestProject.SheafCohomology.P1SheafCohomology
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentLocalization


/-! Genuine quasicoherent module sheaves localize on every affine open and
have vanishing actual sheaf cohomology in every positive degree. The localization
property is derived from the canonical affine tilde comparison, through the
existing denominator-clearing lemmas; it is not an additional hypothesis. -/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.TwistGeneration ArithCoh.AffineAcyclic

namespace ArithCoh.ProjectiveFiniteness

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]

/-- Actual sheaf cohomology of a quasicoherent module vanishes on any affine
open in every positive degree, without finite-generation assumptions. -/
theorem affine_Hq_subsingleton_of_isQuasicoherent {U : X.Opens} (hU : IsAffineOpen U)
    (q : ℕ) (hq : 0 < q) : Subsingleton ((modAb F).H' q U) :=
  affine_Hq_subsingleton_of_localizesOn hU (localizesOn_of_isQuasicoherent F hU) q hq

end ArithCoh.ProjectiveFiniteness
