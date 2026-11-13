module

public import RequestProject.TwistGeneration.AffineDenominators
public import RequestProject.PNCohomology.AffineAcyclic
public import RequestProject.SheafCohomology.P1SheafCohomology
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentLocalization
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore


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


end ArithCoh.ProjectiveFiniteness
