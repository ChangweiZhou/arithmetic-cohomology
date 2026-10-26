module
public import RequestProject.ProjectiveTwists.PNTwistP1Comparison
public import RequestProject.RelativeCanonical.ProjectiveCanonicalLineCore
/-! The explicit projective canonical twist. No arbitrary-scheme dualizing assertion. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Projective
variable (R : Type) [CommRing R]
@[simp] theorem omegaPN_one : omegaPN R 1 = PNTwist R 1 (-2) := rfl
/-- Compatibility with the already constructed actual projective-line sheaf. -/
def omegaPN_p1_iso : omegaPN R 1 ≅ ArithCoh.P1Geom.P1Twist R (-2) :=
  PNTwist_p1_iso R (-2)
end ArithCoh.Projective
