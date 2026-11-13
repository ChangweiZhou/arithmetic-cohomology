module

public import RequestProject.TwistGeneration.FiniteTwistSums
public import RequestProject.TwistGeneration.FiniteTwistSumSectionsCore

/-! The genuine section map from a sum of twists is onto whenever the images
of its actual summand frames span the target chart module. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ) {A : Type} (n : A → ℤ)

end ArithCoh.TwistGeneration
