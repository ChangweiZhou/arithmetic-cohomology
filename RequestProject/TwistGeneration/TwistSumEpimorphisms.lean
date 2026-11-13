module

public import RequestProject.TwistGeneration.AffineOpenEpimorphisms
public import RequestProject.TwistGeneration.FiniteTwistSumSections
public import RequestProject.TwistGeneration.TwistSumEpimorphismsCore

/-! The actual local-to-global epimorphism criterion for sums of canonical twists.
The spanning premise is supplied by the constructive finite-generator assembly. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ) {A : Type} (n : A → ℤ)

end ArithCoh.TwistGeneration
