module
public import RequestProject.RelativeCanonical.HypersurfaceDeterminant
public import RequestProject.PNSerreDuality.Canonical
public import Mathlib.Algebra.Polynomial.Basic

/-! Local normalization tests for arithmetic-surface adjunction.
The affine test is the genuine hypersurface B[T]/(T); the projective test fixes
the ambient canonical line on P¹. Neither asserts embedding independence. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

variable (R : Type) [CommRing R] [IsDomain R]

/-- Cancellation by the actual polynomial coordinate, with no smoothness oracle. -/
theorem coordinate_regular (a b : Polynomial R)
    (h : a * Polynomial.X = b * Polynomial.X) : a = b :=
  mul_right_cancel₀ Polynomial.X_ne_zero h

/-- The conormal of the coordinate hypersurface is explicitly rank one. -/
def coordinateConormalEquiv :
    (Polynomial R ⧸ hypersurfaceIdeal Polynomial.X)
      ≃ₗ[Polynomial R ⧸ hypersurfaceIdeal Polynomial.X]
      (hypersurfaceIdeal (Polynomial.X : Polynomial R)).Cotangent :=
  hypersurfaceConormalEquiv Polynomial.X (coordinate_regular R)

@[simp] theorem coordinateConormalEquiv_one :
    coordinateConormalEquiv R 1 = equationClass (Polynomial.X : Polynomial R) :=
  hypersurfaceConormalEquiv_one _ _

/-- The ambient P¹ canonical line is exactly the existing O(-2) implementation. -/
example : ArithCoh.Projective.omegaPN R 1 = ArithCoh.Projective.PNTwist R 1 (-2) :=
  ArithCoh.Projective.omegaPN_one R

end ArithCoh.RelativeCanonical
