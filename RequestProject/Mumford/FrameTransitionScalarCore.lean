module

public import Mathlib.Algebra.Module.Equiv.Defs

/-! The exact coefficient of an actual rank-one frame change. This definition
is extracted from the original norm-square interface without changing its name
or mathematical body. -/

@[expose] public section
noncomputable section
namespace ArithCoh.Mumford.FiniteNormSquare
variable {R X X' : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']

/-- The determinant-like transition between two GENUINE free
rank-one frames under a specified original linear equivalence.
This is a coefficient in R, not a unit chosen by assumption. -/
def frameTransitionScalar
    (e : X ≃ₗ[R] R) (e' : X' ≃ₗ[R] R)
    (u : X ≃ₗ[R] X') : R :=
  e' (u (e.symm 1))

end ArithCoh.Mumford.FiniteNormSquare
