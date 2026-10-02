module
public import RequestProject.PNSerreDuality.Trace
public import RequestProject.ProjectiveFiniteness.P0Twist
public import Mathlib.LinearAlgebra.Finsupp.Pi
/-! Honest zero-dimensional normalization: all integer twists have one Laurent monomial. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.ProjectiveFiniteness
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def p0CohomologyCoefficient (n : ℤ) :
    HR (pnBase R 0) (PNTwist R 0 n) 0 ≃ₗ[R] R :=
  (p0TwistH0LaurentEquiv R n).trans
    ((Finsupp.supportedEquivFinsupp ({p0Exponent n} : Set (Fin 1 → ℤ))).trans
      (Finsupp.LinearEquiv.finsuppUnique R R _))
/-- At N=0 the trace is extraction of the coefficient of X0^-1. -/
def pnTraceZero : HR (pnBase R 0) (omegaPN R 0) 0 →ₗ[R] R :=
  (p0CohomologyCoefficient R (-1)).toLinearMap
end ArithCoh.PNSerre
