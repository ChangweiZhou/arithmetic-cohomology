module
public import RequestProject.PNSerreDuality.ZeroDimension
public import Mathlib.LinearAlgebra.Dual.Defs
/-! Zero-dimensional coordinate duality in every integer twist. -/
@[expose] public section
noncomputable section
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def p0CoordinateDuality (n : ℤ) :
    HR (pnBase R 0) (PNTwist R 0 (-n-1)) 0 ≃ₗ[R]
      Module.Dual R (HR (pnBase R 0) (PNTwist R 0 n) 0) :=
  (p0CohomologyCoefficient R (-n-1)).trans
    ((LinearMap.ringLmapEquivSelf R R R).symm.trans
      (p0CohomologyCoefficient R n).dualMap)
@[simp] theorem p0CoordinateDuality_apply (n : ℤ)
    (y : HR (pnBase R 0) (PNTwist R 0 (-n-1)) 0)
    (x : HR (pnBase R 0) (PNTwist R 0 n) 0) :
    p0CoordinateDuality R n y x =
      p0CohomologyCoefficient R n x * p0CohomologyCoefficient R (-n-1) y := rfl
end ArithCoh.PNSerre
