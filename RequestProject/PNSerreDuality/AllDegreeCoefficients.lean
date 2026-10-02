module
public import RequestProject.PNSerreDuality.AllDegrees
public import RequestProject.PNSerreDuality.ProjectiveTensorDuality
public import RequestProject.TwistGeneration.ProjectiveCoefficients
/-! All-degree finite-projective coefficient comparison, without bases of nonfree coefficients. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.TwistGeneration
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
variable (P : Type) [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]
/-- The coefficient comparison on actual cohomology, in the honest natural degree range.
Its actual trace/evaluation characterization and naturality are separate theorems. -/
def serreCoefficientComparison (N q : ℕ) (hq : q ≤ N) (n : ℤ) :
    HR (pnBase R N)
      (PNTwistProjectiveCoefficient R N (Module.Dual R P) (-n-N-1)) (N-q) ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwistProjectiveCoefficient R N P n) q) :=
  (PNTwistProjectiveCoefficient_cohomology R N (Module.Dual R P) _ _).trans
    ((extendProjectivePairing R P (HR (pnBase R N) (PNTwist R N n) q)
      (serreDualityPN R N q hq n)).trans
        (PNTwistProjectiveCoefficient_cohomology R N P n q).dualMap)
/-- Naturality is an actual equality of the coefficient cohomology maps. -/
theorem serreCoefficientComparison_natural
    {Q : Type} [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q]
    (f : P →ₗ[R] Q) (N q : ℕ) (hq : q ≤ N) (n : ℤ)
    (x : HR (pnBase R N)
      (PNTwistProjectiveCoefficient R N (Module.Dual R Q) (-n-N-1)) (N-q))
    (y : HR (pnBase R N) (PNTwistProjectiveCoefficient R N P n) q) :
    serreCoefficientComparison R P N q hq n
      (cohomologyLinearMap (pnBase R N)
        (projectiveCoefficientMap (pnBase R N) (PNTwist R N (-n-N-1)) f.dualMap) (N-q) x) y =
    serreCoefficientComparison R Q N q hq n x
      (cohomologyLinearMap (pnBase R N)
        (projectiveCoefficientMap (pnBase R N) (PNTwist R N n) f) q y) := by
  change extendProjectivePairing R P _ (serreDualityPN R N q hq n)
    (PNTwistProjectiveCoefficient_cohomology R N (Module.Dual R P) _ _ _)
    (PNTwistProjectiveCoefficient_cohomology R N P n q y) =
    extendProjectivePairing R Q _ (serreDualityPN R N q hq n)
    (PNTwistProjectiveCoefficient_cohomology R N (Module.Dual R Q) _ _ x)
    (PNTwistProjectiveCoefficient_cohomology R N Q n q _)
  rw [PNTwistProjectiveCoefficient_naturality, PNTwistProjectiveCoefficient_naturality]
  exact extendProjectivePairing_natural R P _ (serreDualityPN R N q hq n) f _ _
end ArithCoh.PNSerre
