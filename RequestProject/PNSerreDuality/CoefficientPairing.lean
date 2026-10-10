module
public import RequestProject.PNSerreDuality.PerfectPairing
public import RequestProject.PNSerreDuality.ProjectiveTensorDuality
public import RequestProject.TwistGeneration.ProjectiveCoefficients
/-! Finite-projective coefficient perfectness and its actual evaluation/cup characterization. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.TwistGeneration
open ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
variable (P : Type) [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]
def serreCoefficientDuality_nonnegative {N : ℕ} (hN : 0 < N) (k : ℕ) :
    HR (pnBase R N)
      (PNTwistProjectiveCoefficient R N (Module.Dual R P) (-(k:ℤ)-N-1)) N ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwistProjectiveCoefficient R N P (k:ℤ)) 0) :=
  (PNTwistProjectiveCoefficient_cohomology R N (Module.Dual R P) _ N).trans
    ((extendProjectivePairing R P (HR (pnBase R N) (PNTwist R N (k:ℤ)) 0)
      (serreDualityPN_nonnegative R hN k)).trans
        (PNTwistProjectiveCoefficient_cohomology R N P (k:ℤ) 0).dualMap)
/-- On actual tensor-with sheaf maps, the perfect equivalence is evaluation followed by
actual twist cup product and normalized trace. Such classes span by the coefficient comparison. -/
theorem serreCoefficientDuality_actual {N : ℕ} (hN : 0 < N) (k : ℕ)
    (p : P) (x : HR (pnBase R N) (PNTwist R N (k:ℤ)) 0)
    (y : HR (pnBase R N)
      (PNTwistProjectiveCoefficient R N (Module.Dual R P) (-(k:ℤ)-N-1)) N) :
    serreCoefficientDuality_nonnegative R P hN k y
      (cohomologyLinearMap (pnBase R N)
        (projectiveCoefficientTensorWith (pnBase R N) (PNTwist R N (k:ℤ)) P p) 0 x) =
    serrePairingPN R hN (k:ℤ) x
      (cohomologyLinearMap (pnBase R N)
        (projectiveCoefficientEval (pnBase R N) (PNTwist R N (-(k:ℤ)-N-1))
          (Module.Dual R P) (Module.Dual.eval R P p)) N y) := by
  change extendProjectivePairing R P _ (serreDualityPN_nonnegative R hN k)
    (projectiveCoefficientCohomology (pnBase R N) (PNTwist R N (-(k:ℤ)-N-1))
      (Module.Dual R P) N ⊤ y)
    (projectiveCoefficientCohomology (pnBase R N) (PNTwist R N (k:ℤ)) P 0 ⊤ _) = _
  rw [projectiveCoefficientCohomology_tensorWith, extendProjectivePairing_contract,
    projectiveCoefficientCohomology_spec]
  exact LinearMap.congr_fun
    (LinearMap.congr_fun (serreDualityPN_induced R hN k) _) x
end ArithCoh.PNSerre
