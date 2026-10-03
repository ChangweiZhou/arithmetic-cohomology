module
public import RequestProject.PNSerreDuality.AllDegreeCoefficients
public import RequestProject.ProjectiveFiniteness.P0Twist
public import RequestProject.DRR.SteinitzDual
public import RequestProject.DRR.ModuleDet

/-!
# Atomic determinant-class Serre duality

The comparison is the existing actual Čech/cup/normalized-trace pairing on
projective twists with finite-projective coefficients. This file takes its
class in Pic(R), without constructing arbitrary-complex duality and without
asserting a terminating resolution or higher-cohomology vanishing on a curve.
-/

@[expose] public section
noncomputable section
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.TwistGeneration
open scoped TensorProduct
namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R]
variable (P : Type) [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]

/-- Actual coefficient-twist cohomology is finite, by its tensor comparison. -/
instance coefficientCohomologyFinite (N : ℕ) (n : ℤ) (q : ℕ) :
    Module.Finite R (HR (pnBase R N) (PNTwistProjectiveCoefficient R N P n) q) := by
  haveI := ArithCoh.ProjectiveFiniteness.pntwist_cohomology_finite R N n q
  exact Module.Finite.equiv (PNTwistProjectiveCoefficient_cohomology R N P n q).symm

/-- For positive ambient dimension, the actual coefficient cohomology is
projective because atomic twist cohomology is free. -/
theorem coefficientCohomologyProjective {N : ℕ} (hN : 0 < N) (n : ℤ) (q : ℕ) :
    Module.Projective R
      (HR (pnBase R N) (PNTwistProjectiveCoefficient R N P n) q) := by
  haveI := pn_sheafHq_free (R := R) hN n q
  exact Module.Projective.of_equiv
    (PNTwistProjectiveCoefficient_cohomology R N P n q).symm

variable [IsDomain R] [IsDedekindDomain R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The determinant of the actual Serre-dual coefficient cohomology is the
inverse determinant class. This is the atomic class input to the chosen-
resolution route to SERRE-λ; it is not geometric duality for a whole curve. -/
theorem modDet_serreCoefficient {N : ℕ} (hN : 0 < N)
    (q : ℕ) (hq : q ≤ N) (n : ℤ) :
    DRR.modDet (R := R) K
      (HR (pnBase R N)
        (PNTwistProjectiveCoefficient R N (Module.Dual R P) (-n-N-1)) (N-q)) =
      (DRR.modDet (R := R) K
        (HR (pnBase R N) (PNTwistProjectiveCoefficient R N P n) q))⁻¹ := by
  haveI := coefficientCohomologyProjective R P hN n q
  rw [DRR.modDet_congr (R := R) K (PNSerre.serreCoefficientComparison R P N q hq n)]
  rw [DRR.modDet_of_projective, DRR.modDet_of_projective, DRR.stClass_dual]

end ArithCoh.SerreLambda
