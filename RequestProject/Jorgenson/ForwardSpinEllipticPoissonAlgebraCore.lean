module

public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianCore
public import RequestProject.Jorgenson.ForwardFlatTorusSpinHeatSummabilityCore
public import RequestProject.Jorgenson.ForwardSpinShiftedGaussianPoisson
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Original general-period Poisson receiver declarations. Public names and
statements are preserved; extraction and proof-only normalization are recorded
separately. UNCOMPILED candidate until exact checking is recorded. -/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def originalSpinPoissonA (b t : ℝ) : ℝ :=
  4 * Real.pi * t / b ^ 2

def originalSpinPoissonB (t : ℝ) : ℝ :=
  4 * Real.pi * t

theorem originalSpinPoissonA_pos (b t : ℝ)
    (hb : 0 < b) (ht : 0 < t) :
    0 < originalSpinPoissonA b t := by
  unfold originalSpinPoissonA
  positivity

theorem originalSpinPoissonB_pos (t : ℝ) (ht : 0 < t) :
    0 < originalSpinPoissonB t := by
  unfold originalSpinPoissonB
  positivity

theorem originalSpinPoissonA_mul_bsq
    (b t : ℝ) (hb : 0 < b) :
    originalSpinPoissonA b t * b ^ 2 =
      originalSpinPoissonB t := by
  unfold originalSpinPoissonA originalSpinPoissonB
  field_simp [hb.ne'] <;> ring

/-- The literal original heat eigenvalue exponent is exactly the
two-stage Gaussian quadratic, including the 4*pi²/b² scale. -/
theorem spinOriginalHeatExponent_eq_PoissonQuadratic
    (a b t : ℝ) (hb : 0 < b) (ε δ : Bool) (m n : ℤ) :
    t * spinHalfEigenvalue a b ε δ m n =
      Real.pi * originalSpinPoissonA b t *
        (((n : ℝ) + halfTwist δ -
          a * ((m : ℝ) + halfTwist ε)) ^ 2 +
         b ^ 2 * ((m : ℝ) + halfTwist ε) ^ 2) := by
  unfold spinHalfEigenvalue spinHalfFrequencyX spinHalfFrequencyY
    flatTorusEigenvalue originalSpinPoissonA
  field_simp [hb.ne'] <;> ring

/-- The dual exponent is the original metric's true direct
quadratic, NOT the inverse quadratic of the Fourier spectrum. -/
theorem spinDualPoissonExponent_eq_originalMetric
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) (k l : ℤ) :
    Real.pi * (l : ℝ) ^ 2 / originalSpinPoissonA b t +
      Real.pi * ((k : ℝ) + a * (l : ℝ)) ^ 2 /
        originalSpinPoissonB t =
      originalSpinDualQuadratic a b k l / (4 * t) := by
  unfold originalSpinPoissonA originalSpinPoissonB
    originalSpinDualQuadratic
  field_simp [hb.ne',ht.ne',Real.pi_ne_zero] <;> ring

/-- The two one-dimensional Gaussian Jacobians are the exact
Euclidean torus AREA factor b/(4*pi*t); no extra sqrt(b)
or untracked 2*pi can enter the final theta transform. -/
theorem spinPoissonJacobian_real_eq_area
    (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    1 / Real.sqrt (originalSpinPoissonA b t) *
      (1 / Real.sqrt (originalSpinPoissonB t)) =
        b / (4 * Real.pi * t) := by
  let B : ℝ := originalSpinPoissonB t
  have hB : 0 < B := originalSpinPoissonB_pos t ht
  have hA : originalSpinPoissonA b t = B / b ^ 2 := by
    rfl
  have hs :
      Real.sqrt (originalSpinPoissonA b t) =
        Real.sqrt B / b := by
    rw [hA,Real.sqrt_div (le_of_lt hB),
      Real.sqrt_sq_eq_abs,abs_of_pos hb]
  have hBroot : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  rw [hs,show originalSpinPoissonB t = B by rfl]
  field_simp [hb.ne',hBroot.ne']
  rw [Real.sq_sqrt hB.le] <;> rfl

/-- The genuine one-dimensional Gaussian Poisson prefactors have
no complex phase for positive real A,B; their product is the
same real area Jacobian. -/
theorem spinPoissonJacobian_complex_eq_area
    (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    (1 / ((originalSpinPoissonA b t : ℂ) ^ ((1/2 : ℝ) : ℂ))) *
      (1 / ((originalSpinPoissonB t : ℂ) ^ ((1/2 : ℝ) : ℂ))) =
        ((b / (4 * Real.pi * t) : ℝ) : ℂ) := by
  have hA := originalSpinPoissonA_pos b t hb ht
  have hB := originalSpinPoissonB_pos t ht
  rw [← Complex.ofReal_cpow hA.le (1/2 : ℝ),
      ← Complex.ofReal_cpow hB.le (1/2 : ℝ)]
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Real.sqrt_eq_rpow] using
    congrArg (fun x : ℝ => (x : ℂ))
      (spinPoissonJacobian_real_eq_area b t hb ht)

end ArithCoh.Jorgenson.ForwardFlatTorus
