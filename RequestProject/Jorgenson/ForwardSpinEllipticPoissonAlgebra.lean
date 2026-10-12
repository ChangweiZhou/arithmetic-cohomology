module

public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Exact two-stage Poisson algebra on the ORIGINAL arbitrary elliptic spin torus

The original scalar/spin Fourier quadratic is
  (4*pi²/b²)*[(n+delta/2-a(m+epsilon/2))²
                        + b²(m+epsilon/2)²].

Applying the genuine one-variable shifted Poisson formula first
in n and then in m uses parameters

  A = 4*pi*t/b²,    B=A*b²=4*pi*t,

and gives the dual Gram quadratic

  ((k+a*l)²+(b*l)²)/(4*t)

with character exp(2*pi*i*(k*epsilon/2+l*delta/2)).
The two square-root Jacobians multiply to b/(4*pi*t).

This module derives the exact original-kernel exponent, both
Poisson parameters, the period-character phase and the
dual exponent algebra. NO value, asymptotic or operator identity
is installed as an input field.

The full double-infinite-series rearrangement and application of
the two individual Poisson transforms is a separate producer.
No Lean compilation/CI.
-/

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
  field_simp [hb.ne']
  ring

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
  field_simp [hb.ne']
  ring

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
  field_simp [hb.ne',ht.ne',Real.pi_ne_zero]
  ring

/-- These are exactly the two translation phases obtained by
Poisson summation. They are the actual ORIGINAL spin holonomies,
including arbitrary negative integer winding numbers. -/
theorem originalSpinPoisson_character_phase
    (ε δ : Bool) (k l : ℤ) :
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) * (halfTwist ε : ℂ) +
         (l : ℂ) * (halfTwist δ : ℂ))) =
      (halfSpinHolonomy ε)^k * (halfSpinHolonomy δ)^l := by
  have hε :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (halfTwist ε : ℂ)) = halfSpinHolonomy ε := by
    have h := spinHalfFrequency_exp_character ε 0
    simpa [spinHalfFrequencyX,flatFrequency] using h
  have hδ :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (halfTwist δ : ℂ)) = halfSpinHolonomy δ := by
    have h := spinHalfFrequencyY_exp_character δ 0
    simpa [spinHalfFrequencyY,flatFrequency] using h
  have he :
      2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) * (halfTwist ε : ℂ) +
         (l : ℂ) * (halfTwist δ : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        (halfTwist ε : ℂ)) +
      (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        (halfTwist δ : ℂ)) := by ring
  rw [he,Complex.exp_add,← Complex.exp_int_mul,
      ← Complex.exp_int_mul,hε,hδ]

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
    rw [← originalSpinPoissonA_mul_bsq b t hb]
    field_simp [hb.ne']
  have hs :
      Real.sqrt (originalSpinPoissonA b t) =
        Real.sqrt B / b := by
    rw [hA,Real.sqrt_div (le_of_lt hB),
      Real.sqrt_sq_eq_abs,abs_of_pos hb]
  have hBroot : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  rw [hs,show originalSpinPoissonB t = B by rfl]
  field_simp [hb.ne',hBroot.ne']
  rw [Real.sq_sqrt hB.le]
  rfl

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
  simp only [← Complex.ofReal_div,← Complex.ofReal_mul,
    Complex.ofReal_inj]
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  exact spinPoissonJacobian_real_eq_area b t hb ht

end ArithCoh.Jorgenson.ForwardFlatTorus
