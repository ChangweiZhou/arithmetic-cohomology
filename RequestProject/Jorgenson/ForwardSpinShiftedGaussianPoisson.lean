module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Genuine shifted, oscillatory Gaussian Poisson summation

This is the analytic producer needed for the *actual* elliptic half-spin
heat trace, not an abstract or square-only substitute.

For A>0 and real shifts u,v, the integer Gaussian with both spatial
translation and Floquet modulation satisfies

  Σ_(n∈Z) e^{-π A(n+u)^2 + 2π i v(n+u)}
    = A^{-1/2} Σ_(k∈Z) e^{-π(k-v)^2/A} e^{2π i k u}.

The proof below reduces to Mathlib's ACTUAL
Complex.tsum_exp_neg_quadratic, whose complex linear parameter
B=-A*u+i*v simultaneously captures the shift and modulation.
It does not postulate a Poisson transform or spectral constant.

Two applications (one in the n frequency, one in the m frequency)
produce the full arbitrary-Re(tau) spin theta transformation with
the correct Z/2 holonomy multiplier. No Lean compilation/CI.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Literal original real-spatial-shift and Floquet-frequency-modulation
kernel, with no prescribed transformed value. -/
def shiftedModulatedGaussian (A u v : ℝ) (n : ℤ) : ℂ :=
  Complex.exp
    (-(Real.pi : ℂ) * (A : ℂ) * ((n : ℂ) + (u : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) *
        ((n : ℂ) + (u : ℂ)))

/-- The genuine Poisson dual kernel: its Gaussian is centered at v,
while the phase remembers the original position u. -/
def shiftedModulatedFourierGaussian (A u v : ℝ) (k : ℤ) : ℂ :=
  Complex.exp
    (-(Real.pi : ℂ) / (A : ℂ) * ((k : ℂ) - (v : ℂ)) ^ 2) *
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ))

/-- The TRUE one-dimensional Poisson formula with both shifts.
The linear-coefficient parameter in the imported Gaussian theorem
is computed from A,u,v; it is NOT an extra hypothesis. -/
theorem shiftedModulatedGaussian_poisson
    (A u v : ℝ) (hA : 0 < A) :
    (∑' n : ℤ, shiftedModulatedGaussian A u v n) =
      (1 / ((A : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) *
        (∑' k : ℤ, shiftedModulatedFourierGaussian A u v k) := by
  let B : ℂ := -(A : ℂ) * (u : ℂ) + Complex.I * (v : ℂ)
  let C : ℂ :=
    -(Real.pi : ℂ) * (A : ℂ) * (u : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (u : ℂ)
  have hAcomplex : 0 < (A : ℂ).re := by
    simpa only [Complex.ofReal_re] using hA
  have hA0 : (A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hA.ne'
  have hleft (n : ℤ) :
      shiftedModulatedGaussian A u v n =
        Complex.exp C *
          Complex.exp
            (-(Real.pi : ℂ) * (A : ℂ) * (n : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * B * (n : ℂ)) := by
    unfold shiftedModulatedGaussian
    rw [← Complex.exp_add]
    congr 1
    dsimp [C,B]
    ring
  have hright (k : ℤ) :
      Complex.exp C *
        Complex.exp (-(Real.pi : ℂ) / (A : ℂ) *
          ((k : ℂ) + Complex.I * B) ^ 2) =
        shiftedModulatedFourierGaussian A u v k := by
    unfold shiftedModulatedFourierGaussian
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [C,B]
    field_simp [hA0]
    ring_nf
    simp [Complex.I_sq] <;> ring
  have hp := Complex.tsum_exp_neg_quadratic hAcomplex B
  have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [← hhalf] at hp
  calc
    (∑' n : ℤ, shiftedModulatedGaussian A u v n) =
        Complex.exp C *
          (∑' n : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (A : ℂ) * (n : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * B * (n : ℂ))) := by
      simp_rw [hleft]
      rw [tsum_mul_left]
    _ = Complex.exp C *
        ((1 / ((A : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) *
          (∑' k : ℤ,
            Complex.exp (-(Real.pi : ℂ) / (A : ℂ) *
              ((k : ℂ) + Complex.I * B) ^ 2))) := by rw [hp]
    _ = (1 / ((A : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) *
        (∑' k : ℤ, Complex.exp C *
          Complex.exp (-(Real.pi : ℂ) / (A : ℂ) *
            ((k : ℂ) + Complex.I * B) ^ 2)) := by
      rw [tsum_mul_left]
      ring
    _ = (1 / ((A : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) *
        (∑' k : ℤ, shiftedModulatedFourierGaussian A u v k) := by
      congr 1
      apply tsum_congr
      intro k
      exact hright k

/-- The true unmodulated half-spin theta is a specialization,
including the correct real-positive Fourier Gaussian and complex
unitary character phase, not a manually inserted theta identity. -/
theorem shiftedRealGaussian_poisson
    (A u : ℝ) (hA : 0 < A) :
    (∑' n : ℤ, Complex.exp
      (-(Real.pi : ℂ) * (A : ℂ) * ((n : ℂ) + (u : ℂ)) ^ 2)) =
      (1 / ((A : ℂ) ^ ((1 / 2 : ℝ) : ℂ))) *
        (∑' k : ℤ, shiftedModulatedFourierGaussian A u 0 k) := by
  simpa only [shiftedModulatedGaussian, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero] using
      shiftedModulatedGaussian_poisson A u 0 hA

end ArithCoh.Jorgenson.ForwardFlatTorus
