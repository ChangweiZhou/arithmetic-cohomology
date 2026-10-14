module

public import RequestProject.Jorgenson.ForwardKroneckerRationalRow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The actual square-Epstein Kronecker row remainder at s=1

The complete m-th positive-frequency reciprocal-quadratic row is
  R_m = 1/m² + 2*sum_{n>=1} 1/(m²+n²).

For m>0 the genuine cotangent Mittag-Leffler theorem gives
  R_m = (pi/m)*coth(pi*m).

Subtracting the independently computed continuum row integral
  integral_{R} dx/(m²+x²) = pi/m
leaves exactly
  2*pi*q_m/[m*(1-q_m)],  q_m=exp(-2*pi*m).

The right side is an exponentially decaying, explicit eta-product row.
Neither a Kronecker finite part nor an eta determinant value is assumed.
This module does not yet prove uniform convergence in the zeta parameter
or the full sum over m. Its continuum normalization is attached by
ForwardKroneckerActualRowAtOne.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardKronecker

open Complex

def kroneckerRowSum (m : ℝ) : ℂ :=
  1 / (m : ℂ) ^ 2 +
    2 * ∑' n : ℕ, (1 : ℂ) /
      ((m : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2)

def kroneckerRowIntegral (m : ℝ) : ℂ :=
  (Real.pi : ℂ) / (m : ℂ)

def kroneckerRowRemainder (m : ℝ) : ℂ :=
  kroneckerRowSum m - kroneckerRowIntegral m

def kroneckerNome (m : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * m)

/-- The genuine Fourier row's exact finite contribution at s=1.
This combines the cotangent sum and the continuum subtraction, without
any regularized-determinant constant as a hypothesis. -/
theorem kroneckerRowRemainder_eq (m : ℝ) (hm : 0 < m) :
    kroneckerRowRemainder m =
      (2 * (Real.pi : ℂ) * (kroneckerNome m : ℂ)) /
        ((m : ℂ) * (1 - (kroneckerNome m : ℂ))) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hq0 : 0 < kroneckerNome m := Real.exp_pos _
  have hq1 : kroneckerNome m < 1 := by
    unfold kroneckerNome
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hq : (1 : ℂ) - (kroneckerNome m : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hq1).ne'
  dsimp only [kroneckerNome] at hq
  have hrow := (quadraticRow_hasSum m hm).tsum_eq
  unfold kroneckerRowRemainder kroneckerRowSum
    kroneckerRowIntegral kroneckerNome
  rw [hrow]
  generalize hnome : (Real.exp (-2 * Real.pi * m) : ℂ) = q at hq ⊢
  field_simp [hm0, hq] <;> ring

end ArithCoh.Jorgenson.ForwardKronecker
