module

public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeSummable
public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionCore
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The actual original square Epstein series equals the evaluated row expression

This is the missing noncircular producer on the REAL convergence region s>1.
It does NOT define the Epstein sum as the target B(s).

The original object is
  E(s)=sum_{(m,n)∈ℤ²} (m²+n²)^(-s), with zero mode excluded by
  the actual 0^s=0 convention for s>0.

The previous original-kernel modules derive all infinite sums and the
real integer-lattice Fubini split. Here the zero row is identified
with Mathlib's real-input Riemann zeta(2s), and the actual continuum
integrals are identified with the Gamma quotient * zeta(2s-1).
The remaining positive rows are the independently computed R_m(s).

No special value, eta constant, Laurent coefficient, or prescribed
Epstein/zeta agreement is assumed as an argument. This is an uncompiled
Lean source candidate; no Lean/Lake/CI command was performed.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardKronecker

/-- The zero-m row equals the TRUE positive Riemann zeta kernel at 2s. -/
theorem originalSquareEpstein_zeroRow_term (s : ℝ) (n : ℕ) :
    originalSquareEpsteinKernel s (0,((n : ℤ) + 1)) =
      1 / (((n : ℝ) + 1) ^ (2 * s)) := by
  rw [originalSquareEpsteinKernel_zero_row]
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  change (1 / a ^ 2) ^ s = 1 / a ^ (2 * s)
  calc
    (1 / a ^ 2) ^ s = (a ^ 2) ^ (-s) := by
      simpa only [one_div] using (Real.rpow_neg_eq_inv_rpow (a ^ 2) s).symm
    _ = a ^ (-(2 * s)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul ha]
      congr 1
      ring
    _ = 1 / a ^ (2 * s) := by
      rw [Real.rpow_neg ha]
      simp only [one_div]

/-- No new zeta continuation is defined. The actual zero-index
square-lattice row is Mathlib's existing Riemann zeta at 2s. -/
theorem originalSquareEpstein_zeroRow_eq_zeta (s : ℝ) (hs : 1 < s) :
    ((∑' n : ℕ,
      originalSquareEpsteinKernel s (0,((n : ℤ) + 1)) : ℝ) : ℂ) =
      riemannZeta ((2 * s : ℝ) : ℂ) := by
  have hreal : 1 < 2 * s := by linarith
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow
    (s := ((2 * s : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using hreal)
  rw [hz, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [originalSquareEpstein_zeroRow_term]
  have hbase : 0 ≤ (n : ℝ) + 1 := by positivity
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_cpow hbase (2 * s), Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_mul]

/-- The genuine full-row continuum integral, not a surrogate
normalization, contributes the factor Gamma(s-1/2)/Gamma(s). -/
theorem originalSquareEpstein_continuumTerm_eq_gamma (s : ℝ)
    (hs : 1 < s) (n : ℕ) :
    2 * (∫ x : ℝ in Ioi 0,
      actualRealRowKernel ((n : ℝ) + 1) s x) =
      ((n : ℝ) + 1) ^ (1 - 2 * s) * (rowGammaFactor s / 2) := by
  exact actualRealRowKernel_halfIntegral_gammaFactor
    ((n : ℝ) + 1) s
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith)

/-- Actual positively indexed continuum rows, with all factors,
are the Riemann zeta of 2s-1 times the exact Gamma quotient.
The input s>1 is precisely the absolute-convergence region. -/
theorem originalSquareEpstein_continuumRows_eq_zeta (s : ℝ) (hs : 1 < s) :
    ((∑' n : ℕ,
      2 * (∫ x : ℝ in Ioi 0,
        actualRealRowKernel ((n : ℝ) + 1) s x) : ℝ) : ℂ) =
      ((rowGammaFactor s / 2 : ℝ) : ℂ) *
        riemannZeta ((2 * s - 1 : ℝ) : ℂ) := by
  have hsZ : 1 < 2 * s - 1 := by linarith
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow
    (s := ((2 * s - 1 : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using hsZ)
  have hpow :
      ((∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - 2 * s) : ℝ) : ℂ) =
        riemannZeta ((2 * s - 1 : ℝ) : ℂ) := by
    rw [hz, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [show 1 - 2 * s = -(2 * s - 1) by ring,
      Real.rpow_neg hn]
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow hn (2 * s - 1), Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_mul]
  have htwice (n : ℕ) := originalSquareEpstein_continuumTerm_eq_gamma s hs n
  simp_rw [htwice]
  rw [tsum_mul_right, Complex.ofReal_mul, hpow]
  ring

/-- MAIN REAL HALF-PLANE ENDPOINT. The literal original positive
square-lattice series, independently constructed and proved summable,
is equal to the ACTUAL row expression whose finite part was derived
in ForwardKroneckerRowExpressionFinitePart.

Unlike earlier conditional interfaces, this theorem has ONLY the
natural mathematical hypothesis s>1 and contains no supplied analytic
identity, no free constant, and no η-valued premise. -/
theorem originalSquareEpsteinSeries_eq_rowExpression
    (s : ℝ) (hs : 1 < s) :
    (originalSquareEpsteinSeries s : ℂ) =
      squareKroneckerRowExpression s := by
  have hsplit := originalSquareEpsteinSeries_eq_realRows_unconditional s hs
  have hR := actualRealRowResidual_summable s
    (by linarith : (3 : ℝ) / 4 ≤ s)
  have hI := (originalSquareEpstein_integralRows_summable s hs).mul_left 2
  have hadd :
      (∑' m : ℕ, (actualRealRowResidual ((m : ℝ) + 1) s +
        2 * (∫ x : ℝ in Ioi 0,
          actualRealRowKernel ((m : ℝ) + 1) s x))) =
      (∑' m : ℕ, actualRealRowResidual ((m : ℝ) + 1) s) +
      (∑' m : ℕ, 2 * (∫ x : ℝ in Ioi 0,
        actualRealRowKernel ((m : ℝ) + 1) s x)) :=
    hR.tsum_add hI
  rw [hsplit, hadd]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [originalSquareEpstein_zeroRow_eq_zeta s hs,
    originalSquareEpstein_continuumRows_eq_zeta s hs]
  unfold squareKroneckerRowExpression
    originalKroneckerZetaPoleTerm actualSquareKroneckerRemainder
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardSquareEpstein
