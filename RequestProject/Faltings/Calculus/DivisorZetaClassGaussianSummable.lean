module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.422: genuine Gaussian summability on a class lattice

The sum over divisor classes must be controlled by a rapidly decreasing
Gaussian. This is NOT a consequence of a lower bound on the minimum
height without a counting theorem. For the arithmetic class group,
however, finite generation and the Mordell–Weil height form give a
DISCRETE finite-rank real lattice; the Gaussian sum over such a lattice
does converge.

We derive its convergence from the existing P I N N E D mathlib theorem
  ZLattice.summable_norm_rpow
rather than assuming "summable envelope" as an axiom.

The comparison uses the actual elementary inequality
  exp(-a*x²) ≤ (n/a)^n * x^(-2n) (a,x>0,n>=1),
obtained from exp(t) >= 1+t >= t at t=a*x²/n.
Taking n=rank(L)+1 gives 2n>rank(L), so the lattice inverse
power is summable. The lattice origin is handled as ONE finite
exception; it must not be passed to the inverse-power bound.

This establishes the analytic component of Z13 once the actual
Mordell–Weil/fibre-component quotient has been identified with a
discrete Z-submodule and the derived coercive height is matched to
its norm. Neither geometric identification is assumed solved here.
The source remains WIP until a focused Lean compiler/axiom check.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- Gaussian tails are dominated by sufficiently high inverse powers;
the coefficient and its dependence on a,n are explicit, and the
inequality holds at EVERY x>0 (not just eventually). -/
theorem gaussian_le_inverse_even_power
    (a x : ℝ) (n : ℕ) (ha : 0 < a) (hx : 0 < x) (hn : 0 < n) :
    Real.exp (-a*x^2) ≤
      ((n:ℝ)/a)^n * (x^(2*n))⁻¹ := by
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let t : ℝ := a*x^2/(n:ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htExp : t ≤ Real.exp t := by
    nlinarith [Real.add_one_le_exp t]
  have hPow : t^n ≤ (Real.exp t)^n :=
    pow_le_pow_left₀ ht htExp n
  have hTPower : t^n =
      (a/(n:ℝ))^n * x^(2*n) := by
    calc
      _ = ((a/(n:ℝ))*x^2)^n := by
        congr 1
        dsimp [t]
        field_simp [ne_of_gt hnreal] <;> ring
      _ = _ := by
        rw [mul_pow, pow_mul]
  have hExpPower : (Real.exp t)^n = Real.exp (a*x^2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt hnreal] <;> ring
  have hMain : (a/(n:ℝ))^n * x^(2*n) ≤
      Real.exp (a*x^2) := by
    rw [← hTPower, ← hExpPower]
    exact hPow
  have hCoeff : 0 < (a/(n:ℝ))^n * x^(2*n) := by
    positivity
  have hExpCancel :
      Real.exp (a*x^2)*Real.exp (-a*x^2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hBound : Real.exp (-a*x^2) *
      ((a/(n:ℝ))^n * x^(2*n)) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hMain
      (Real.exp_pos (-a*x^2)).le
    rw [hExpCancel] at hh
    nlinarith [hh]
  have hDivide : Real.exp (-a*x^2) ≤
      1/((a/(n:ℝ))^n * x^(2*n)) :=
    (le_div_iff₀ hCoeff).2 hBound
  have hIdentity :
      1/((a/(n:ℝ))^n * x^(2*n)) =
        ((n:ℝ)/a)^n * (x^(2*n))⁻¹ := by
    rw [one_div, mul_inv_rev, ← inv_pow (a/(n:ℝ)), inv_div, mul_comm]
  exact hDivide.trans_eq hIdentity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]

/-- Every positive quadratic Gaussian is summable on an ACTUAL
discrete real Z-lattice. No input of Gaussian summability is used.
The only existing analytic result invoked is Mathlib's established
inverse-power summability on this lattice. -/
theorem class_gaussian_summable_on_discrete_ZLattice
    (a : ℝ) (ha : 0 < a) :
    Summable (fun z : L => Real.exp (-a*‖z‖^2)) := by
  classical
  let n : ℕ := Module.finrank ℤ L + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r : ℝ := -((2*n : ℕ) : ℝ)
  have hr : r < -(Module.finrank ℤ L : ℝ) := by
    dsimp [r,n]
    push_cast
    linarith [show (0:ℝ) ≤ (Module.finrank ℤ L : ℝ) from Nat.cast_nonneg _]
  have hRpow : Summable (fun z : L => ‖z‖^r) :=
    ZLattice.summable_norm_rpow L r hr
  let C : ℝ := ((n:ℝ)/a)^n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSpike : Summable (fun z : L =>
      if z = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro z hz
    simp only [Finset.mem_singleton] at hz
    simp [hz]
  have hMajor : Summable (fun z : L =>
      (if z=0 then (1:ℝ) else 0) + C*‖z‖^r) :=
    hSpike.add (hRpow.mul_left C)
  have hCompare (z : L) :
      Real.exp (-a*‖z‖^2) ≤
        (if z=0 then (1:ℝ) else 0) + C*‖z‖^r := by
    by_cases hz : z=0
    · subst z
      have hr0 : r ≠ 0 := by
        have hneg : r < 0 := lt_of_lt_of_le hr
          (neg_nonpos.mpr (Nat.cast_nonneg _))
        exact ne_of_lt hneg
      simp [Real.zero_rpow hr0]
    · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hb := gaussian_le_inverse_even_power
        a ‖z‖ n ha hnorm hn
      have hRpowIdentity :
          (‖z‖^(2*n))⁻¹ = ‖z‖^r := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _)]
      simp only [if_neg hz, zero_add, C]
      rw [← hRpowIdentity]
      exact hb
  exact hMajor.of_nonneg_of_le
    (fun z => (Real.exp_pos _).le) hCompare


/-- Exact Z13 class envelope in the form consumed by
DivisorZetaGlobalPoleFromPacking. Once a genuine Mordell--Weil
class quotient is identified with L and the Hodge height defines
a coercive Euclidean norm, Gaussian summability requires NO
additional global-zeta or Tannery hypothesis. -/
theorem class_gaussian_envelope_summable
    (N alpha C : ℝ) (hN : 0 < N) (halpha : 0 < alpha) :
    Summable (fun E : L =>
      C * Real.exp (-N*alpha*‖E‖^2)) := by
  have ha : 0 < N*alpha := mul_pos hN halpha
  simpa only [neg_mul] using (class_gaussian_summable_on_discrete_ZLattice L
    (N*alpha) ha).mul_left C

end ArithCoh.Faltings.Calculus
