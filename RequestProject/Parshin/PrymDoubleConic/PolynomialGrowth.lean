import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymDoubleConic

def leading : ℤ := 2828747310552448

def coefficients : Fin 13 → ℤ :=
  ![-131769647919104, 751527389511680, -1138158627230208,
    -2981093959624832, 15117350116823568, -21890845603605752,
    -5303462174816827, 71110185573995928, -136315883361645463,
    155765763030085950, -121297424613650544, 63494991978533440,
    -20009455668614720]

def criticalPolynomial : Polynomial ℤ :=
  Polynomial.C leading * Polynomial.X ^ 13 +
    ∑ i : Fin 13, Polynomial.C (coefficients i) * Polynomial.X ^ (i : ℕ)

def boundaryPolynomial : Polynomial ℤ :=
  criticalPolynomial.comp (Polynomial.X ^ 2)

def criticalReal (T : ℝ) : ℝ :=
  (leading : ℝ) * T ^ 13 + ∑ i : Fin 13, (coefficients i : ℝ) * T ^ (i : ℕ)

private theorem tail_natDegree_le :
    (∑ i : Fin 13, Polynomial.C (coefficients i) *
      Polynomial.X ^ (i : ℕ)).natDegree ≤ 12 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem criticalPolynomial_natDegree : criticalPolynomial.natDegree = 13 := by
  have hlead : leading ≠ 0 := by norm_num [leading]
  have htop := Polynomial.natDegree_C_mul_X_pow 13 leading hlead
  have hlt :
      (∑ i : Fin 13, Polynomial.C (coefficients i) *
        Polynomial.X ^ (i : ℕ)).natDegree <
      (Polynomial.C leading * Polynomial.X ^ 13).natDegree := by
    rw [htop]
    exact lt_of_le_of_lt tail_natDegree_le (by norm_num)
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans htop

theorem criticalPolynomial_leadingCoeff : criticalPolynomial.leadingCoeff = leading := by
  have hlead : leading ≠ 0 := by norm_num [leading]
  have htop := Polynomial.natDegree_C_mul_X_pow 13 leading hlead
  have hlt :
      (∑ i : Fin 13, Polynomial.C (coefficients i) *
        Polynomial.X ^ (i : ℕ)).natDegree <
      (Polynomial.C leading * Polynomial.X ^ 13).natDegree := by
    rw [htop]
    exact lt_of_le_of_lt tail_natDegree_le (by norm_num)
  exact (Polynomial.leadingCoeff_add_of_degree_lt'
    (Polynomial.degree_lt_degree hlt)).trans
      (Polynomial.leadingCoeff_C_mul_X_pow _ _)

theorem boundaryPolynomial_natDegree : boundaryPolynomial.natDegree = 26 := by
  rw [boundaryPolynomial, Polynomial.natDegree_comp, criticalPolynomial_natDegree,
    Polynomial.natDegree_X_pow]

theorem boundaryPolynomial_leadingCoeff : boundaryPolynomial.leadingCoeff = leading := by
  rw [boundaryPolynomial, Polynomial.leadingCoeff_comp]
  · simp [criticalPolynomial_leadingCoeff]
  · simp

theorem criticalPolynomial_ne_zero : criticalPolynomial ≠ 0 := by
  intro h
  have := criticalPolynomial_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  norm_num at this

theorem boundaryPolynomial_ne_zero : boundaryPolynomial ≠ 0 := by
  intro h
  have := boundaryPolynomial_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  norm_num at this

theorem criticalReal_eval (T : ℝ) :
    criticalPolynomial.eval₂ (Int.castRingHom ℝ) T = criticalReal T := by
  simp only [criticalPolynomial, criticalReal, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_finset_sum, Int.coe_castRingHom]

theorem boundaryReal_eval (n : ℤ) :
    ((boundaryPolynomial.eval n : ℤ) : ℝ) = criticalReal ((n : ℝ)^2) := by
  have he := Polynomial.eval₂_at_apply (p := boundaryPolynomial) (Int.castRingHom ℝ) n
  simp only [Int.coe_castRingHom] at he
  rw [← he]
  simp [boundaryPolynomial, Polynomial.eval₂_comp, criticalReal_eval]

theorem leading_pos : (0 : ℝ) < (leading : ℝ) := by norm_num [leading]

theorem coefficients_dominated (i : Fin 13) :
    |(coefficients i : ℝ)| ≤ 56 * (leading : ℝ) := by
  fin_cases i <;> norm_num [coefficients, leading]

/-- Finite polynomial coercivity for any degree. The input is a bound on
individual coefficients, rather than the desired growth conclusion. -/
theorem finite_polynomial_tail_bound (m : ℕ) (a B : ℝ) (ha : 0 < a)
    (hB : 0 ≤ B) (c : Fin m → ℝ) (hc : ∀ i, |c i| ≤ B*a)
    (T : ℝ) (hT : 2*B+1 ≤ T) :
    |∑ i : Fin m, c i * T ^ (i : ℕ)| ≤ (a/2) * T ^ m := by
  have ht : 0 ≤ T := by linarith
  let S := ∑ i : Fin m, T ^ (i : ℕ)
  have hs : 0 ≤ S := Finset.sum_nonneg (fun i _ => pow_nonneg ht _)
  have hgeom : S * (T-1) = T ^ m - 1 := by
    simpa [S, Fin.sum_univ_eq_sum_range] using geom_sum_mul T m
  have hsmall : 2*B*S ≤ T ^ m := by
    have hmul := mul_le_mul_of_nonneg_left (show 2*B ≤ T-1 by linarith) hs
    nlinarith
  calc
    |∑ i : Fin m, c i * T ^ (i : ℕ)| ≤
        ∑ i : Fin m, |c i * T ^ (i : ℕ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, (B*a) * T ^ (i : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
      exact mul_le_mul_of_nonneg_right (hc i) (pow_nonneg ht _)
    _ = B*a*S := by simp [S, Finset.mul_sum]
    _ = (a/2)*(2*B*S) := by ring
    _ ≤ (a/2)*T^m := mul_le_mul_of_nonneg_left hsmall (by positivity)

/-- The paper's degree-thirteen specialization. -/
theorem degree13_tail_bound (a : ℝ) (c : Fin 13 → ℝ) (ha : 0 < a)
    (hc : ∀ i, |c i| ≤ 56*a) (T : ℝ) (hT : 128 ≤ T) :
    |∑ i : Fin 13, c i * T ^ (i : ℕ)| ≤ (a/2) * T ^ 13 :=
  finite_polynomial_tail_bound 13 a 56 ha (by norm_num) c hc T (by linarith)

theorem criticalReal_growth (T : ℝ) (hT : 128 ≤ T) :
    ((leading : ℝ)/2)*T^13 ≤ criticalReal T ∧
      criticalReal T ≤ (3*(leading : ℝ)/2)*T^13 := by
  have h := degree13_tail_bound (leading : ℝ)
    (fun i => (coefficients i : ℝ)) leading_pos coefficients_dominated T hT
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> dsimp [criticalReal] <;> linarith

theorem boundaryReal_growth (n : ℕ) (hn : 12 ≤ n) :
    ((leading : ℝ)/2)*(n : ℝ)^26 ≤ criticalReal ((n : ℝ)^2) ∧
      criticalReal ((n : ℝ)^2) ≤ (3*(leading : ℝ)/2)*(n : ℝ)^26 := by
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : (128 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  simpa [← pow_mul] using criticalReal_growth ((n : ℝ)^2) hT

theorem boundaryReal_pos (n : ℕ) (hn : 12 ≤ n) :
    0 < criticalReal ((n : ℝ)^2) := by
  have h := (boundaryReal_growth n hn).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (mul_pos (div_pos leading_pos (by norm_num))
    (pow_pos hn' _)) h

theorem criticalReal_pos (T : ℝ) (hT : 128 ≤ T) : 0 < criticalReal T := by
  have hT' : 0 < T := by linarith
  exact lt_of_lt_of_le (mul_pos (div_pos leading_pos (by norm_num))
    (pow_pos hT' _)) (criticalReal_growth T hT).1

theorem criticalReal_ne_zero (T : ℝ) (hT : 128 ≤ T) : criticalReal T ≠ 0 :=
  ne_of_gt (criticalReal_pos T hT)

theorem boundaryReal_ne_zero (n : ℕ) (hn : 12 ≤ n) :
    criticalReal ((n : ℝ)^2) ≠ 0 := ne_of_gt (boundaryReal_pos n hn)

theorem boundaryPolynomial_eval_ne_zero (n : ℕ) (hn : 12 ≤ n) :
    boundaryPolynomial.eval (n : ℤ) ≠ 0 := by
  intro h
  have hc : ((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) :=
    congrArg (fun z : ℤ => (z : ℝ)) h
  rw [boundaryReal_eval, Int.cast_natCast, Int.cast_zero] at hc
  exact boundaryReal_ne_zero n hn hc

/-- A uniform two-sided logarithmic error, with explicit constants. -/
theorem boundaryReal_log_bounds (n : ℕ) (hn : 12 ≤ n) :
    Real.log ((leading : ℝ)/2) ≤
        Real.log |criticalReal ((n : ℝ)^2)| - 26*Real.log (n : ℝ) ∧
      Real.log |criticalReal ((n : ℝ)^2)| - 26*Real.log (n : ℝ) ≤
        Real.log (3*(leading : ℝ)/2) := by
  have hg := boundaryReal_growth n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := Real.log_le_log
    (mul_pos (div_pos leading_pos (by norm_num)) (pow_pos hn' 26)) hg.1
  have hu := Real.log_le_log (boundaryReal_pos n hn) hg.2
  rw [Real.log_mul (ne_of_gt (div_pos leading_pos (by norm_num)))
    (ne_of_gt (pow_pos hn' 26)), Real.log_pow] at hl
  rw [Real.log_mul (ne_of_gt (div_pos
    (mul_pos (by norm_num) leading_pos) (by norm_num)))
    (ne_of_gt (pow_pos hn' 26)), Real.log_pow] at hu
  rw [abs_of_pos (boundaryReal_pos n hn)]
  constructor <;> linarith

def boundaryLogConstant : ℝ :=
  max |Real.log ((leading : ℝ)/2)| |Real.log (3*(leading : ℝ)/2)|

theorem boundary_log_error (n : ℕ) (hn : 12 ≤ n) :
    |Real.log |((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ)| -
      26*Real.log (n : ℝ)| ≤ boundaryLogConstant := by
  rw [boundaryReal_eval]
  simp only [Int.cast_natCast]
  obtain ⟨hl, hu⟩ := boundaryReal_log_bounds n hn
  apply abs_le.mpr
  constructor
  · have hc : |Real.log ((leading : ℝ)/2)| ≤ boundaryLogConstant := le_max_left _ _
    have h := neg_abs_le (Real.log ((leading : ℝ)/2))
    linarith
  · exact hu.trans ((le_abs_self _).trans (le_max_right _ _))

theorem criticalPolynomial_zero :
    criticalPolynomial.eval 0 = -131769647919104 := by
  norm_num [criticalPolynomial, coefficients, leading, Fin.sum_univ_succ]

theorem boundaryPolynomial_zero :
    boundaryPolynomial.eval 0 = -131769647919104 := by
  simpa [boundaryPolynomial, Polynomial.eval_comp] using criticalPolynomial_zero

theorem criticalPolynomial_zero_ne_zero : criticalPolynomial.eval 0 ≠ 0 := by
  rw [criticalPolynomial_zero]
  norm_num

theorem boundaryPolynomial_zero_ne_zero : boundaryPolynomial.eval 0 ≠ 0 := by
  rw [boundaryPolynomial_zero]
  norm_num

theorem polynomial_eval_congruence (P : Polynomial ℤ) (n : ℤ) :
    Int.ModEq n (P.eval n) (P.eval 0) := by
  apply Int.modEq_iff_dvd.mpr
  have h : n ∣ P.eval n - P.eval 0 := by
    simpa using Polynomial.sub_dvd_eval_sub n 0 P
  convert dvd_neg.mpr h using 1; ring

theorem polynomial_gcd_divides_constant (P : Polynomial ℤ) (n : ℤ) :
    (Int.gcd n (P.eval n) : ℤ) ∣ P.eval 0 := by
  have h : n ∣ P.eval n - P.eval 0 := by
    simpa using Polynomial.sub_dvd_eval_sub n 0 P
  have hsub := (Int.gcd_dvd_left n (P.eval n)).trans h
  have hval := Int.gcd_dvd_right n (P.eval n)
  convert dvd_sub hval hsub using 1; ring

theorem boundary_constant_mod101 :
    Int.ModEq 101 (boundaryPolynomial.eval 0) 94 := by
  rw [boundaryPolynomial_zero]
  norm_num [Int.ModEq]

theorem boundary_prime_power_mod101 (m : ℕ) (hm : 1 ≤ m) :
    Int.ModEq 101 (boundaryPolynomial.eval ((101 : ℤ)^m)) 94 := by
  have hn : (101 : ℤ) ∣ (101 : ℤ)^m := dvd_pow_self _ (by omega)
  exact (Int.ModEq.of_dvd hn
    (polynomial_eval_congruence boundaryPolynomial ((101 : ℤ)^m))).trans
      boundary_constant_mod101

theorem boundary_prime_power_unit101 (m : ℕ) (hm : 1 ≤ m) :
    ¬ (101 : ℤ) ∣ boundaryPolynomial.eval ((101 : ℤ)^m) := by
  intro hd
  have h := boundary_prime_power_mod101 m hm
  change boundaryPolynomial.eval ((101 : ℤ)^m) % 101 = 94 % 101 at h
  rw [Int.dvd_iff_emod_eq_zero.mp hd] at h
  norm_num at h

end ArithCoh.Parshin.PrymDoubleConic
