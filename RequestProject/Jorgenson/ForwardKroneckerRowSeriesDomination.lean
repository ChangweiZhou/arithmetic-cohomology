module

public import RequestProject.Jorgenson.ForwardKroneckerActualRowDomination
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Uniform Kronecker row series majorant on a real neighborhood of s=1

All row sums and continuum row integrals here are the actually
constructed functions from ForwardKroneckerActualRowDomination.
The pointwise real sum-minus-integral bound is promoted to an actual
p-series majorant for EVERY p>=3/4, not passed as an assumption.

In particular the infinite *renormalized* row sum exists absolutely
for p in a real neighborhood of one, even though the raw Epstein
series and continuum sums both have a pole there.

Continuity of this renormalized series at p=1 is still a separate
dominated-convergence theorem: uniform summability alone is not a
proof that each summand is continuous in p.
The bound is constructed from the original row-residual theorem and the
ordinary real p-series test.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- The row remainder consists ONLY of genuine convergent sums and the
genuine continuum integral; it is not defined by its asymptotic value. -/
def actualRealRowResidual (m p : ℝ) : ℝ :=
  actualRealRowKernel m p 0 +
    2 * (∑' n : ℕ, actualRealRowKernel m p (n + 1 : ℕ)) -
    2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel m p x)

theorem actualRealRowResidual_abs_le (m p : ℝ)
    (hm : 1 ≤ m) (hp : 1 / 2 < p) :
    |actualRealRowResidual m p| ≤ (1 / (m ^ 2)) ^ p := by
  exact actualRealRowResidual_bound m p hm hp

/-- Real power conversion of the exact m^-2p bound to the standard
summable majorant m^-3/2, uniformly for p>=3/4. -/
theorem actualRealRowResidual_majorant (m p : ℝ)
    (hm : 1 ≤ m) (hp : (3 : ℝ) / 4 ≤ p) :
    |actualRealRowResidual m p| ≤ 1 / m ^ ((3 : ℝ) / 2) := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hm2 : (1 : ℝ) ≤ m ^ 2 := by
    nlinarith [sq_nonneg (m - 1)]
  have hq0 : 0 < 1 / m ^ 2 := by positivity
  have hq1 : 1 / m ^ 2 ≤ (1 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < m ^ 2)).mpr
    nlinarith
  have hside : (1 / m ^ 2) ^ p ≤ (1 / m ^ 2) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hp
  have hpow : (1 / m ^ 2) ^ ((3 : ℝ) / 4) =
      1 / m ^ ((3 : ℝ) / 2) := by
    calc
      (1 / m ^ 2) ^ ((3 : ℝ) / 4) =
          (m ^ 2) ^ (-((3 : ℝ) / 4)) := by
            rw [one_div, Real.rpow_neg_eq_inv_rpow]
      _ = (m ^ (2 : ℝ)) ^ (-((3 : ℝ) / 4)) := by
            rw [Real.rpow_two]
      _ = m ^ (-((3 : ℝ) / 2)) := by
            rw [← Real.rpow_mul hm0.le]
            congr 1
            ring
      _ = 1 / m ^ ((3 : ℝ) / 2) := by
            simpa only [one_div] using Real.rpow_neg hm0.le ((3 : ℝ) / 2)
  exact (actualRealRowResidual_abs_le m p hm (by linarith)).trans
    (hside.trans_eq hpow)

/-- Real p-series at exponent 3/2, with the *same* shifted positive
row indices as the original square Epstein zeta. -/
theorem actualKronecker_majorant_summable :
    Summable (fun n : ℕ =>
      1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  have h := (Real.summable_one_div_nat_add_rpow (1 : ℝ) (3 / 2)).mpr
    (by norm_num : (1 : ℝ) < 3 / 2)
  convert h using 1
  ext n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

/-- The genuine row remainder has a uniform summable absolute
majorant for any real p>=3/4. -/
theorem actualRealRowResidual_abs_summable (p : ℝ)
    (hp : (3 : ℝ) / 4 ≤ p) :
    Summable (fun n : ℕ =>
      |actualRealRowResidual ((n : ℝ) + 1) p|) := by
  apply Summable.of_nonneg_of_le
    (fun n => abs_nonneg _)
    (fun n => by
      exact actualRealRowResidual_majorant
        ((n : ℝ) + 1) p (by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith) hp)
    actualKronecker_majorant_summable

theorem actualRealRowResidual_summable (p : ℝ)
    (hp : (3 : ℝ) / 4 ≤ p) :
    Summable (fun n : ℕ =>
      actualRealRowResidual ((n : ℝ) + 1) p) := by
  have hnorm : Summable (fun n : ℕ =>
      ‖actualRealRowResidual ((n : ℝ) + 1) p‖) := by
    simpa only [Real.norm_eq_abs] using actualRealRowResidual_abs_summable p hp
  exact hnorm.of_norm

/-- An absolutely convergent actual row-correction function on p>=3/4. -/
def actualSquareKroneckerRemainder (p : ℝ) : ℝ :=
  2 * ∑' n : ℕ, actualRealRowResidual ((n : ℝ) + 1) p

end ArithCoh.Jorgenson.ForwardKronecker
