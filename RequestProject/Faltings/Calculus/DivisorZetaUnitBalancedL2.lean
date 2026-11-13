module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

/-!
# Faltings (1984), p.421: unit-balanced archimedean L² comparison

Fix an arithmetic line of generic degree d. At each infinite place v,
write
  c_v = integral log ||f||_v dμ_v,
  a_v = log ||f||_(L²,v).
The original Green-product argument (DivisorZetaGreenL2Upper)
gives a_v <= c_v + d*B if log G is uniformly bounded above by B.

Dirichlet's unit theorem supplies a unit u such that
  a_v + log|u|_v <= (Σ ε_w a_w)/k + R
for EVERY v, where k=[K:Q]=Σ ε_v and R depends only on K.
The logarithmic unit embedding has Σ ε_v log|u|_v=0.

This file proves the finite-place-weight algebra that turns those
two *separately stated* earlier-section inputs into

  Σ_v ε_v exp(2(a_v + log|u|_v))
    <= k * exp(2(λ/k + d*B + R)),
  λ=Σ_v ε_v c_v.

It is the missing RIGHT-DIRECTION comparison for the original §8
effective arithmetic-divisor zeta, unlike Jensen's inequality.
No geometric unit-lattice theorem, Green metric, section divisor,
or summability conclusion is assumed already proved.

Finite place index and weights must later be instantiated by the
actual NumberField.InfinitePlace K with its real/complex multiplicity.
-/

set_option autoImplicit false
@[expose] public noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Weighted upper comparison for the local L² logarithms.
The coefficient k equals the total real/complex place multiplicity;
this is the exact normalization in the exponent -s*r*k/2 of p.421. -/
theorem archimedeanL2_logMean_upper
    {Place : Type*} [Fintype Place]
    (epsilon c a : Place → ℝ) (k d B : ℝ)
    (hk : 0 < k)
    (heps : ∀ v, 0 ≤ epsilon v)
    (hsum : (∑ v : Place, epsilon v) = k)
    (hGreenUpper : ∀ v, a v ≤ c v + d * B) :
    (∑ v : Place, epsilon v * a v) / k ≤
      (∑ v : Place, epsilon v * c v) / k + d * B := by
  have hLocal :
      (∑ v : Place, epsilon v * a v) ≤
        ∑ v : Place, epsilon v * (c v + d * B) := by
    apply Finset.sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_left (hGreenUpper v) (heps v)
  have hRewrite :
      (∑ v : Place, epsilon v * (c v + d * B)) =
        (∑ v : Place, epsilon v * c v) + k * (d * B) := by
    calc
      _ = (∑ v : Place, epsilon v * c v) +
          ∑ v : Place, epsilon v * (d * B) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
      _ = (∑ v : Place, epsilon v * c v) +
          (∑ v : Place, epsilon v) * (d * B) := by
            rw [Finset.sum_mul]
      _ = _ := by rw [hsum]
  apply (div_le_iff₀ hk).2
  calc
    (∑ v : Place, epsilon v * a v) ≤
        (∑ v : Place, epsilon v * (c v + d * B)) := hLocal
    _ = (∑ v : Place, epsilon v * c v) + k * (d * B) := hRewrite
    _ = ((∑ v : Place, epsilon v * c v) / k + d * B) * k := by
      field_simp [ne_of_gt hk] <;> ring

/-- The balanced unit representative has globally controlled real
Euclidean section norm. The balancing premise is genuinely the
unit-logarithm lattice covering-radius assertion and must be proved
from NumberField.Units, not guessed from the product formula alone. -/
theorem archimedeanL2_units_balanced_upper
    {Place : Type*} [Fintype Place]
    (epsilon c a unitLog : Place → ℝ)
    (k d B R : ℝ)
    (hk : 0 < k)
    (heps : ∀ v, 0 ≤ epsilon v)
    (hsum : (∑ v : Place, epsilon v) = k)
    (hGreenUpper : ∀ v, a v ≤ c v + d * B)
    (hUnitBalanced : ∀ v,
      a v + unitLog v ≤
        (∑ w : Place, epsilon w * a w) / k + R) :
    (∑ v : Place, epsilon v *
      Real.exp (2 * (a v + unitLog v))) ≤
      k * Real.exp (2 *
        ((∑ v : Place, epsilon v * c v) / k + d * B + R)) := by
  have hMean := archimedeanL2_logMean_upper
    epsilon c a k d B hk heps hsum hGreenUpper
  have hTerm (v : Place) :
      Real.exp (2 * (a v + unitLog v)) ≤
        Real.exp (2 *
          ((∑ w : Place, epsilon w * c w) / k + d * B + R)) := by
    apply Real.exp_le_exp.mpr
    have hb := hUnitBalanced v
    linarith
  calc
    (∑ v : Place, epsilon v *
      Real.exp (2 * (a v + unitLog v))) ≤
        ∑ v : Place, epsilon v *
          Real.exp (2 *
            ((∑ w : Place, epsilon w * c w) / k + d * B + R)) := by
              apply Finset.sum_le_sum
              intro v _
              exact mul_le_mul_of_nonneg_left (hTerm v) (heps v)
    _ = (∑ v : Place, epsilon v) *
        Real.exp (2 *
          ((∑ w : Place, epsilon w * c w) / k + d * B + R)) := by
            rw [Finset.sum_mul]
    _ = _ := by rw [hsum]

end ArithCoh.Faltings.Calculus
