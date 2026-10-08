import RequestProject.Parshin.FermatTameNormalization.Arithmetic
import Mathlib.Data.Nat.Choose.Cast

/-! Arithmetic decomposition of the full floor-sum index into coprime
branch indices and pair costs. This is not yet a theorem identifying those
pair costs with the length of an actual normalization/CRT cokernel. -/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.Genus3FromExamples
open FermatTameNormalization

def kummerPairCost (g r s : ℕ) : ℕ := g.choose 2 * r * s

theorem rational_twice_index {n : ℕ} (hn : 0 < n) (m : ℕ) :
    2*(normalizationIndex n m : ℚ) =
      (n : ℚ)*m + Nat.gcd n m - n - m := by
  have h := twice_normalizationIndex hn m
  have hc : 2*(normalizationIndex n m : ℚ) + n =
      ((n-1 : ℕ) : ℚ)*m + Nat.gcd n m := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ n)] at hc
  norm_num at hc
  nlinarith

theorem kummer_index_decomposition {g r s : ℕ}
    (hg : 0 < g) (hr : 0 < r) (hcoprime : Nat.Coprime r s) :
    normalizationIndex (g*r) (g*s) =
      g*normalizationIndex r s + kummerPairCost g r s := by
  have hn : 0 < g*r := Nat.mul_pos hg hr
  have hfull := rational_twice_index hn (g*s)
  have hbranch := rational_twice_index hr s
  have hgcd : Nat.gcd (g*r) (g*s) = g := by
    rw [Nat.gcd_mul_left, hcoprime.gcd_eq_one, mul_one]
  rw [hgcd] at hfull
  rw [hcoprime.gcd_eq_one] at hbranch
  have hp : (kummerPairCost g r s : ℚ) =
      (g : ℚ)*((g : ℚ)-1)/2*r*s := by
    simp only [kummerPairCost, Nat.cast_mul, Nat.cast_choose_two]
  have he : (normalizationIndex (g*r) (g*s) : ℚ) =
      (g : ℚ)*normalizationIndex r s + kummerPairCost g r s := by
    push_cast at hfull hbranch
    rw [hp]
    nlinarith
  exact_mod_cast he

theorem kummer_gluing_examples :
    normalizationIndex 4 2 = 2 ∧
    2*normalizationIndex 2 1 = 0 ∧ kummerPairCost 2 2 1 = 2 ∧
    normalizationIndex 6 4 = 8 ∧
    2*normalizationIndex 3 2 = 2 ∧ kummerPairCost 2 3 2 = 6 ∧
    normalizationIndex 8 6 = 18 ∧
    2*normalizationIndex 4 3 = 6 ∧ kummerPairCost 2 4 3 = 12 := by
  norm_num [normalizationIndex, floorWeight, kummerPairCost, Finset.sum_range_succ,
    Nat.choose_two_right]

end ArithCoh.Parshin.Genus3FromExamples
