module

public import RequestProject.Archimedean.WentworthTwoCircleFourierCoefficient
public import RequestProject.Archimedean.WentworthCircleFourier
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Parseval closure of the true signed two-circle harmonic Robin estimate

The previous source proved the real and signed complex coefficient
inequalities directly from the original two harmonic Wronskians.
This file performs the final ℓ² step on the ACTUAL COMPLEX two-sided
Haar Fourier Hilbert space. The special zero mode is explicitly
excluded by a hypothesis to be instantiated with the earlier
original compact-exterior Stokes theorem, not silently dropped.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open scoped ENNReal

/-- If the genuine zero mode vanishes, and all NONZERO signed Fourier
coefficients of a Robin remainder obey the two-boundary width^{-1}
bound, its full original circle L² norm is at most 2/width times
the inner value norm, provided the outer value contracts. -/
theorem norm_le_two_of_twoCircle_coefficient_bound
    (q ua ub : H) (s : ℝ) (hs : 0 < s)
    (hZero : coeff q 0 = 0)
    (hCoeff : ∀ (n : ℤ), n ≠ 0 →
      ‖coeff q n‖ ≤ (‖coeff ua n‖ + ‖coeff ub n‖) / s)
    (hValue : ‖ub‖ ≤ ‖ua‖) :
    ‖q‖ ≤ (2 / s) * ‖ua‖ := by
  have hPos : 0 ≤ (2 / s) * ‖ua‖ := by positivity
  have hSq (n : ℤ) :
      s ^ 2 * ‖coeff q n‖ ^ 2 ≤
      2 * (‖coeff ua n‖ ^ 2 + ‖coeff ub n‖ ^ 2) := by
    by_cases hn : n = 0
    · subst n
      rw [hZero, norm_zero]
      nlinarith [sq_nonneg (‖coeff ua 0‖), sq_nonneg (‖coeff ub 0‖)]
    · have hq := hCoeff n hn
      have hqS : s * ‖coeff q n‖ ≤
          ‖coeff ua n‖ + ‖coeff ub n‖ := by
        have hh := (le_div_iff₀ hs).mp hq
        simpa only [mul_comm] using hh
      have hSqBound : (s * ‖coeff q n‖) ^ 2 ≤
          (‖coeff ua n‖ + ‖coeff ub n‖) ^ 2 :=
        (sq_le_sq₀
          (mul_nonneg hs.le (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hqS
      have hSquare :
          (‖coeff ua n‖ + ‖coeff ub n‖) ^ 2 ≤
          2 * (‖coeff ua n‖ ^ 2 + ‖coeff ub n‖ ^ 2) := by
        nlinarith [sq_nonneg (‖coeff ua n‖ - ‖coeff ub n‖)]
      calc
        s ^ 2 * ‖coeff q n‖ ^ 2 =
            (s * ‖coeff q n‖) ^ 2 := by ring
        _ ≤ (‖coeff ua n‖ + ‖coeff ub n‖) ^ 2 := hSqBound
        _ ≤ 2 * (‖coeff ua n‖ ^ 2 + ‖coeff ub n‖ ^ 2) := hSquare
  have hFinite (z : Finset ℤ) :
      (∑ n ∈ z, ‖(transform q) n‖ ^ 2) ≤
      ((2 / s) * ‖ua‖) ^ 2 := by
    have hSum :
        s ^ 2 * (∑ n ∈ z, ‖(transform q) n‖ ^ 2) ≤
        2 * ((∑ n ∈ z, ‖(transform ua) n‖ ^ 2) +
          (∑ n ∈ z, ‖(transform ub) n‖ ^ 2)) := by
      calc
        s ^ 2 * (∑ n ∈ z, ‖(transform q) n‖ ^ 2) =
          ∑ n ∈ z, s ^ 2 * ‖(transform q) n‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ n ∈ z,
            2 * (‖(transform ua) n‖ ^ 2 + ‖(transform ub) n‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro n hn
          exact hSq n
        _ = 2 * ((∑ n ∈ z, ‖(transform ua) n‖ ^ 2) +
            (∑ n ∈ z, ‖(transform ub) n‖ ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hUa : ∑ n ∈ z, ‖(transform ua) n‖ ^ 2 ≤ ‖ua‖ ^ 2 := by
      have hh := lp.sum_rpow_le_norm_rpow
        (by norm_num : 0 < (2 : ENNReal).toReal) (transform ua) z
      simpa only [show (2 : ENNReal).toReal = 2 by norm_num,
        transform.norm_map, Real.rpow_two] using hh
    have hUb : ∑ n ∈ z, ‖(transform ub) n‖ ^ 2 ≤ ‖ub‖ ^ 2 := by
      have hh := lp.sum_rpow_le_norm_rpow
        (by norm_num : 0 < (2 : ENNReal).toReal) (transform ub) z
      simpa only [show (2 : ENNReal).toReal = 2 by norm_num,
        transform.norm_map, Real.rpow_two] using hh
    have hUbSq : ‖ub‖ ^ 2 ≤ ‖ua‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hValue
    have hTotal : s ^ 2 * (∑ n ∈ z, ‖(transform q) n‖ ^ 2) ≤
        4 * ‖ua‖ ^ 2 := by
      calc
        _ ≤ 2 * ((∑ n ∈ z, ‖(transform ua) n‖ ^ 2) +
            (∑ n ∈ z, ‖(transform ub) n‖ ^ 2)) := hSum
        _ ≤ 2 * (‖ua‖ ^ 2 + ‖ub‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hUa hUb) (by norm_num)
        _ ≤ 4 * ‖ua‖ ^ 2 := by nlinarith
    have hsSq : 0 < s ^ 2 := pow_pos hs _
    have hDiv : (∑ n ∈ z, ‖(transform q) n‖ ^ 2) ≤
        (4 * ‖ua‖ ^ 2) / s ^ 2 := by
      apply (le_div_iff₀ hsSq).mpr
      calc
        (∑ n ∈ z, ‖(transform q) n‖ ^ 2) * s ^ 2 =
          s ^ 2 * (∑ n ∈ z, ‖(transform q) n‖ ^ 2) := mul_comm _ _
        _ ≤ 4 * ‖ua‖ ^ 2 := hTotal
    calc
      _ ≤ (4 * ‖ua‖ ^ 2) / s ^ 2 := hDiv
      _ = ((2 / s) * ‖ua‖) ^ 2 := by
        field_simp [ne_of_gt hs]
        ring
  have hFourier : ‖transform q‖ ≤ (2 / s) * ‖ua‖ := by
    apply lp.norm_le_of_forall_sum_le
      (by norm_num : 0 < (2 : ENNReal).toReal) hPos
    intro z
    simpa only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using hFinite z
  calc
    ‖q‖ = ‖transform q‖ := (transform.norm_map q).symm
    _ ≤ (2 / s) * ‖ua‖ := hFourier

end ArithCoh.Archimedean.WentworthCircle
end
