import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Faltings 2021, Lemma 4 and Proposition 5: annular correction

For logarithmic coordinates r,q in [0,1], the non-affine correction is
  min (r(1-q)) ((1-r)q).
We compute its *actual interval integral* and iterated interval integral.
They are the 1/2 and 1/12 constants in the Arakelov Green-function
averaging of pp. 77-78. This is a model calculation on [0,1], not a
construction of the Arakelov measure on a degenerating complex curve.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degeneration

def annularTent (r q : ℝ) : ℝ :=
  min (r * (1 - q)) ((1 - r) * q)

theorem annularTent_left (r q : ℝ) (h : q ≤ r) :
    annularTent r q = (1 - r) * q := by
  unfold annularTent
  apply min_eq_right
  nlinarith

theorem annularTent_right (r q : ℝ) (h : r ≤ q) :
    annularTent r q = r * (1 - q) := by
  unfold annularTent
  apply min_eq_left
  nlinarith

theorem annularTent_symm (r q : ℝ) :
    annularTent r q = annularTent q r := by
  unfold annularTent
  calc
    min (r * (1 - q)) ((1 - r) * q) =
        min ((1 - q) * r) (q * (1 - r)) := by congr 1 <;> ring
    _ = min (q * (1 - r)) ((1 - q) * r) := min_comm _ _

theorem annularTent_nonneg (r q : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ annularTent r q := by
  unfold annularTent
  apply le_min
  · exact mul_nonneg hr0 (sub_nonneg.mpr hq1)
  · exact mul_nonneg (sub_nonneg.mpr hr1) hq0

theorem annularTent_diagonal (r : ℝ) :
    annularTent r r = r * (1 - r) := by
  unfold annularTent
  have h : r * (1 - r) = (1 - r) * r := by ring
  rw [h, min_self]

theorem annularTent_peak (r q : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    annularTent r q ≤ r * (1 - r) := by
  rcases le_total q r with h | h
  · rw [annularTent_left r q h]
    calc
      _ ≤ (1 - r) * r :=
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr1)
      _ = _ := by ring
  · rw [annularTent_right r q h]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hr0

theorem annularTent_midpoint :
    annularTent (1 / 2 : ℝ) (1 / 2 : ℝ) = 1 / 4 := by
  norm_num [annularTent]

private theorem integral_annular_left (r : ℝ) :
    (∫ q : ℝ in 0..r, (1 - r) * q) = (1 - r) * r ^ 2 / 2 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun q : ℝ => ((1 - r) / 2) * q ^ 2)
    (a := 0) (b := r) (f' := fun q : ℝ => (1 - r) * q) ?_ ?_
  · convert hi using 1 <;> norm_num <;> ring
  · intro q _
    convert (((hasDerivAt_id q).pow 2).const_mul ((1 - r) / 2))
      using 1 <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun q : ℝ => (1 - r) * q)).intervalIntegrable _ _

private theorem integral_annular_right (r : ℝ) :
    (∫ q : ℝ in r..1, r * (1 - q)) = r * (1 - r) ^ 2 / 2 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun q : ℝ => r * (q - q ^ 2 / 2))
    (a := r) (b := 1) (f' := fun q : ℝ => r * (1 - q)) ?_ ?_
  · convert hi using 1 <;> norm_num <;> ring
  · intro q _
    convert (((hasDerivAt_id q).sub
      (((hasDerivAt_id q).pow 2).div_const 2)).const_mul r) using 1 <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun q : ℝ => r * (1 - q))).intervalIntegrable _ _

/-- Faltings's exact 1/2 average of the non-linear annular correction.
This statement integrates the literal min expression, not a claimed
average supplied as an axiom or hypothesis. -/
theorem integral_annularTent (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ q : ℝ in 0..1, annularTent r q) = r * (1 - r) / 2 := by
  have hcont : Continuous (fun q : ℝ => annularTent r q) := by
    unfold annularTent
    fun_prop
  have hi0 : IntervalIntegrable (fun q : ℝ => annularTent r q) MeasureTheory.volume 0 r :=
    hcont.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun q : ℝ => annularTent r q) MeasureTheory.volume r 1 :=
    hcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
  have hleft :
      (∫ q : ℝ in 0..r, annularTent r q) =
        ∫ q : ℝ in 0..r, (1 - r) * q := by
    apply intervalIntegral.integral_congr
    intro q hq
    have hq' : q ∈ Set.Icc (0 : ℝ) r := by
      simpa [Set.uIcc_of_le hr0] using hq
    exact annularTent_left r q hq'.2
  have hright :
      (∫ q : ℝ in r..1, annularTent r q) =
        ∫ q : ℝ in r..1, r * (1 - q) := by
    apply intervalIntegral.integral_congr
    intro q hq
    have hq' : q ∈ Set.Icc r (1 : ℝ) := by
      simpa [Set.uIcc_of_le hr1] using hq
    exact annularTent_right r q hq'.1
  calc
    (∫ q : ℝ in 0..1, annularTent r q) =
        (∫ q : ℝ in 0..r, annularTent r q) +
          (∫ q : ℝ in r..1, annularTent r q) := hsplit.symm
    _ = (1 - r) * r ^ 2 / 2 + r * (1 - r) ^ 2 / 2 := by
      rw [hleft, hright, integral_annular_left, integral_annular_right]
    _ = r * (1 - r) / 2 := by ring

/-- The elementary polynomial second-average calculation. -/
private theorem integral_annularMean :
    (∫ r : ℝ in 0..1, r * (1 - r) / 2) = 1 / 12 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => r ^ 2 / 4 - r ^ 3 / 6)
    (a := 0) (b := 1) (f' := fun r : ℝ => r * (1 - r) / 2) ?_ ?_
  · convert hi using 1 <;> norm_num <;> ring
  · intro r _
    convert ((((hasDerivAt_id r).pow 2).div_const 4).sub
      (((hasDerivAt_id r).pow 3).div_const 6))
      using 1 <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun r : ℝ => r * (1 - r) / 2)).intervalIntegrable _ _

/-- The 1/12 iterated integral appearing in the constant term of
Faltings 2021, Proposition 5. -/
theorem integral_integral_annularTent :
    (∫ r : ℝ in 0..1, ∫ q : ℝ in 0..1, annularTent r q) = 1 / 12 := by
  calc
    (∫ r : ℝ in 0..1, ∫ q : ℝ in 0..1, annularTent r q) =
        ∫ r : ℝ in 0..1, r * (1 - r) / 2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hr
      exact integral_annularTent r hr'.1 hr'.2
    _ = 1 / 12 := integral_annularMean

/-- The one-argument term printed in Proposition 5. -/
def oneArgumentCorrection (genus weight length r : ℝ) : ℝ :=
  r * (1 - r) * weight * length / (2 * genus)

/-- The two-argument correction printed in Proposition 5. -/
def twoArgumentCorrection (genus weight length r q : ℝ) : ℝ :=
  (r * (1 - r) + q * (1 - q)) * weight * length / (2 * genus) -
    annularTent r q * length

theorem twoArgumentCorrection_decomposition (genus weight length r q : ℝ) :
    twoArgumentCorrection genus weight length r q =
      oneArgumentCorrection genus weight length r +
        oneArgumentCorrection genus weight length q -
          annularTent r q * length := by
  unfold twoArgumentCorrection oneArgumentCorrection
  ring

theorem twoArgumentCorrection_symm (genus weight length r q : ℝ) :
    twoArgumentCorrection genus weight length r q =
      twoArgumentCorrection genus weight length q r := by
  unfold twoArgumentCorrection
  rw [annularTent_symm]
  ring

theorem averaged_annular_constant (genus weight length : ℝ) :
    weight ^ 2 * length / genus ^ 2 *
      (∫ r : ℝ in 0..1, ∫ q : ℝ in 0..1, annularTent r q) =
        weight ^ 2 * length / (12 * genus ^ 2) := by
  rw [integral_integral_annularTent]
  ring

end ArithCoh.Faltings.Degeneration
