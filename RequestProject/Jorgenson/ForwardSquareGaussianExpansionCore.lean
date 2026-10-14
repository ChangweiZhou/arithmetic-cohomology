module

public import RequestProject.Jorgenson.ForwardSquareGaussianPoissonCore
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! Explicit first two small-time terms for the actual square lattice.
The nonzero integer-frequency gap and Poisson formula give a quantitative
linear remainder. No heat asymptotic is a premise. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

private theorem squareFrequency_norm_ge_one (m : Fin 2 → ℤ) (hm : m ≠ 0) :
    1 ≤ ∑ i : Fin 2, (m i : ℝ) ^ 2 := by
  have hn : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hm
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hc (n : ℤ) (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hi : (1 : ℤ) ≤ n ^ 2 := Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hn)
    exact_mod_cast hi
  simp only [Fin.sum_univ_two]
  rcases hn with h0 | h1
  · linarith [hc (m 0) h0, sq_nonneg (m 1 : ℝ)]
  · linarith [hc (m 1) h1, sq_nonneg (m 0 : ℝ)]

private theorem squareGaussian_ge_one (s : ℝ) (hs : 0 < s) :
    1 ≤ ∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) s m := by
  have h := (finiteLatticeGaussian_summable 2 (fun _ => 0) s hs).le_tsum 0
    (fun m _ => (Real.exp_pos _).le)
  simpa [finiteLatticeGaussian] using h

/-- Uniform exponential decay of the actual nonconstant lattice contribution. -/
theorem squareGaussian_largeTime (s : ℝ) (hs : 1 ≤ s) :
    (∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) s m) - 1 ≤
      (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp (-Real.pi * (s - 1)) := by
  classical
  let c := Real.exp (-Real.pi * (s - 1))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hsum := (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable.add
    ((finiteLatticeGaussian_summable 2 (fun _ => 0) 1 (by norm_num)).mul_left c)
  have hpoint (m : Fin 2 → ℤ) : finiteLatticeGaussian 2 (fun _ => 0) s m ≤
      (if m = 0 then 1 else 0) + c * finiteLatticeGaussian 2 (fun _ => 0) 1 m := by
    by_cases hm : m = 0
    · subst m
      simpa [finiteLatticeGaussian] using hc
    · rw [if_neg hm, zero_add]
      unfold finiteLatticeGaussian c
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn := squareFrequency_norm_ge_one m hm
      simp only [add_zero, mul_one]
      have hx := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hn)
      have hx' := mul_nonneg Real.pi_pos.le hx
      nlinarith only [hx']
  have hbound := (finiteLatticeGaussian_summable 2 _ s (lt_of_lt_of_le zero_lt_one hs)).tsum_le_tsum hpoint hsum
  rw [Summable.tsum_add (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).summable
    ((finiteLatticeGaussian_summable 2 _ 1 (by norm_num)).mul_left c),
    (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq, tsum_mul_left] at hbound
  have hunif := finiteLatticeGaussian_tsum_uniform 2 (fun _ => 0) 1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hunif hc
  simp only [mul_one] at hmul
  dsimp only [c] at hbound hmul
  nlinarith

/-- The actual square lattice has leading coefficient one and zero constant term. -/
theorem squareGaussian_smallTime_twoTerm (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    |(∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) s m) - 1 / s| ≤
      (2 * (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi / Real.pi ^ 2) * s := by
  have hu : 1 ≤ 1 / s := (le_div_iff₀ hs).mpr (by simpa using hs1)
  have hlarge := squareGaussian_largeTime (1 / s) hu
  have hnonneg := squareGaussian_ge_one (1 / s) (one_div_pos.mpr hs)
  rw [finiteLatticeGaussian_two_poisson s hs]
  have hid (x : ℝ) : 1 / s * x - 1 / s = (x - 1) / s := by ring
  rw [hid, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hnonneg) hs.le)]
  have hexp : Real.exp (-Real.pi / s) ≤ 2 * s ^ 2 / Real.pi ^ 2 := by
    have hx : 0 < Real.pi / s := div_pos Real.pi_pos hs
    have hq := Real.pow_div_factorial_le_exp (Real.pi / s) hx.le 2
    norm_num at hq
    calc
      _ = 1 / Real.exp (Real.pi / s) := by rw [neg_div, Real.exp_neg, one_div]
      _ ≤ 1 / ((Real.pi / s) ^ 2 / 2) :=
        one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hx) (by norm_num)) hq
      _ = _ := by field_simp [hs.ne', Real.pi_ne_zero] <;> ring
  have heq : Real.exp (-Real.pi * (1 / s - 1)) =
      Real.exp Real.pi * Real.exp (-Real.pi / s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at hlarge
  have hpos : 0 ≤ (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ((2 / (1 - Real.exp (-Real.pi))) ^ 2 *
        (Real.exp Real.pi * Real.exp (-Real.pi / s))) / s :=
      div_le_div_of_nonneg_right hlarge hs.le
    _ ≤ ((2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi *
        (2 * s ^ 2 / Real.pi ^ 2)) / s := by
      apply div_le_div_of_nonneg_right _ hs.le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hexp hpos
    _ = _ := by field_simp [hs.ne', Real.pi_ne_zero] <;> ring

end ArithCoh.Jorgenson.ForwardThetaGaussian
