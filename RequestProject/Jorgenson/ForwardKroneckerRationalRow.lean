module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Actual reciprocal-quadratic row sum. The existing cotangent
Mittag-Leffler theorem supplies the sum, then its exponential expression
produces the eta-series row contribution. No row value is assumed. -/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

theorem quadraticRow_hasSum (m : ℝ) (hm : 0 < m) :
    HasSum (fun n : ℕ => (1 : ℂ) / ((m : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2))
      ((Real.pi : ℂ) / (2 * (m : ℂ)) *
        ((1 + (Real.exp (-2 * Real.pi * m) : ℂ)) /
          (1 - (Real.exp (-2 * Real.pi * m) : ℂ))) - 1 / (2 * (m : ℂ) ^ 2)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hz : (m : ℂ) * I ∈ Complex.integerComplement :=
    UpperHalfPlane.coe_mem_integerComplement ⟨(m : ℂ) * I, by simpa using hm⟩
  have hsum : HasSum (fun n : ℕ => cotTerm ((m : ℂ) * I) n)
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((m : ℂ) * I)) -
        1 / ((m : ℂ) * I)) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have ht (n : ℕ) : (I / (2 * (m : ℂ))) * cotTerm ((m : ℂ) * I) n =
      1 / ((m : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) := by
    have hd : (m : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 := by
      exact_mod_cast (show m ^ 2 + ((n : ℝ) + 1) ^ 2 ≠ 0 from
        ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg _)))
    rw [cotTerm_identity hz]
    have he : ((m : ℂ) * I + ((n : ℂ) + 1)) *
        ((m : ℂ) * I - ((n : ℂ) + 1)) =
        -((m : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) := by
      ring_nf
      simp [Complex.I_sq, sub_eq_add_neg]
    rw [he]
    field_simp [hm0, hd]
    <;> ring_nf
    <;> simp [Complex.I_sq]
  have h := hsum.mul_left (I / (2 * (m : ℂ)))
  simp_rw [ht] at h
  have hq : (1 : ℂ) - (Real.exp (-2 * Real.pi * m) : ℂ) ≠ 0 := by
    have hn : -2 * Real.pi * m < 0 := by nlinarith [Real.pi_pos]
    exact_mod_cast (sub_pos.mpr (Real.exp_lt_one_iff.mpr hn)).ne'
  have he : Complex.exp (2 * (Real.pi : ℂ) * I * ((m : ℂ) * I)) =
      (Real.exp (-2 * Real.pi * m) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  convert h using 1
  rw [Complex.cot_pi_eq_exp_ratio, he]
  field_simp [hm0, hq, Complex.I_ne_zero]
  <;> ring_nf
  <;> simp [Complex.I_sq]

end ArithCoh.Jorgenson.ForwardKronecker
