module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Fresh scalar exponential Taylor estimates retaining a common decaying
exponential. These are intended for the actual metric numerator remainder. -/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Archimedean

private theorem scalar_firstTaylor_bound {f f' f'' : ℝ → ℝ} {a b B : ℝ}
    (hB : 0 ≤ B)
    (hf : ∀ s ∈ uIcc a b, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ uIcc a b, HasDerivAt f' (f'' s) s)
    (hbound : ∀ s ∈ uIcc a b, ‖f'' s‖ ≤ B) :
    ‖f b - f a - f' a * (b - a)‖ ≤ B * ‖b - a‖ ^ 2 := by
  have hLip (s : ℝ) (hs : s ∈ uIcc a b) :
      ‖f' s - f' a‖ ≤ B * ‖b - a‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hf' z hz).hasDerivWithinAt) hbound
      (convex_uIcc a b) left_mem_uIcc hs
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hs) hB)
  let g : ℝ → ℝ := fun s => f s - f a - f' a * (s - a)
  have hg (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt g (f' s - f' a) s := by
    simpa only [g, mul_one] using ((hf s hs).sub_const (f a)).sub
      (((hasDerivAt_id s).sub_const a).const_mul (f' a))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg s hs).hasDerivWithinAt) hLip
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  simpa [g, pow_two, mul_assoc] using h

private theorem hasDerivAt_negScaledExp (k s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-k * t))
      (-k * Real.exp (-k * s)) s := by
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id s).const_mul (-k)).exp

private theorem hasDerivAt_negScaledExp_deriv (k s : ℝ) :
    HasDerivAt (fun t : ℝ => -k * Real.exp (-k * t))
      (k ^ 2 * Real.exp (-k * s)) s := by
  convert (hasDerivAt_negScaledExp k s).const_mul (-k) using 1 <;> ring

theorem chartHeatScalarExponential_sub_le {k α a b : ℝ}
    (hk : 0 ≤ k) (ha : α ≤ a) (hb : α ≤ b) :
    |Real.exp (-k * b) - Real.exp (-k * a)| ≤
      k * Real.exp (-k * α) * |b - a| := by
  have hbound (s : ℝ) (hs : s ∈ uIcc a b) :
      ‖-k * Real.exp (-k * s)‖ ≤ k * Real.exp (-k * α) := by
    have hlo : α ≤ s := (le_min ha hb).trans hs.1
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hk,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlo (neg_nonpos.mpr hk))) hk
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hasDerivAt_negScaledExp k s).hasDerivWithinAt)
      hbound (convex_uIcc a b) left_mem_uIcc right_mem_uIcc

theorem chartHeatScalarExponential_firstTaylor_le {k α a b : ℝ}
    (hk : 0 ≤ k) (ha : α ≤ a) (hb : α ≤ b) :
    |Real.exp (-k * b) - Real.exp (-k * a) -
        (-k * Real.exp (-k * a)) * (b - a)| ≤
      k ^ 2 * Real.exp (-k * α) * |b - a| ^ 2 := by
  have hbound (s : ℝ) (hs : s ∈ uIcc a b) :
      ‖k ^ 2 * Real.exp (-k * s)‖ ≤ k ^ 2 * Real.exp (-k * α) := by
    have hlo : α ≤ s := (le_min ha hb).trans hs.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg k),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlo (neg_nonpos.mpr hk))) (sq_nonneg k)
  simpa only [Real.norm_eq_abs] using scalar_firstTaylor_bound
    (mul_nonneg (sq_nonneg k) (Real.exp_nonneg _))
    (fun s _ => hasDerivAt_negScaledExp k s)
    (fun s _ => hasDerivAt_negScaledExp_deriv k s) hbound

end ArithCoh.Archimedean
