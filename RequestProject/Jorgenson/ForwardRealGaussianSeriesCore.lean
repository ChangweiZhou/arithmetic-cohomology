module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-! Exact-body extraction of the existing original Gaussian producer.
Public names, literal lattice and normalization remain unchanged.
The old facade retains its original imports and is checked separately. -/

@[expose] public noncomputable section

open Complex Real
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Genuine summability of a real, shifted Gaussian on all of Z. -/
theorem shiftedGaussian_summable (shift t : ℝ) (ht : 0 < t) :
    Summable (fun m : ℤ => Real.exp (-Real.pi * ((m : ℝ) + shift) ^ 2 * t)) := by
  have h := HurwitzKernelBounds.summable_f_int 0 shift ht
  have heq : (fun m : ℤ => Real.exp (-Real.pi * ((m : ℝ) + shift) ^ 2 * t)) =
      HurwitzKernelBounds.f_int 0 shift t := by
    funext m
    simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  rw [heq]
  exact h

/-- Uniform bound on the actual shifted lattice tsum. No restriction on shift. -/
theorem hurwitzGaussian_uniform (shift : UnitAddCircle) (t : ℝ) (ht : 0 < t) :
    HurwitzKernelBounds.F_int 0 shift t ≤
      2 / (1 - Real.exp (-Real.pi * t)) := by
  have hq : Real.exp (-Real.pi * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    simpa only [neg_mul] using (neg_lt_zero.mpr (mul_pos Real.pi_pos ht))
  have hden : 0 ≤ 1 - Real.exp (-Real.pi * t) :=
    (sub_pos.mpr hq).le
  have hbound (x : ℝ) (hx : 0 ≤ x) :
      HurwitzKernelBounds.F_nat 0 x t ≤
        1 / (1 - Real.exp (-Real.pi * t)) := by
    have hnorm := HurwitzKernelBounds.F_nat_zero_le hx ht
    have hpos : 0 ≤ Real.pi * x ^ 2 * t :=
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg x)) ht.le
    have hexp : Real.exp (-Real.pi * x ^ 2 * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simpa only [neg_mul] using (neg_nonpos.mpr hpos)
    calc
      HurwitzKernelBounds.F_nat 0 x t ≤
          ‖HurwitzKernelBounds.F_nat 0 x t‖ := by
            simpa only [Real.norm_eq_abs] using
              (le_abs_self (HurwitzKernelBounds.F_nat 0 x t))
      _ ≤ Real.exp (-Real.pi * x ^ 2 * t) /
          (1 - Real.exp (-Real.pi * t)) := hnorm
      _ ≤ 1 / (1 - Real.exp (-Real.pi * t)) :=
          div_le_div_of_nonneg_right hexp hden
  obtain ⟨x, hx, rfl⟩ := shift.eq_coe_Ico
  rw [HurwitzKernelBounds.F_int_eq_of_mem_Icc 0 (Set.Ico_subset_Icc_self hx) ht]
  calc
    HurwitzKernelBounds.F_nat 0 x t + HurwitzKernelBounds.F_nat 0 (1 - x) t ≤
        1 / (1 - Real.exp (-Real.pi * t)) +
        1 / (1 - Real.exp (-Real.pi * t)) :=
          add_le_add (hbound x hx.1) (hbound (1-x) (sub_nonneg.mpr hx.2.le))
    _ = 2 / (1 - Real.exp (-Real.pi * t)) := by ring

/-- The real-shift version is a genuine Z-indexed tsum, not a truncation. -/
theorem shiftedGaussian_tsum_uniform (shift t : ℝ) (ht : 0 < t) :
    (∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + shift) ^ 2 * t)) ≤
      2 / (1 - Real.exp (-Real.pi * t)) := by
  convert hurwitzGaussian_uniform (shift : UnitAddCircle) t ht using 1
  simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe,
    HurwitzKernelBounds.f_int, pow_zero, one_mul]

end ArithCoh.Jorgenson.ForwardThetaGaussian
