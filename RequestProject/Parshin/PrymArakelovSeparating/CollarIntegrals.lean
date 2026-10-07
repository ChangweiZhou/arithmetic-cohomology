import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Real Set MeasureTheory

namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- The reference squared residual weight in cylindrical coordinates. It is
separate from the actual Green metric and its bounded comparison constants. -/
def collarWeight (A b L x : ℝ) : ℝ := Real.exp (A * L - b * x)

/-- A coefficient divisible by the opposite branch parameter contributes this
additional squared exponential factor. The rate d need not equal two. -/
def branchWeight (A b d L x : ℝ) : ℝ :=
  collarWeight A b L x * Real.exp (-d * (L - x))

theorem affine_exp_integral (A r L : ℝ) (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..L, Real.exp (A * L + r * x)) =
      Real.exp (A * L) / r * (Real.exp (r * L) - 1) := by
  simp_rw [Real.exp_add]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp hr,
    integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  ring

theorem collar_weight_integral (A b L : ℝ) (hb : b ≠ 0) :
    (∫ x in (0 : ℝ)..L, collarWeight A b L x) =
      Real.exp (A * L) / b * (1 - Real.exp (-b * L)) := by
  have hfun : (fun x => collarWeight A b L x) =
      (fun x => Real.exp (A * L + (-b) * x)) := by
    funext x
    dsimp [collarWeight]
    congr 1
    ring
  rw [hfun, affine_exp_integral A (-b) L (neg_ne_zero.mpr hb), div_neg]
  ring

theorem branch_weight_integral (A b d L : ℝ) (hdb : d - b ≠ 0) :
    (∫ x in (0 : ℝ)..L, branchWeight A b d L x) =
      Real.exp ((A - b) * L) / (d - b) *
        (1 - Real.exp (-(d - b) * L)) := by
  have hfun : (fun x => branchWeight A b d L x) =
      (fun x => Real.exp ((A - d) * L + (d - b) * x)) := by
    funext x
    dsimp [branchWeight, collarWeight]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, affine_exp_integral (A - d) (d - b) L hdb]
  have he : Real.exp ((A - d) * L) =
      Real.exp ((A - b) * L) * Real.exp (-(d - b) * L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hexp : Real.exp (-(d - b) * L) * Real.exp ((d - b) * L) = 1 := by
    rw [← Real.exp_add]
    rw [show -(d - b) * L + (d - b) * L = 0 by ring, Real.exp_zero]
  have ht : Real.exp (-(d - b) * L) * (Real.exp ((d - b) * L) - 1) =
      1 - Real.exp (-(d - b) * L) := by rw [mul_sub, hexp, mul_one]
  calc
    _ = (Real.exp ((A - b) * L) / (d - b)) *
      (Real.exp (-(d - b) * L) * (Real.exp ((d - b) * L) - 1)) := by ring
    _ = _ := by rw [ht]

theorem collar_weight_integral_upper (A b L : ℝ) (hb : 0 < b) :
    (∫ x in (0 : ℝ)..L, collarWeight A b L x) ≤ Real.exp (A * L) / b := by
  rw [collar_weight_integral A b L (ne_of_gt hb)]
  exact mul_le_of_le_one_right (le_of_lt (div_pos (Real.exp_pos _) hb))
    (sub_le_self _ (Real.exp_nonneg _))

theorem branch_weight_integral_upper (A b d L : ℝ) (hdb : b < d) :
    (∫ x in (0 : ℝ)..L, branchWeight A b d L x) ≤
      Real.exp ((A - b) * L) / (d - b) := by
  rw [branch_weight_integral A b d L (ne_of_gt (sub_pos.mpr hdb))]
  exact mul_le_of_le_one_right
    (le_of_lt (div_pos (Real.exp_pos _) (sub_pos.mpr hdb)))
    (sub_le_self _ (Real.exp_nonneg _))

theorem separating_collar_integral (L : ℝ) :
    (∫ x in (0 : ℝ)..L, Real.exp (8 * L / 9 - 2 * x / 3)) =
      (3 / 2 : ℝ) * Real.exp (8 * L / 9) * (1 - Real.exp (-2 * L / 3)) := by
  calc
    _ = ∫ x in (0 : ℝ)..L, collarWeight (8 / 9) (2 / 3) L x := by
      congr 1
      funext x
      dsimp [collarWeight]
      congr 1
      ring
    _ = _ := by
      rw [collar_weight_integral (8 / 9) (2 / 3) L (by norm_num)]
      rw [show (8 / 9 : ℝ) * L = 8 * L / 9 by ring,
        show -(2 / 3 : ℝ) * L = -2 * L / 3 by ring]
      ring

theorem separating_branch_integral (L : ℝ) :
    (∫ x in (0 : ℝ)..L,
      Real.exp (8 * L / 9 - 2 * x / 3) * Real.exp (-2 * (L - x))) =
      (3 / 4 : ℝ) * Real.exp (2 * L / 9) * (1 - Real.exp (-4 * L / 3)) := by
  calc
    _ = ∫ x in (0 : ℝ)..L, branchWeight (8 / 9) (2 / 3) 2 L x := by
      congr 1
      funext x
      dsimp [branchWeight, collarWeight]
      congr 2
      ring
    _ = _ := by
      rw [branch_weight_integral (8 / 9) (2 / 3) 2 L (by norm_num)]
      rw [show ((8 / 9 : ℝ) - 2 / 3) * L = 2 * L / 9 by ring,
        show -((2 : ℝ) - 2 / 3) * L = -4 * L / 3 by ring]
      ring

theorem collar_weight_continuous (A b L : ℝ) : Continuous (collarWeight A b L) := by
  exact (continuous_const.sub (continuous_const.mul continuous_id)).rexp

theorem branch_weight_continuous (A b d L : ℝ) : Continuous (branchWeight A b d L) := by
  exact (collar_weight_continuous A b L).mul
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp

/-- Uniform coefficient and metric bounds control the actual scalar collar
integral; the actual metric need not equal the reference exponential. -/
theorem bounded_coefficient_collar_upper (f : ℝ → ℂ) (H : ℝ → ℝ)
    (A b L C B : ℝ) (hL : 0 ≤ L) (hb : 0 < b) (hC : 0 ≤ C)
    (hf : IntervalIntegrable (fun x => ‖f x‖ ^ 2 * H x) volume 0 L)
    (hbound : ∀ x ∈ Icc 0 L, ‖f x‖ ≤ C)
    (hHnonneg : ∀ x ∈ Icc 0 L, 0 ≤ H x)
    (hH : ∀ x ∈ Icc 0 L, H x ≤ B * collarWeight A b L x) :
    (∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 * H x) ≤
      C ^ 2 * B * (Real.exp (A * L) / b) := by
  have hmajor : IntervalIntegrable
      (fun x => C ^ 2 * (B * collarWeight A b L x)) volume 0 L :=
    (continuous_const.mul (continuous_const.mul (collar_weight_continuous A b L))).intervalIntegrable _ _
  have hp := intervalIntegral.integral_mono_on hL hf hmajor (fun x hx =>
    (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound x hx)) (hHnonneg x hx)).trans
      (mul_le_mul_of_nonneg_left (hH x hx) (sq_nonneg C)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hp
  have hB : 0 ≤ B := by
    have h0 := hH 0 (by simp [hL])
    have hh := hHnonneg 0 (by simp [hL])
    exact nonneg_of_mul_nonneg_left (hh.trans h0) (Real.exp_pos _)
  exact hp.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (collar_weight_integral_upper A b L hb) (mul_nonneg (sq_nonneg C) hB))

/-- The branch factor is used at the integrand level. The phases of v and g
are arbitrary; only the norm of the plumbing coordinate appears. -/
theorem divisible_coefficient_collar_upper (v g : ℝ → ℂ) (H : ℝ → ℝ)
    (A b L C B : ℝ) (hL : 0 ≤ L) (hb : b < 2) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : IntervalIntegrable (fun x => ‖v x * g x‖ ^ 2 * H x) volume 0 L)
    (hv : ∀ x ∈ Icc 0 L, ‖v x‖ = Real.exp (-(L - x)))
    (hg : ∀ x ∈ Icc 0 L, ‖g x‖ ≤ C)
    (hHnonneg : ∀ x ∈ Icc 0 L, 0 ≤ H x)
    (hH : ∀ x ∈ Icc 0 L, H x ≤ B * collarWeight A b L x) :
    (∫ x in (0 : ℝ)..L, ‖v x * g x‖ ^ 2 * H x) ≤
      C ^ 2 * B * (Real.exp ((A - b) * L) / (2 - b)) := by
  have hmajor : IntervalIntegrable
      (fun x => (C ^ 2 * B) * branchWeight A b 2 L x) volume 0 L :=
    (continuous_const.mul (branch_weight_continuous A b 2 L)).intervalIntegrable _ _
  have he (x : ℝ) : Real.exp (-(L - x)) ^ 2 = Real.exp (-2 * (L - x)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hp := intervalIntegral.integral_mono_on hL hf hmajor (fun x hx => by
    rw [norm_mul, mul_pow, hv x hx, he]
    calc
      _ ≤ (Real.exp (-2 * (L - x)) * C ^ 2) * H x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hg x hx)) (Real.exp_nonneg _))
          (hHnonneg x hx)
      _ ≤ (Real.exp (-2 * (L - x)) * C ^ 2) * (B * collarWeight A b L x) :=
        mul_le_mul_of_nonneg_left (hH x hx) (by positivity)
      _ = _ := by dsimp [branchWeight]; ring)
  rw [intervalIntegral.integral_const_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (branch_weight_integral_upper A b 2 L hb) (mul_nonneg (sq_nonneg C) hB))

/-- Fixed cutoffs only remove positive mass from the comparison model. -/
theorem collar_cutoff_upper (A b L a : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L)
    (hb : 0 < b) :
    (∫ x in a..(L - a), collarWeight A b L x) ≤ Real.exp (A * L) / b := by
  apply (intervalIntegral.integral_mono_interval ha (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun x => Real.exp_nonneg _))
    ((collar_weight_continuous A b L).intervalIntegrable 0 L)).trans
  exact collar_weight_integral_upper A b L hb

theorem branch_cutoff_upper (A b d L a : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L)
    (hdb : b < d) :
    (∫ x in a..(L - a), branchWeight A b d L x) ≤
      Real.exp ((A - b) * L) / (d - b) := by
  apply (intervalIntegral.integral_mono_interval ha (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun x => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    ((branch_weight_continuous A b d L).intervalIntegrable 0 L)).trans
  exact branch_weight_integral_upper A b d L hdb

/-- Bounds on the actual fixed-cutoff collar suffice; the section and metric
are never evaluated at the artificial model endpoints 0 and L. -/
theorem bounded_coefficient_cutoff_collar_upper (f : ℝ → ℂ) (H : ℝ → ℝ)
    (A b L a C B : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L)
    (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : IntervalIntegrable (fun x => ‖f x‖ ^ 2 * H x) volume a (L - a))
    (hbound : ∀ x ∈ Icc a (L - a), ‖f x‖ ≤ C)
    (hHnonneg : ∀ x ∈ Icc a (L - a), 0 ≤ H x)
    (hH : ∀ x ∈ Icc a (L - a), H x ≤ B * collarWeight A b L x) :
    (∫ x in a..(L - a), ‖f x‖ ^ 2 * H x) ≤
      C ^ 2 * B * (Real.exp (A * L) / b) := by
  have hmajor : IntervalIntegrable
      (fun x => C ^ 2 * (B * collarWeight A b L x)) volume a (L - a) :=
    (continuous_const.mul (continuous_const.mul (collar_weight_continuous A b L))).intervalIntegrable _ _
  have hp := intervalIntegral.integral_mono_on (by linarith : a ≤ L - a) hf hmajor
    (fun x hx =>
      (mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound x hx)) (hHnonneg x hx)).trans
        (mul_le_mul_of_nonneg_left (hH x hx) (sq_nonneg C)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hp
  exact hp.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (collar_cutoff_upper A b L a ha haL hb) (mul_nonneg (sq_nonneg C) hB))

/-- The bounded opposite-branch quotient is required only where both bidisk
coordinates lie in the fixed smaller disk, namely the cutoff collar. -/
theorem divisible_coefficient_cutoff_collar_upper (v g : ℝ → ℂ) (H : ℝ → ℝ)
    (A b L a C B : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L)
    (hb : b < 2) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : IntervalIntegrable (fun x => ‖v x * g x‖ ^ 2 * H x) volume a (L - a))
    (hv : ∀ x ∈ Icc a (L - a), ‖v x‖ = Real.exp (-(L - x)))
    (hg : ∀ x ∈ Icc a (L - a), ‖g x‖ ≤ C)
    (hHnonneg : ∀ x ∈ Icc a (L - a), 0 ≤ H x)
    (hH : ∀ x ∈ Icc a (L - a), H x ≤ B * collarWeight A b L x) :
    (∫ x in a..(L - a), ‖v x * g x‖ ^ 2 * H x) ≤
      C ^ 2 * B * (Real.exp ((A - b) * L) / (2 - b)) := by
  have hmajor : IntervalIntegrable
      (fun x => (C ^ 2 * B) * branchWeight A b 2 L x) volume a (L - a) :=
    (continuous_const.mul (branch_weight_continuous A b 2 L)).intervalIntegrable _ _
  have he (x : ℝ) : Real.exp (-(L - x)) ^ 2 = Real.exp (-2 * (L - x)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hp := intervalIntegral.integral_mono_on (by linarith : a ≤ L - a) hf hmajor
    (fun x hx => by
      rw [norm_mul, mul_pow, hv x hx, he]
      calc
        _ ≤ (Real.exp (-2 * (L - x)) * C ^ 2) * H x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hg x hx)) (Real.exp_nonneg _))
            (hHnonneg x hx)
        _ ≤ (Real.exp (-2 * (L - x)) * C ^ 2) * (B * collarWeight A b L x) :=
          mul_le_mul_of_nonneg_left (hH x hx) (by positivity)
        _ = _ := by dsimp [branchWeight]; ring)
  rw [intervalIntegral.integral_const_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (branch_cutoff_upper A b 2 L a ha haL hb) (mul_nonneg (sq_nonneg C) hB))

end ArithCoh.Parshin.PrymArakelovSeparating
