module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Fresh cancellation of the apparent time denominator in the normalized
cubic remainder. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem chartHeatNormalizedCubicTimeFactor_le {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    (Real.sqrt (v * (1 - v))) ^ 3 / v ≤ 1 := by
  let q := Real.sqrt (v * (1 - v))
  have hq2 : q ^ 2 = v * (1 - v) :=
    Real.sq_sqrt (mul_nonneg hv.le (sub_nonneg.mpr hv1.le))
  have hq : q ≤ 1 := by
    apply (Real.sqrt_le_left zero_le_one).mpr
    nlinarith [sq_nonneg (v - 1 / 2)]
  have hu : q * (1 - v) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hv1.le)).trans (by linarith)
  apply (div_le_iff₀ hv).mpr
  change q ^ 3 ≤ 1 * v
  calc
    _ = q * q ^ 2 := by ring
    _ = v * (q * (1 - v)) := by rw [hq2]; ring
    _ ≤ v * 1 := mul_le_mul_of_nonneg_left hu hv.le
    _ = _ := by ring

end ArithCoh.Archimedean
