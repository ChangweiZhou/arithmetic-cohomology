module

public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Ring

/-! Exact integral extending the parent-owned time integrability producer.
This source defines no duplicate time integrability theorem. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem integral_chartHeatTime_inv_sqrt {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, (Real.sqrt s)⁻¹) = 2 * Real.sqrt t := by
  calc
    _ = ∫ s in Ioo 0 t, s ^ (-(1 / 2 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      change (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ))
      rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
    _ = ∫ s in (0 : ℝ)..t, s ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    _ = 2 * Real.sqrt t := by
      rw [_root_.integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      norm_num [← Real.sqrt_eq_rpow] <;> ring

end ArithCoh.Archimedean
