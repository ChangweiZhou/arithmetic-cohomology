module

public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Archimedean.HeatKernelMassSupProfile

/-! Reconstructed geometric majorants for genuine left Volterra powers. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

def heatResidualProfile (C : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ n

theorem heatResidualProfile_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (t : ℝ) :
    0 ≤ heatResidualProfile C n t := by
  unfold heatResidualProfile
  positivity

theorem heatResidualProfile_frozen_le {C s t : ℝ} (hC : 0 ≤ C) (hst : s ≤ t) (n : ℕ) :
    heatResidualProfile C n s ≤ (C / Real.sqrt s) * (2 * Real.pi * C * Real.sqrt t) ^ n := by
  unfold heatResidualProfile
  gcongr

theorem heatResidualProfile_time_bound {C t s : ℝ} (hC : 0 ≤ C)
    (hs : s ∈ Ioo 0 t) (n : ℕ) :
    heatResidualProfile C 0 (t - s) * heatResidualProfile C n s ≤
      (C ^ 2 * (2 * Real.pi * C * Real.sqrt t) ^ n) *
        ((Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) := by
  calc
    _ ≤ heatResidualProfile C 0 (t - s) *
        ((C / Real.sqrt s) * (2 * Real.pi * C * Real.sqrt t) ^ n) :=
      mul_le_mul_of_nonneg_left (heatResidualProfile_frozen_le hC hs.2.le n)
        (heatResidualProfile_nonneg hC 0 (t - s))
    _ = _ := by simp only [heatResidualProfile, pow_zero, mul_one]; ring

theorem integrableOn_heatResidualProfile_product {C t : ℝ} (hC : 0 ≤ C)
    (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun s => heatResidualProfile C 0 (t - s) * heatResidualProfile C n s)
      (Ioo 0 t) := by
  apply ((integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul
    (C ^ 2 * (2 * Real.pi * C * Real.sqrt t) ^ n)).mono'
  · unfold heatResidualProfile
    fun_prop
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    rw [Real.norm_of_nonneg (mul_nonneg (heatResidualProfile_nonneg hC 0 _)
      (heatResidualProfile_nonneg hC n _))]
    exact heatResidualProfile_time_bound hC hs n

theorem integral_heatResidualProfile_product_le {C t : ℝ} (hC : 0 ≤ C)
    (ht : 0 < t) (n : ℕ) :
    (∫ s in Ioo 0 t, heatResidualProfile C 0 (t - s) * heatResidualProfile C n s) ≤
      heatResidualProfile C (n + 1) t / 2 := by
  have hi := integrableOn_heatResidualProfile_product hC ht n
  calc
    _ ≤ ∫ s in Ioo 0 t,
        (C ^ 2 * (2 * Real.pi * C * Real.sqrt t) ^ n) *
          ((Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) := by
      apply integral_mono_ae hi ((integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo
        (fun s hs => heatResidualProfile_time_bound hC hs n)
    _ = (C ^ 2 * (2 * Real.pi * C * Real.sqrt t) ^ n) * Real.pi := by
      rw [integral_const_mul, integral_chartHeatTime_inv_sqrt_pair ht]
    _ = _ := by
      unfold heatResidualProfile
      rw [pow_succ]
      field_simp [(Real.sqrt_pos.2 ht).ne']
      ring

end ArithCoh.Archimedean
