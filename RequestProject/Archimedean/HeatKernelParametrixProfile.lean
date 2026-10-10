module

public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds
public import RequestProject.Archimedean.ChartHeatTimeHalfPowerIntegral

/-! Genuine one-sided parametrix terms. Their integrated mass is of order
square root of time; the pointwise bound retains the inverse square root. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem integrableOn_constant_heatResidualProfile {B C t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun s => B * heatResidualProfile C n s) (Ioo 0 t) := by
  apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul
    (B * C * (2 * Real.pi * C * Real.sqrt t) ^ n)).mono'
  · unfold heatResidualProfile
    fun_prop
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    rw [Real.norm_of_nonneg (mul_nonneg hB (heatResidualProfile_nonneg hC n s))]
    calc
      _ ≤ B * ((C / Real.sqrt s) * (2 * Real.pi * C * Real.sqrt t) ^ n) :=
        mul_le_mul_of_nonneg_left (heatResidualProfile_frozen_le hC hs.2.le n) hB
      _ = _ := by ring

theorem integral_constant_heatResidualProfile_le {B C t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : 0 < t) (n : ℕ) :
    (∫ s in Ioo 0 t, B * heatResidualProfile C n s) ≤
      (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ n := by
  calc
    _ ≤ ∫ s in Ioo 0 t,
        (B * C * (2 * Real.pi * C * Real.sqrt t) ^ n) * (Real.sqrt s)⁻¹ := by
      apply integral_mono_ae (integrableOn_constant_heatResidualProfile hB hC ht n)
        ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul _)
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro s hs
      calc
        _ ≤ B * ((C / Real.sqrt s) * (2 * Real.pi * C * Real.sqrt t) ^ n) :=
          mul_le_mul_of_nonneg_left (heatResidualProfile_frozen_le hC hs.2.le n) hB
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, integral_chartHeatTime_inv_sqrt ht]; ring

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem norm_measureHeatParametrixTerm_le {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (n : ℕ) (x y : X) :
    ‖measureHeatParametrixTerm μ K E n t x y‖ ≤
      (4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ n := by
  calc
    _ ≤ (2 / t) * ∫ s in Ioo 0 t, B * heatResidualProfile C n s :=
      norm_measureHeatConvolution_profile_le μ hK
        (envelope_measureHeatLeftSignedResidual μ hC hE n) ht htT
        (integrableOn_constant_heatResidualProfile hB hC ht n) x y
    _ ≤ (2 / t) * ((2 * B * C * Real.sqrt t) *
        (2 * Real.pi * C * Real.sqrt t) ^ n) :=
      mul_le_mul_of_nonneg_left (integral_constant_heatResidualProfile_le hB hC ht n)
        (by positivity)
    _ = (4 * B * C) * (Real.sqrt t / t) *
        (2 * Real.pi * C * Real.sqrt t) ^ n := by ring
    _ = _ := by rw [Real.sqrt_div_self]; ring

theorem measureHeatParametrixTerm_row_mass {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (n : ℕ) (x : X) :
    Integrable (measureHeatParametrixTerm μ K E n t x) μ ∧
      (∫ y, ‖measureHeatParametrixTerm μ K E n t x y‖ ∂μ) ≤
        (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ n := by
  have hn := envelope_measureHeatLeftSignedResidual μ hC hE n
  have hp := integrableOn_constant_heatResidualProfile hB hC ht n
  exact ⟨integrable_measureHeatConvolution_row μ hK hn htT hp x,
    (measureHeatConvolution_row_mass_le μ hK hn htT hp x).trans
      (integral_constant_heatResidualProfile_le hB hC ht n)⟩

theorem measureHeatParametrixTerm_column_mass {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (n : ℕ) (y : X) :
    Integrable (fun x => measureHeatParametrixTerm μ K E n t x y) μ ∧
      (∫ x, ‖measureHeatParametrixTerm μ K E n t x y‖ ∂μ) ≤
        (2 * B * C * Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ n := by
  have hn := envelope_measureHeatLeftSignedResidual μ hC hE n
  have hp := integrableOn_constant_heatResidualProfile hB hC ht n
  exact ⟨integrable_measureHeatConvolution_column μ hK hn htT hp y,
    (measureHeatConvolution_column_mass_le μ hK hn htT hp y).trans
      (integral_constant_heatResidualProfile_le hB hC ht n)⟩

end ArithCoh.Archimedean
