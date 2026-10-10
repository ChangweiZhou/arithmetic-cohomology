module

public import RequestProject.Archimedean.HeatKernelParametrixMass
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! The literal Volterra correction defines an L2 integral operator whose
norm vanishes at the square-root rate. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
  (hB : 0 ≤ B) (hC : 0 ≤ C)
  (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
  (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
  (ht : 0 < t) (htT : t ≤ T) (hsmall : 2 * Real.pi * C * Real.sqrt t < 1)

include hB hC hK hE ht htT hsmall in
theorem measurable_measureHeatParametrixTail_zero :
    Measurable (fun p : X × X => measureHeatParametrixTail μ K E 0 t p.1 p.2) := by
  have hm (n : ℕ) : Measurable (fun p : X × X =>
      measureHeatParametrixTerm μ K E n t p.1 p.2) :=
    (measurable_measureHeatConvolution μ hK
      (envelope_measureHeatLeftSignedResidual μ hC hE n)).comp
        (show Measurable (fun p : X × X => (t, p.1, p.2)) from by fun_prop)
  apply measurable_of_tendsto_metrizable
    (fun n => Finset.measurable_sum (Finset.range n) (fun k _ => hm k))
  apply tendsto_pi_nhds.mpr
  intro p
  have hs := summable_measureHeatParametrixTerm μ hB hC hK hE ht htT hsmall p.1 p.2
  simpa only [measureHeatParametrixTail, Nat.add_zero] using
    hs.hasSum.tendsto_sum_nat

def measureHeatParametrixSchurKernel : L2SchurKernel μ μ where
  kernel := measureHeatParametrixTail μ K E 0 t
  measurable := measurable_measureHeatParametrixTail_zero μ hB hC hK hE ht htT hsmall
  rowConstant := (2 * B * C * Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹
  columnConstant := (2 * B * C * Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹
  rowConstant_nonneg := by
    apply mul_nonneg (by positivity)
    exact inv_nonneg.mpr (sub_pos.mpr hsmall).le
  columnConstant_nonneg := by
    apply mul_nonneg (by positivity)
    exact inv_nonneg.mpr (sub_pos.mpr hsmall).le
  row_integrable := fun x =>
    (measureHeatParametrixTail_row_mass μ hB hC hK hE 0 ht htT hsmall x).1.norm
  column_integrable := fun y =>
    (measureHeatParametrixTail_column_mass μ hB hC hK hE 0 ht htT hsmall y).1.norm
  row_bound := fun x => by
    simpa only [pow_zero, mul_one] using
      (measureHeatParametrixTail_row_mass μ hB hC hK hE 0 ht htT hsmall x).2
  column_bound := fun y => by
    simpa only [pow_zero, mul_one] using
      (measureHeatParametrixTail_column_mass μ hB hC hK hE 0 ht htT hsmall y).2

theorem measureHeatParametrixSchurKernel_operator_norm_le
    (hhalf : 2 * Real.pi * C * Real.sqrt t ≤ 1 / 2) :
    ‖(measureHeatParametrixSchurKernel μ hB hC hK hE ht htT hsmall).operator‖ ≤
      4 * B * C * Real.sqrt t := by
  have hn := (measureHeatParametrixSchurKernel μ hB hC hK hE ht htT hsmall).operator_norm_le
  have hm : 0 ≤ (2 * B * C * Real.sqrt t) *
      (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ := by
    apply mul_nonneg (by positivity)
    exact inv_nonneg.mpr (sub_pos.mpr hsmall).le
  change ‖(measureHeatParametrixSchurKernel μ hB hC hK hE ht htT hsmall).operator‖ ≤
    Real.sqrt (((2 * B * C * Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹) *
      ((2 * B * C * Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹)) at hn
  rw [← pow_two, Real.sqrt_sq hm] at hn
  have hi : (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hsmall)).mpr
    linarith
  refine hn.trans ?_
  calc
    _ ≤ (2 * B * C * Real.sqrt t) * 2 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end ArithCoh.Archimedean
