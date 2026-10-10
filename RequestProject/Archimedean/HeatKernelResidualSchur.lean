module

public import RequestProject.Archimedean.HeatKernelResidualSeriesMass
public import RequestProject.Archimedean.HeatKernelSchurOperator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The literal convergent residual series is a genuine Schur kernel. Its
operator is constructed from the series integral, and both mass bounds follow
from the accepted integrated tails. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {E : ℝ → X → X → ℂ} {C T t : ℝ}
  (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
  (ht : 0 < t) (htT : t ≤ T) (hsmall : 2 * Real.pi * C * Real.sqrt t < 1)

include hC hE ht htT hsmall in
theorem measurable_measureHeatResidualSum_at :
    Measurable (fun p : X × X => measureHeatResidualSum μ E t p.1 p.2) := by
  have hm (n : ℕ) : Measurable (fun p : X × X =>
      measureHeatLeftSignedResidual μ E n t p.1 p.2) :=
    (envelope_measureHeatLeftSignedResidual μ hC hE n).measurable.comp
      (show Measurable (fun p : X × X => (t, p.1, p.2)) from by fun_prop)
  apply measurable_of_tendsto_metrizable
    (fun n => Finset.measurable_sum (Finset.range n) (fun k _ => hm k))
  apply tendsto_pi_nhds.mpr
  intro p
  exact (summable_measureHeatLeftSignedResidual μ hC hE ht htT hsmall p.1 p.2).hasSum.tendsto_sum_nat

def measureHeatResidualSchurKernel : L2SchurKernel μ μ where
  kernel := measureHeatResidualSum μ E t
  measurable := measurable_measureHeatResidualSum_at μ hC hE ht htT hsmall
  rowConstant := (C / Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹
  columnConstant := (C / Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹
  rowConstant_nonneg := mul_nonneg (div_nonneg hC (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (sub_pos.mpr hsmall).le)
  columnConstant_nonneg := mul_nonneg (div_nonneg hC (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (sub_pos.mpr hsmall).le)
  row_integrable := by
    intro x
    simpa only [measureHeatResidualTail, Nat.add_zero, measureHeatResidualSum]
      using (measureHeatResidualTail_row_mass μ hC hE 0 ht htT hsmall x).1.norm
  column_integrable := by
    intro y
    simpa only [measureHeatResidualTail, Nat.add_zero, measureHeatResidualSum]
      using (measureHeatResidualTail_column_mass μ hC hE 0 ht htT hsmall y).1.norm
  row_bound := by
    intro x
    simpa only [measureHeatResidualTail, Nat.add_zero, measureHeatResidualSum, pow_zero, mul_one]
      using (measureHeatResidualTail_row_mass μ hC hE 0 ht htT hsmall x).2
  column_bound := by
    intro y
    simpa only [measureHeatResidualTail, Nat.add_zero, measureHeatResidualSum, pow_zero, mul_one]
      using (measureHeatResidualTail_column_mass μ hC hE 0 ht htT hsmall y).2

@[simp] theorem measureHeatResidualSchurKernel_kernel :
    (measureHeatResidualSchurKernel μ hC hE ht htT hsmall).kernel =
      measureHeatResidualSum μ E t := rfl

theorem measureHeatResidualSchurKernel_mass_le
    (hhalf : 2 * Real.pi * C * Real.sqrt t ≤ 1 / 2) :
    (measureHeatResidualSchurKernel μ hC hE ht htT hsmall).rowConstant ≤
      2 * C / Real.sqrt t := by
  change (C / Real.sqrt t) * (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ ≤ _
  have hi : (1 - 2 * Real.pi * C * Real.sqrt t)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (sub_pos.mpr hsmall)).mpr
    linarith
  calc
    _ ≤ (C / Real.sqrt t) * 2 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end ArithCoh.Archimedean
