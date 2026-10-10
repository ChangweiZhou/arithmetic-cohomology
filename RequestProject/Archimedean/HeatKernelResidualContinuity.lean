module

public import RequestProject.Archimedean.HeatKernelConvolutionContinuity
public import RequestProject.Archimedean.HeatKernelEnvelopeMono

/-! Fresh adapted reconstruction, requiring new Lean validation.
Continuity of the actual residual powers and corrected kernel from the
initial kernel continuity, fixed source supports, and proved mass profiles. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem envelope_residualProfile_coarse
    {K : ℝ → X → X → ℂ} {C T : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hK : MeasureHeatKernelEnvelope μ K (heatResidualProfile C n) T) :
    MeasureHeatKernelEnvelope μ K
      (heatResidualProfile (C * (2 * Real.pi * C * Real.sqrt T) ^ n) 0) T := by
  apply measureHeatKernelEnvelope_mono_profile μ hK
  intro u hu huT
  convert heatResidualProfile_frozen_le hC huT n using 1
  simp only [heatResidualProfile, pow_zero, mul_one]
  ring

theorem envelope_constantProfile_halfPower
    {K : ℝ → X → X → ℂ} {B T : ℝ} (hB : 0 ≤ B)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T) :
    MeasureHeatKernelEnvelope μ K (heatResidualProfile (B * Real.sqrt T) 0) T := by
  apply measureHeatKernelEnvelope_mono_profile μ hK
  intro u hu huT
  simp only [heatResidualProfile, pow_zero, mul_one]
  apply (le_div_iff₀ (Real.sqrt_pos.2 hu)).2
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huT) hB

variable [TopologicalSpace X] [FirstCountableTopology X]

theorem heatKernelStripContinuous_leftResidual
    {E : ℝ → X → X → ℂ} {C T : ℝ} {S : Set X}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hcont : HeatKernelStripContinuous E T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hsupport : HeatKernelSourceSupport E T S)
    (n : ℕ) : HeatKernelStripContinuous (measureHeatLeftResidual μ E n) T := by
  induction n with
  | zero => exact hcont
  | succ n ih =>
    exact heatKernelStripContinuous_convolution μ hC (by positivity) hE
      (envelope_residualProfile_coarse μ hC n (envelope_measureHeatLeftResidual μ hC hE n))
      hcont ih hS hfinite hsupport

theorem heatKernelStripContinuous_leftSignedResidual
    {E : ℝ → X → X → ℂ} {C T : ℝ} {S : Set X}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hcont : HeatKernelStripContinuous E T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hsupport : HeatKernelSourceSupport E T S)
    (n : ℕ) : HeatKernelStripContinuous (measureHeatLeftSignedResidual μ E n) T := by
  intro δ hδ
  exact continuousOn_const.mul (heatKernelStripContinuous_leftResidual μ hC hE hcont hS hfinite hsupport n δ hδ)

theorem heatKernelStripContinuous_residualSum
    {E : ℝ → X → X → ℂ} {C T : ℝ} {S : Set X}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hsmall : 2 * Real.pi * C * Real.sqrt T < 1)
    (hcont : HeatKernelStripContinuous E T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤) (hsupport : HeatKernelSourceSupport E T S) :
    HeatKernelStripContinuous (measureHeatResidualSum μ E) T := by
  intro δ hδ
  exact continuousOn_measureHeatResidualSum μ hC hδ hE hsmall
    (fun n => heatKernelStripContinuous_leftSignedResidual μ hC hE hcont hS hfinite hsupport n δ hδ)

theorem heatKernelStripContinuous_parametrixTerm
    {K E : ℝ → X → X → ℂ} {B C T : ℝ} {S : Set X}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hKcont : HeatKernelStripContinuous K T) (hEcont : HeatKernelStripContinuous E T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤)
    (hKsupport : HeatKernelSourceSupport K T S) (hEsupport : HeatKernelSourceSupport E T S)
    (n : ℕ) : HeatKernelStripContinuous (measureHeatParametrixTerm μ K E n) T := by
  exact heatKernelStripContinuous_convolution μ (by positivity) (by positivity)
    (envelope_constantProfile_halfPower μ hB hK)
    (envelope_residualProfile_coarse μ hC n (envelope_measureHeatLeftSignedResidual μ hC hE n))
    hKcont (heatKernelStripContinuous_leftSignedResidual μ hC hE hEcont hS hfinite hEsupport n)
    hS hfinite hKsupport

theorem heatKernelStripContinuous_correctedKernel
    {K E : ℝ → X → X → ℂ} {B C T : ℝ} {S : Set X}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hsmall : 2 * Real.pi * C * Real.sqrt T < 1)
    (hKcont : HeatKernelStripContinuous K T) (hEcont : HeatKernelStripContinuous E T)
    (hS : MeasurableSet S) (hfinite : μ S ≠ ⊤)
    (hKsupport : HeatKernelSourceSupport K T S) (hEsupport : HeatKernelSourceSupport E T S) :
    HeatKernelStripContinuous (measureHeatCorrectedKernel μ K E) T := by
  intro δ hδ
  exact continuousOn_measureHeatCorrectedKernel μ hB hC hδ hK hE hsmall (hKcont δ hδ)
    (fun n => heatKernelStripContinuous_parametrixTerm μ hB hC hK hE hKcont hEcont hS hfinite
      hKsupport hEsupport n δ hδ)

end ArithCoh.Archimedean
