module

public import RequestProject.Archimedean.HeatKernelRescaledTimeContinuity
public import RequestProject.Archimedean.HeatKernelParametrixProfile
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Fresh uniform strip-continuity consumers for the literal residual and
parametrix series. Their summable uniform bounds are derived from the already
proved kernel envelopes, rather than supplied as continuity hypotheses for
the sums. Individual term continuity is discharged by the actual convolution
producer in the downstream residual-continuity induction. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  (μ : Measure X) [SFinite μ]

theorem continuousOn_measureHeatResidualSum
    {E : ℝ → X → X → ℂ} {C T δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hsmall : 2 * Real.pi * C * Real.sqrt T < 1)
    (hcont : ∀ n, ContinuousOn
      (fun p : ℝ × X × X => measureHeatLeftSignedResidual μ E n p.1 p.2.1 p.2.2)
      (heatPositiveTimeStrip δ T)) :
    ContinuousOn (fun p : ℝ × X × X => measureHeatResidualSum μ E p.1 p.2.1 p.2.2)
      (heatPositiveTimeStrip δ T) := by
  apply continuousOn_tsum hcont
    ((summable_geometric_of_lt_one (by positivity) hsmall).mul_left (C / Real.sqrt δ / δ))
  intro n p hp
  have ht : 0 < p.1 := hδ.trans_le hp.1
  have hn := (envelope_measureHeatLeftSignedResidual μ hC hE n).sup_bound
    p.1 ht hp.2 p.2.1 p.2.2
  calc
    _ ≤ heatResidualProfile C n p.1 / p.1 := hn
    _ ≤ ((C / Real.sqrt p.1) * (2 * Real.pi * C * Real.sqrt T) ^ n) / p.1 :=
      div_le_div_of_nonneg_right (heatResidualProfile_frozen_le hC hp.2 n) ht.le
    _ = ((C / Real.sqrt p.1) / p.1) * (2 * Real.pi * C * Real.sqrt T) ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [heatResidualProfile, pow_zero, mul_one] using
        heatResidualProfile_div_le hC hδ hp.1) (by positivity)

theorem continuousOn_measureHeatCorrectedKernel
    {K E : ℝ → X → X → ℂ} {B C T δ : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (hsmall : 2 * Real.pi * C * Real.sqrt T < 1)
    (hKc : ContinuousOn (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)
      (heatPositiveTimeStrip δ T))
    (hcont : ∀ n, ContinuousOn
      (fun p : ℝ × X × X => measureHeatParametrixTerm μ K E n p.1 p.2.1 p.2.2)
      (heatPositiveTimeStrip δ T)) :
    ContinuousOn (fun p : ℝ × X × X => measureHeatCorrectedKernel μ K E p.1 p.2.1 p.2.2)
      (heatPositiveTimeStrip δ T) := by
  apply hKc.sub
  apply continuousOn_tsum hcont
    ((summable_geometric_of_lt_one (by positivity) hsmall).mul_left (4 * B * C / Real.sqrt δ))
  intro n p hp
  have ht : 0 < p.1 := hδ.trans_le hp.1
  calc
    _ ≤ (4 * B * C / Real.sqrt p.1) * (2 * Real.pi * C * Real.sqrt p.1) ^ n :=
      norm_measureHeatParametrixTerm_le μ hB hC hK hE ht hp.2 n p.2.1 p.2.2
    _ ≤ _ := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hδ)
          (Real.sqrt_le_sqrt hp.1)
      · gcongr
        exact hp.2
      · positivity
      · positivity

end ArithCoh.Archimedean
