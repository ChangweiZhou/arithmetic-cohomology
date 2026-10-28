module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Archimedean.HeatHalfPowerTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenReceivedArrayDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator

/-! Joint absolute integrability of the actual original Dolbeault derivative
in the Q0 * (R Φ u) for every chart-array input time triangle. Graph measurability is obtained from the
genuine Q0 input. The derivative is dominated by the sum of the one-endpoint
half-power profile and the proved Beta triangle. Fubini then supplies the
time-integrable derivative row integral. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

local instance receivedArrayDerivativeTriangleGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance receivedArrayDerivativeTriangleGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance receivedArrayDerivativeTriangleInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance receivedArrayDerivativeTriangleOutputReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreFrozenReceivedArrayResolvent_derivative_triangle_aestronglyMeasurable
    {T : ℝ} (hTτ : T ≤ τ) (u : P.frames → ChartL2) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D
        (complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H
          (p.1 - p.2) (R (Φ p.2 u))) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let g : ℝ × ℝ → G := fun p =>
    if p.2 < p.1 then
      complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H
        (p.1 - p.2) (R (Φ p.2 u)) else 0
  have hQm := positiveStrongAction_triangle_aestronglyMeasurable Q₀
    (fun v _ hv => complexFibreFrozenHeatParametrix_continuousAt 𝔛 P A H v hv)
    (fun s => R (Φ s u)) μ μ
    (complexFibreFrozenReceivedArrayResolvent_aestronglyMeasurable 𝔛 P A H ED u T hTτ)
  have hJm : AEStronglyMeasurable (fun p => J (g p)) (μ.prod μ) := by
    apply hQm.congr
    exact Eventually.of_forall fun p => by
      by_cases hp : p.2 < p.1
      · simpa only [g, if_pos hp] using
          (complexFibreFrozenHeatParametrixOriginalGraph_input 𝔛 P A H
            (sub_pos.mpr hp) (R (Φ p.2 u))).symm
      · simp only [g, if_neg hp, map_zero]
  have hgm : AEStronglyMeasurable g (μ.prod μ) :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input
      𝔛 P A H (μ.prod μ) g).mpr hJm
  have hDm := (D).continuous.comp_aestronglyMeasurable hgm
  apply hDm.congr
  exact Eventually.of_forall fun p => by
    by_cases hp : p.2 < p.1
    · simp only [g, if_pos hp]
    · simp only [g, if_neg hp, map_zero]

theorem complexFibreFrozenReceivedArrayResolvent_derivative_triangle_integrable
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : P.frames → ChartL2) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D
        (complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H
          (p.1 - p.2) (R (Φ p.2 u))) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨B, hB, hb⟩ :=
    exists_complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_derivative_bound 𝔛 P A H ED
  let N := B * complexFibreFrozenReceivedArrayForcingBound 𝔛 P A H ED * ‖u‖
  have hN : 0 ≤ N := mul_nonneg
    (mul_nonneg hB.le (complexFibreFrozenReceivedArrayForcingBound_nonneg 𝔛 P A H ED))
    (norm_nonneg u)
  have hm : Integrable (fun p : ℝ × ℝ =>
      (Real.sqrt p.2)⁻¹ + heatHalfPowerTriangle p) (μ.prod μ) :=
    ((integrableOn_chartHeatTime_inv_sqrt hT).comp_snd μ).add
      (integrable_heatHalfPowerTriangle T)
  apply (hm.const_mul N).mono'
    (complexFibreFrozenReceivedArrayResolvent_derivative_triangle_aestronglyMeasurable 𝔛 P A H ED hTτ u)
  have hr : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hs : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hr, hs] with p hpr hps
  by_cases hp : p.2 < p.1
  · simp only [if_pos hp]
    calc
      _ ≤ N * ((1 + (Real.sqrt (p.1 - p.2))⁻¹) * (Real.sqrt p.2)⁻¹) := by
        exact hb p.1 (hpr.2.le.trans hTτ) u p.2 ⟨hps.1, hp⟩
      _ = _ := by simp only [heatHalfPowerTriangle, if_pos hp]; ring
  · simp only [if_neg hp, norm_zero]
    exact mul_nonneg hN (add_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (heatHalfPowerTriangle_nonneg p))

theorem complexFibreFrozenReceivedArrayResolvent_derivative_convolution_integrableOn
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun r => ∫ s in Ioo 0 r, D
      (complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H
        (r - s) (R (Φ s u)))) (Ioo 0 T) :=
  heatTimeTriangle_integrable_rows
    (fun r s => D (complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H
      (r - s) (R (Φ s u)))) T
    (complexFibreFrozenReceivedArrayResolvent_derivative_triangle_integrable 𝔛 P A H ED hT hTτ u)

end ArithCoh.Archimedean.AtlasPort.UHG