module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalCorrectedColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.ContinuousReceivingSelf
public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalCorrectedRegularity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreReceivedLocalCorrectedColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectForcingBound

/-! Positive-time regularity and the exact same-chart coefficient of the
received local corrected kernel. The literal receiving support and one
coordinate partition weight are retained for the diagonal comparison. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
private theorem localCorrected_strip_fixed
    (K₀ : ℝ → ℂ → ℂ → ℂ) {T t : ℝ} (hK : HeatKernelStripContinuous K₀ T)
    (ht : 0 < t) (htT : t ≤ T) : Continuous (fun p : ℂ × ℂ => K₀ t p.1 p.2) :=
  (hK t ht).comp_continuous (f := fun p : ℂ × ℂ => (t,p.1,p.2))
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) (fun _ => ⟨le_rfl,htT⟩)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local notation "Klocal" => measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel (A.weight j.val) ψ)
  (chartHeatLocalizedFullResidual (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ)
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "ζ" => complexFibrePartitionLargerTargetCutoff 𝔛 P j
local notation "Kr" => complexFibreReceivedLocalCorrectedKernel 𝔛 P A H j ψ

theorem complexFibreReceivedLocalCorrectedKernel_entry_stripContinuous (i : P.frames) :
    HeatKernelStripContinuous (fun t x y => Kr t (i,x) y) τl := by
  intro δ hδ
  exact continuousOn_complexFibreContinuousReceivingCoefficient_timeFamily 𝔛 P i j ζ
    Klocal (Icc δ τl)
    (chartHeatLocalCorrectedKernel_stripContinuous (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD δ hδ)

theorem continuous_complexFibreReceivedLocalCorrectedKernel_entry (i : P.frames)
    {t : ℝ} (ht : 0 < t) (htl : t ≤ τl) :
    Continuous (fun p : ℂ × ℂ => Kr t (i,p.1) p.2) :=
  localCorrected_strip_fixed (fun r x y => Kr r (i,x) y)
    (complexFibreReceivedLocalCorrectedKernel_entry_stripContinuous 𝔛 P A H j ψ hψ LD i) ht htl

end ArithCoh.Archimedean.AtlasPort.UHG.L