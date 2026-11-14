module

public import RequestProject.Archimedean.ChartHeatLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.ContinuousReceivingL2
public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectForcingBound
public import RequestProject.Archimedean.FiniteChartPlaneL2Assembly
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectForcingBound

/-! The literal counted received-defect kernel is represented by actual
counted L2 columns, and its original forcing operator is their genuine
Bochner integral. This fixes the receiving weight and line multiplier
before the later heat-convolution Fubini step. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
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

local instance receivedLocalDefectColumnsIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ₀" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "R" => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "F" => chartHeatLocalVolterraMultiplierDefect (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ
local notation "Fop" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fcol" => chartHeatLocalDefectColumn (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fk" => complexFibreReceivedLocalDefectKernel 𝔛 P A H j ψ

def complexFibreReceivedLocalDefectColumn (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    Lp ℂ 2 μ₀ := U (Co (R (Fcol t ht htτ y)))

theorem complexFibreReceivedLocalDefectColumn_coordinate_ae
    (i : P.frames) (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (Co (R (Fcol t ht htτ y)) i : ℂ → ℂ) =ᵐ[volume] fun x => Fk t (i,x) y := by
  have hc : Continuous (fun z => F t z y) :=
    (continuous_chartHeatLocalVolterraMultiplierDefect_fixedTime (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD ht htτ).comp
      (f := fun z : ℂ => (z,y)) (continuous_id.prodMk continuous_const)
  have hs : tsupport (fun z => F t z y) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hn
    exact (Function.mem_support.mp hz)
      (chartHeatLocalVolterraMultiplierDefect_target_zero (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t hn y)
  exact complexFibreLineL2FiniteCoordinates_receivingContinuous_ae 𝔛 P A H i j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j) (fun z => F t z y) hc
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs) (Fcol t ht htτ y)
    (chartHeatLocalDefectColumn_ae_eq (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD t ht htτ y)

theorem complexFibreReceivedLocalDefectColumn_ae_eq
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (complexFibreReceivedLocalDefectColumn 𝔛 P A H j ψ hψ LD t ht htτ y :
      P.frames × ℂ → ℂ) =ᵐ[μ₀] fun x => Fk t x y := by
  have hall : ∀ᵐ z : ℂ ∂volume, ∀ i : P.frames,
      Co (R (Fcol t ht htτ y)) i z = Fk t (i,z) y :=
    ae_all_iff.mpr (fun i => complexFibreReceivedLocalDefectColumn_coordinate_ae
      𝔛 P A H j ψ hψ LD i t ht htτ y)
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure P.frames)) (ν := (volume : Measure ℂ))).ae hall
  filter_upwards [finiteChartPlaneL2Assemble_ae P.frames (Co (R (Fcol t ht htτ y))),hp]
    with x hax hxx
  exact hax.trans (hxx x.1)

end ArithCoh.Archimedean.AtlasPort.UHG.L