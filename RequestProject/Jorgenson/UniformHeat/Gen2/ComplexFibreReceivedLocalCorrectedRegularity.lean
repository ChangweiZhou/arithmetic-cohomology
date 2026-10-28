module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalCorrectedColumns
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectContinuity
public import RequestProject.Archimedean.ComplexFibreContinuousReceivingSelf
public import RequestProject.Archimedean.ComplexFibreReceivedLocalCorrectedRegularity
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedColumns
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalCorrectedColumns
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectForcingBound

/-! Positive-time regularity and the exact same-chart coefficient of the
received local corrected kernel. The literal receiving support and one
coordinate partition weight are retained for the diagonal comparison. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

private theorem localCorrected_strip_fixed
    (K₀ : ℝ → ℂ → ℂ → ℂ) {T t : ℝ} (hK : HeatKernelStripContinuous K₀ T)
    (ht : 0 < t) (htT : t ≤ T) : Continuous (fun p : ℂ × ℂ => K₀ t p.1 p.2) :=
  (hK t ht).comp_continuous (f := fun p : ℂ × ℂ => (t,p.1,p.2))
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) (fun _ => ⟨le_rfl,htT⟩)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalCorrectedRegularityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local notation "Klocal" => measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel (A.weight j.val) ψ)
  (chartHeatLocalizedFullResidual (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ)
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "ζ" => complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j
local notation "Kr" => complexFibreReceivedLocalCorrectedKernel C σ hSmooth L P A H j ψ

theorem complexFibreReceivedLocalCorrectedKernel_entry_stripContinuous (i : P.frames) :
    HeatKernelStripContinuous (fun t x y => Kr t (i,x) y) τl := by
  intro δ hδ
  exact continuousOn_complexFibreContinuousReceivingCoefficient_timeFamily C σ hSmooth L P i j ζ
    Klocal (Icc δ τl)
    (chartHeatLocalCorrectedKernel_stripContinuous (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD δ hδ)

theorem continuous_complexFibreReceivedLocalCorrectedKernel_entry (i : P.frames)
    {t : ℝ} (ht : 0 < t) (htl : t ≤ τl) :
    Continuous (fun p : ℂ × ℂ => Kr t (i,p.1) p.2) :=
  localCorrected_strip_fixed (fun r x y => Kr r (i,x) y)
    (complexFibreReceivedLocalCorrectedKernel_entry_stripContinuous C σ hSmooth L P A H j ψ hψ LD i) ht htl

end ArithCoh.Archimedean.UHG.L