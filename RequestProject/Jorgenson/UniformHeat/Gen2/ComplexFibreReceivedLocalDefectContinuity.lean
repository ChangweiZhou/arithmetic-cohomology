module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectForcingBound
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectForcingBound

/-! Joint continuity and measurable positive-time restrictions of the actual
received local defect kernel. Receiving target support is fixed by the
genuine compact overlap; source support is the actual local cutoff support.
No point evaluation on an L2 class or operator/kernel identity is used. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalDefectContinuityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "E" => chartHeatLocalizedFullResidual (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ
local notation "F" => chartHeatLocalVolterraMultiplierDefect (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ
local notation "ζ" => complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j
local notation "Kdef" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ

theorem complexFibreReceivedLocalDefectKernel_entry_stripContinuous (i : P.frames) :
    HeatKernelStripContinuous (fun t x y => Kdef t (i, x) y) τlocal := by
  intro δ hδ
  have hψc : Continuous (fun p : ℝ × ℂ × ℂ => (ψ p.2.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (ψ.contDiff.continuous.comp continuous_snd.fst)
  have hF : ContinuousOn (fun p : ℝ × ℂ × ℂ => F p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Icc δ τlocal} :=
    (continuous_const.sub (hψc.pow 2)).continuousOn.mul
      (chartHeatLocalResidualSeries_stripContinuous (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD δ hδ)
  exact continuousOn_complexFibreContinuousReceivingCoefficient_timeFamily
    C σ hSmooth L P i j ζ F (Icc δ τlocal) hF

theorem continuousOn_complexFibreReceivedLocalDefectKernel_entry (i : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ => Kdef p.1 (i, p.2.1) p.2.2)
      {p | p.1 ∈ Ioc 0 τlocal} := by
  intro p hp
  have hc := complexFibreReceivedLocalDefectKernel_entry_stripContinuous
    C σ hSmooth L P A H j ψ hψ LD i (p.1 / 2) (half_pos hp.1) p
      ⟨(half_lt_self hp.1).le, hp.2⟩
  apply hc.mono_of_mem_nhdsWithin
  have hlo : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, p.1 / 2 < q.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (half_lt_self hp.1))
  filter_upwards [nhdsWithin_le_nhds hlo, self_mem_nhdsWithin] with q hq hqI
  exact ⟨hq.le, hqI.2⟩

end ArithCoh.Archimedean.UHG.L