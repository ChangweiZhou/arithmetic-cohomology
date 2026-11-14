module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectMeasurable
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectForcingBound

/-! A measurable totalization of the actual received defect with a genuine
smooth source cutoff. It is zero outside its proved positive-time window.
Inside every admissible time convolution the clipping disappears exactly. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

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
  (β : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))

local instance receivedLocalDefectMeasurableIndex : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H
local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Kdef" => complexFibreReceivedLocalDefectKernel 𝔛 P A H j ψ

def complexFibreReceivedLocalDefectClippedKernel
    (s : ℝ) (x : P.frames × ℂ) (y : ℂ) : ℂ := by
  classical
  exact if s ∈ Ioc 0 τlocal then Kdef s x y * (β y : ℂ) else 0

theorem complexFibreReceivedLocalDefectClippedKernel_eq
    {s : ℝ} (hs : s ∈ Ioc 0 τlocal) (x : P.frames × ℂ) (y : ℂ) :
    complexFibreReceivedLocalDefectClippedKernel 𝔛 P A H j ψ hψ LD β s x y =
      Kdef s x y * (β y : ℂ) := by
  simp only [complexFibreReceivedLocalDefectClippedKernel, if_pos hs]

theorem measurable_complexFibreReceivedLocalDefectClippedKernel_entry (i : P.frames) :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      complexFibreReceivedLocalDefectClippedKernel 𝔛 P A H j ψ hψ LD β
        p.1 (i, p.2.1) p.2.2) := by
  classical
  have hβ : Continuous (fun p : ℝ × ℂ × ℂ => (β p.2.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (β.contDiff.continuous.comp continuous_snd.snd)
  have hc : ContinuousOn (fun p : ℝ × ℂ × ℂ => Kdef p.1 (i, p.2.1) p.2.2 * (β p.2.2 : ℂ))
      {p | p.1 ∈ Ioc 0 τlocal} :=
    (continuousOn_complexFibreReceivedLocalDefectKernel_entry 𝔛 P A H j ψ hψ LD i).mul
      hβ.continuousOn
  have hm := hc.measurable_piecewise (continuous_const (y := (0 : ℂ))).continuousOn
    (measurableSet_Ioc.preimage measurable_fst)
  simpa only [complexFibreReceivedLocalDefectClippedKernel, Set.piecewise, Set.mem_setOf_eq] using hm

theorem measurable_complexFibreReceivedLocalDefectClippedKernel :
    Measurable (fun p : ℝ × (P.frames × ℂ) × ℂ =>
      complexFibreReceivedLocalDefectClippedKernel 𝔛 P A H j ψ hψ LD β p.1 p.2.1 p.2.2) := by
  have hm : Measurable (fun q : P.frames × (ℝ × ℂ × ℂ) =>
      complexFibreReceivedLocalDefectClippedKernel 𝔛 P A H j ψ hψ LD β
        q.2.1 (q.1, q.2.2.1) q.2.2.2) :=
    measurable_from_prod_countable_right
      (measurable_complexFibreReceivedLocalDefectClippedKernel_entry 𝔛 P A H j ψ hψ LD β)
  have hmap : Measurable (fun p : ℝ × (P.frames × ℂ) × ℂ =>
      (p.2.1.1, (p.1, p.2.1.2, p.2.2))) :=
    measurable_snd.fst.fst.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))
  exact hm.comp hmap

end ArithCoh.Archimedean.AtlasPort.UHG.L