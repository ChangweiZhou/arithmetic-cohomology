module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartKernelTransport

/-! Joint continuity of literal transported compact columns. Only genuine
overlap continuity is used; total chart maps need not be measurable. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

theorem continuousOn_complexFibreChartKernelTransport (i j : P.frames)
    (D : Set ℝ) (hD : IsOpen D) (F : ℝ → ℂ → ℂ → ℂ)
    (hF : ContinuousOn (fun p : ℝ × ℂ × ℂ => F p.1 p.2.1 p.2.2) (D ×ˢ univ))
    (hFs : ∀ t x, x ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) →
      ∀ y, F t x y = 0) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreChartKernelTransport 𝔛 P i j F p.1 p.2.1 p.2.2)
      (D ×ˢ univ) := by
  intro p hp
  let φi := complexFibreLineFrameChart 𝔛 i.val
  let φj := complexFibreLineFrameChart 𝔛 j.val
  let T := φi.symm.trans φj
  let S := complexFibreCutoffOverlapCompact 𝔛 P i j
  have hSc : IsCompact S := complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j
  by_cases hx : p.2.1 ∈ S
  · have ho : p.2.1 ∈ T.source :=
      complexFibreCutoffOverlapCompact_subset_overlap 𝔛 P i j hx
    have hTc : ContinuousAt (fun q : ℝ × ℂ × ℂ => T q.2.1) p :=
      (T.continuousOn.continuousAt (T.open_source.mem_nhds ho)).comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
    have hgc : ContinuousAt (fun q : ℝ × ℂ × ℂ =>
        complexFibreLineFrameCoefficient 𝔛 i.val j.val q.2.1) p :=
      (((complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i.val j.val).continuousOn).continuousAt
        (T.open_source.mem_nhds ho)).comp
          (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
    have hwc : ContinuousAt (fun q : ℝ × ℂ × ℂ => P.weight i (φi.symm q.2.1)) p :=
      ((P.smooth i i.val).continuousOn.continuousAt (φi.open_target.mem_nhds ho.1)).comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
    have hw : ContinuousAt (fun q : ℝ × ℂ × ℂ => (P.weight i (φi.symm q.2.1) : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp
        (f := fun q : ℝ × ℂ × ℂ => P.weight i (φi.symm q.2.1)) (x := p) hwc
    have hFc : ContinuousAt (fun r : ℝ × ℂ × ℂ => F r.1 r.2.1 r.2.2)
        (p.1, T p.2.1, p.2.2) :=
      hF.continuousAt ((hD.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)
    have hk : ContinuousAt (fun q : ℝ × ℂ × ℂ => F q.1 (T q.2.1) q.2.2) p :=
      hFc.comp (f := fun q : ℝ × ℂ × ℂ => (q.1, T q.2.1, q.2.2)) (x := p)
        (continuousAt_fst.prodMk (hTc.prodMk continuous_snd.snd.continuousAt))
    apply ContinuousAt.continuousWithinAt
    apply ((hw.mul hgc).mul hk).congr_of_eventuallyEq
    have he : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.1 ∈ T.source :=
      continuous_snd.fst.continuousAt (T.open_source.mem_nhds ho)
    filter_upwards [he] with q hq
    exact complexFibreChartKernelTransport_apply 𝔛 P i j F q.1 q.2.1 q.2.2 hq
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    have he : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.1 ∉ S :=
      continuous_snd.fst.continuousAt (hSc.isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [he] with q hq
    exact complexFibreChartKernelTransport_target_zero 𝔛 P i j F q.1 q.2.2
      (fun z hz => hFs q.1 z hz q.2.2) hq

end ArithCoh.Archimedean.AtlasPort