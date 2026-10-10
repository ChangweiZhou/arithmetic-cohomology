module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectForcingBound
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventContinuity

/-! Joint continuity and measurable positive-time restrictions of the actual
received local defect kernel. Receiving target support is fixed by the
genuine compact overlap; source support is the actual local cutoff support.
No point evaluation on an L2 class or operator/kernel identity is used. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalDefectContinuityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

theorem continuousOn_complexFibreContinuousReceivingCoefficient_timeFamily
    (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (F : ℝ → ℂ → ℂ → ℂ) (I : Set ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℂ × ℂ => F p.1 p.2.1 p.2.2)
      {p | p.1 ∈ I}) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j ζ
        (fun z => F p.1 z p.2.2) p.2.1) {p | p.1 ∈ I} := by
  have hm : Continuous (complexFibreReceivingMultiplier C σ hSmooth L P i j ζ) := by
    have hc := continuous_complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j ζ
      (fun _ => (1 : ℂ)) continuous_const
    change Continuous (fun x => complexFibreReceivingMultiplier C σ hSmooth L P i j ζ x * 1) at hc
    simpa only [mul_one] using hc
  intro p hp
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let S := complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ
  have hS : IsCompact S := complexFibreReceivingOverlapCompact_isCompact C σ hSmooth L P i j ζ
  by_cases hx : p.2.1 ∈ S
  · have ho : p.2.1 ∈ T.source :=
      complexFibreReceivingOverlapCompact_subset_overlap C σ hSmooth L P i j ζ hx
    have hT : ContinuousAt (fun q : ℝ × ℂ × ℂ => T q.2.1) p :=
      (T.continuousOn.continuousAt (T.open_source.mem_nhds ho)).comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
    have hmap : ContinuousAt (fun q : ℝ × ℂ × ℂ => (q.1, T q.2.1, q.2.2)) p :=
      continuousAt_fst.prodMk (hT.prodMk continuous_snd.snd.continuousAt)
    have hk : ContinuousWithinAt (fun q : ℝ × ℂ × ℂ => F q.1 (T q.2.1) q.2.2)
        {q | q.1 ∈ I} p :=
      (hF (p.1, T p.2.1, p.2.2) hp).comp
        (f := fun q : ℝ × ℂ × ℂ => (q.1, T q.2.1, q.2.2)) (x := p)
        hmap.continuousWithinAt (fun _ hq => hq)
    exact ((hm.comp continuous_snd.fst).continuousAt.continuousWithinAt).mul hk
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    have he : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.1 ∉ S :=
      continuous_snd.fst.continuousAt (hS.isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [he] with q hq
    exact complexFibreContinuousReceivingCoefficient_zero_off C σ hSmooth L P i j ζ
      (fun z => F q.1 z q.2.2) hq

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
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
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ δ hδ)
  exact continuousOn_complexFibreContinuousReceivingCoefficient_timeFamily
    C σ hSmooth L P i j ζ F (Icc δ τlocal) hF

theorem continuousOn_complexFibreReceivedLocalDefectKernel_entry (i : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ => Kdef p.1 (i, p.2.1) p.2.2)
      {p | p.1 ∈ Ioc 0 τlocal} := by
  intro p hp
  have hc := complexFibreReceivedLocalDefectKernel_entry_stripContinuous
    C σ hSmooth L P A H j ψ hψ i (p.1 / 2) (half_pos hp.1) p
      ⟨(half_lt_self hp.1).le, hp.2⟩
  apply hc.mono_of_mem_nhdsWithin
  have hlo : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, p.1 / 2 < q.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (half_lt_self hp.1))
  filter_upwards [nhdsWithin_le_nhds hlo, self_mem_nhdsWithin] with q hq hqI
  exact ⟨hq.le, hqI.2⟩

theorem complexFibreReceivedLocalDefectKernel_entry_aestronglyMeasurable (i : P.frames)
    (μ : Measure (ℝ × ℂ × ℂ)) :
    AEStronglyMeasurable (fun p : ℝ × ℂ × ℂ => Kdef p.1 (i, p.2.1) p.2.2)
      (μ.restrict {p | p.1 ∈ Ioc 0 τlocal}) :=
  (continuousOn_complexFibreReceivedLocalDefectKernel_entry C σ hSmooth L P A H j ψ hψ i).aestronglyMeasurable (measurableSet_Ioc.preimage measurable_fst)

theorem complexFibreReceivedLocalDefectKernel_target_zero (i : P.frames)
    (t : ℝ) (y : ℂ) {x : ℂ}
    (hx : x ∉ complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ) :
    Kdef t (i, x) y = 0 :=
  complexFibreContinuousReceivingCoefficient_zero_off C σ hSmooth L P i j ζ
    (fun z => F t z y) hx

theorem complexFibreReceivedLocalDefectKernel_source_zero
    (t : ℝ) (x : P.frames × ℂ) {y : ℂ} (hy : y ∉ tsupport ψ) :
    Kdef t x y = 0 := by
  have hF : (fun z => F t z y) = 0 := by
    funext z
    change F t z y = 0
    rw [chartHeatLocalVolterraMultiplierDefect,
      chartHeatLocalResidualSeries_source_zero (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t hy z,
      mul_zero]
  change complexFibreContinuousReceivingCoefficient C σ hSmooth L P x.1 j ζ
    (fun z => F t z y) x.2 = 0
  rw [hF]
  simp only [complexFibreContinuousReceivingCoefficient, Pi.zero_apply, mul_zero]

end ArithCoh.Archimedean
