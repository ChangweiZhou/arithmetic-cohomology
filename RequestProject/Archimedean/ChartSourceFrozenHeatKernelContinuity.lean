module

public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Joint continuity and measurability of the actual source-frozen cutoff
Gaussian. Compact source support localizes the genuine smooth metric, so
no measurable total extension of that metric is required. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω)
  (ψ χ : 𝓓(Ω, ℝ))

include hA in
theorem continuousOn_chartSourceFrozenHeatKernel :
    ContinuousOn (fun p : ℝ × ℂ × ℂ => chartSourceFrozenHeatKernel A ψ χ p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) := by
  intro p hp
  by_cases hy : p.2.2 ∈ tsupport χ
  · have hAy : ContinuousAt (fun q : ℝ × ℂ × ℂ => A q.2.2) p :=
      (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds (χ.tsupport_subset hy))).comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
    have hψ : ContinuousAt (fun q : ℝ × ℂ × ℂ => ψ q.2.1) p :=
      ψ.contDiff.continuous.continuousAt.comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
    have hχ : ContinuousAt (fun q : ℝ × ℂ × ℂ => χ q.2.2) p :=
      χ.contDiff.continuous.continuousAt.comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
    have ht : 0 < p.1 := hp.1
    apply ContinuousAt.continuousWithinAt
    have htime : ContinuousAt (fun q : ℝ × ℂ × ℂ => q.1) p := continuousAt_fst
    have hz : ContinuousAt (fun q : ℝ × ℂ × ℂ => q.2.1 - q.2.2) p :=
      continuous_snd.fst.continuousAt.sub continuous_snd.snd.continuousAt
    have hrate := hAy.div htime ht.ne'
    exact (hψ.mul hχ).mul
      ((hAy.div (continuousAt_const.mul htime) (mul_ne_zero Real.pi_ne_zero ht.ne')).mul
        (hrate.neg.mul (hz.norm.pow 2)).rexp)
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    have he : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.2 ∉ tsupport χ :=
      continuous_snd.snd.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)
    filter_upwards [he] with q hq
    exact chartSourceFrozenHeatKernel_source_zero A ψ χ q.1 q.2.1 hq

include hA in
theorem measurable_chartSourceFrozenHeatKernel_posExtension :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      if 0 < p.1 then (chartSourceFrozenHeatKernel A ψ χ p.1 p.2.1 p.2.2 : ℂ) else 0) := by
  have hc : ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      (chartSourceFrozenHeatKernel A ψ χ p.1 p.2.1 p.2.2 : ℂ)) (Ioi 0 ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_chartSourceFrozenHeatKernel A hA ψ χ)
  have hz : ContinuousOn (fun _ : ℝ × ℂ × ℂ => (0 : ℂ)) (Ioi 0 ×ˢ univ)ᶜ :=
    continuous_const.continuousOn
  have hm := hc.measurable_piecewise hz (measurableSet_Ioi.prod MeasurableSet.univ)
  convert hm using 1
  funext p
  by_cases ht : 0 < p.1
  · simp only [Set.piecewise, mem_prod, mem_Ioi, mem_univ, and_true, if_pos ht]
  · simp only [Set.piecewise, mem_prod, mem_Ioi, mem_univ, and_true, if_neg ht]

end ArithCoh.Archimedean
