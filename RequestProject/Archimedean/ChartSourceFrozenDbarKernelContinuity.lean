module

public import RequestProject.Archimedean.ChartSourceFrozenDbarColumn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Literal source-frozen dbar kernel, with its genuine compact supports.
Continuity is proved from the explicit derivative formula on the source
support and from local vanishing outside it. No total regularity of A or H
away from the original chart is assumed. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

def chartSourceFrozenDbarKernel (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ))
    (t : ℝ) (x y : ℂ) : ℂ :=
  chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y) x

theorem chartSourceFrozenDbarKernel_target_zero
    (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ)
    (hx : x ∉ tsupport θ) : chartSourceFrozenDbarKernel A H θ χ t x y = 0 := by
  change chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y) x = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hx (chartSourceFrozenHeatColumn_dbar_support A H θ χ t y h)

theorem chartSourceFrozenDbarKernel_source_zero
    (A H : ℂ → ℝ) (hApos : ∀ y ∈ Ω, 0 < A y) (hHpos : ∀ y ∈ Ω, 0 < H y)
    (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ)
    (hy : y ∉ tsupport χ) : chartSourceFrozenDbarKernel A H θ χ t x y = 0 := by
  rw [chartSourceFrozenDbarKernel,
    chartSourceFrozenHeatColumn_dbar_apply A H hApos hHpos θ χ,
    image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]

theorem continuous_chartSourceFrozenDbarKernel_slice
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω)
    (hApos : ∀ y ∈ Ω, 0 < A y) (hHpos : ∀ y ∈ Ω, 0 < H y)
    (θ χ : 𝓓(Ω, ℂ)) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℂ × ℂ => chartSourceFrozenDbarKernel A H θ χ t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hy : p.2 ∈ tsupport χ
  · have hAy : ContinuousAt (fun q : ℂ × ℂ => A q.2) p :=
      (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds (χ.tsupport_subset hy))).comp
        (f := fun q : ℂ × ℂ => q.2) (x := p) continuous_snd.continuousAt
    have hθ : ContinuousAt (fun q : ℂ × ℂ => θ q.1) p :=
      θ.contDiff.continuous.continuousAt.comp
        (f := fun q : ℂ × ℂ => q.1) (x := p) continuous_fst.continuousAt
    have hdθ : ContinuousAt (fun q : ℂ × ℂ => chartDbar Ω θ q.1) p :=
      (chartDbar Ω θ).contDiff.continuous.continuousAt.comp
        (f := fun q : ℂ × ℂ => q.1) (x := p) continuous_fst.continuousAt
    have hχ : ContinuousAt (fun q : ℂ × ℂ => χ q.2) p :=
      χ.contDiff.continuous.continuousAt.comp
        (f := fun q : ℂ × ℂ => q.2) (x := p) continuous_snd.continuousAt
    have hz : ContinuousAt (fun q : ℂ × ℂ => q.1 - q.2) p :=
      continuous_fst.continuousAt.sub continuous_snd.continuousAt
    have hrate : ContinuousAt (fun q : ℂ × ℂ => A q.2 / t) p :=
      hAy.div continuousAt_const ht.ne'
    have hrateC : ContinuousAt (fun q : ℂ × ℂ => ((A q.2 / t : ℝ) : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp hrate
    have hg : ContinuousAt (fun q : ℂ × ℂ =>
        chartFrozenHeatGaussian (A q.2) t (q.1 - q.2)) p :=
      (hAy.div (continuousAt_const.mul continuousAt_const)
        (mul_ne_zero Real.pi_ne_zero ht.ne')).mul (hrate.neg.mul (hz.norm.pow 2)).rexp
    have hgC := Complex.continuous_ofReal.continuousAt.comp hg
    have hc := (hχ.mul (hdθ.sub ((hrateC.mul hz).mul hθ))).mul hgC
    convert hc using 1
    funext q
    exact chartSourceFrozenHeatColumn_dbar_apply A H hApos hHpos θ χ t q.1 q.2
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    have he : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ∉ tsupport χ :=
      continuous_snd.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)
    filter_upwards [he] with q hq
    exact chartSourceFrozenDbarKernel_source_zero A H hApos hHpos θ χ t q.1 q.2 hq

end ArithCoh.Archimedean
