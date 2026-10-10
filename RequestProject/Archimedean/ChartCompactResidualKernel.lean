module

public import RequestProject.Archimedean.ChartCompactCutoffResidual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Joint positive-time continuity and global measurability of the literal
compact residual kernel. Off the genuine compact chart supports the actual
kernel vanishes; no extension of the chart metrics is assumed measurable. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

@[local fun_prop] private theorem compactResidual_continuousAt_ofReal (r : ℝ) :
    ContinuousAt Complex.ofReal r := Complex.continuous_ofReal.continuousAt

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ : 𝓓(Ω, ℂ))

theorem continuousAt_chartCompactResidualKernel_of_mem {p : ℝ × ℂ × ℂ}
    (ht : 0 < p.1) (hx : p.2.1 ∈ Ω) (hy : p.2.2 ∈ Ω) :
    ContinuousAt (fun q : ℝ × ℂ × ℂ =>
      chartCompactResidualKernel A H hA hH hApos hHpos θ χ q.1 q.2.1 q.2.2) p := by
  have hAx : ContinuousAt (fun q : ℝ × ℂ × ℂ => A q.2.1) p :=
    (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hAy : ContinuousAt (fun q : ℝ × ℂ × ℂ => A q.2.2) p :=
    (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds hy)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
  have hD : ContinuousAt (fun q : ℝ × ℂ × ℂ => chartHeatLogMetricDerivative H q.2.1) p :=
    (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hx)) (hHpos _ hx).ne').continuousAt.comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hL : ContinuousAt (fun q : ℝ × ℂ × ℂ =>
      chartWeightedLaplacianCoefficient A H θ q.2.1) p :=
    (chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω θ)).contDiff.continuous.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hpθ : ContinuousAt (fun q : ℝ × ℂ × ℂ => chartLocalDpartial θ q.2.1) p :=
    (chartDpartial Ω θ).contDiff.continuous.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hbθ : ContinuousAt (fun q : ℝ × ℂ × ℂ => localDbar θ q.2.1) p :=
    (chartDbar Ω θ).contDiff.continuous.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hcθ : ContinuousAt (fun q : ℝ × ℂ × ℂ => θ q.2.1) p :=
    θ.contDiff.continuous.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hcχ : ContinuousAt (fun q : ℝ × ℂ × ℂ => χ q.2.2) p :=
    χ.contDiff.continuous.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
  have htn : p.1 ≠ 0 := ht.ne'
  have hAn : A p.2.1 ≠ 0 := (hApos _ hx).ne'
  have htcn : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htn
  have hAcn : (A p.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAn
  have htc2n : (p.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 htcn
  have htime : ContinuousAt (fun q : ℝ × ℂ × ℂ => q.1) p := continuousAt_fst
  have hz : ContinuousAt (fun q : ℝ × ℂ × ℂ => q.2.1 - q.2.2) p :=
    continuous_snd.fst.continuousAt.sub continuous_snd.snd.continuousAt
  have hrate := hAy.div htime htn
  have hG : ContinuousAt (fun q : ℝ × ℂ × ℂ =>
      chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2)) p :=
    (hAy.div (continuousAt_const.mul htime) (mul_ne_zero Real.pi_ne_zero htn)).mul
      (hrate.neg.mul (hz.norm.pow 2)).rexp
  have hAcx : ContinuousAt (fun q : ℝ × ℂ × ℂ => (A q.2.1 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (f := fun q : ℝ × ℂ × ℂ => A q.2.1) (x := p) hAx
  have hAcy : ContinuousAt (fun q : ℝ × ℂ × ℂ => (A q.2.2 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (f := fun q : ℝ × ℂ × ℂ => A q.2.2) (x := p) hAy
  have htc : ContinuousAt (fun q : ℝ × ℂ × ℂ => (q.1 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (f := fun q : ℝ × ℂ × ℂ => q.1) (x := p) htime
  have hGc : ContinuousAt (fun q : ℝ × ℂ × ℂ =>
      (chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2)) (x := p) hG
  have hrc : ContinuousAt (fun q : ℝ × ℂ × ℂ => ((A q.2.2 / q.1 : ℝ) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (f := fun q : ℝ × ℂ × ℂ => A q.2.2 / q.1) (x := p) hrate
  have hn2c : ContinuousAt (fun q : ℝ × ℂ × ℂ => ((‖q.2.1 - q.2.2‖ ^ 2 : ℝ) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => ‖q.2.1 - q.2.2‖ ^ 2) (x := p) (hz.norm.pow 2)
  let F : ℝ × ℂ × ℂ → ℂ := fun q =>
    χ q.2.2 *
      (θ q.2.1 * ((chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2) : ℂ) / (A q.2.1 : ℂ) *
        (((A q.2.1 : ℂ) - (A q.2.2 : ℂ)) *
          (-(q.1 : ℂ)⁻¹ + (A q.2.2 : ℂ) * (‖q.2.1 - q.2.2‖ ^ 2 : ℝ) / (q.1 : ℂ) ^ 2) +
          ((A q.2.2 / q.1 : ℝ) : ℂ) * chartHeatLogMetricDerivative H q.2.1 * (q.2.1 - q.2.2))) +
        (chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2) : ℂ) *
          chartWeightedLaplacianCoefficient A H θ q.2.1 +
        (A q.2.1 : ℂ)⁻¹ * ((A q.2.2 / q.1 : ℝ) : ℂ) *
          (chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2) : ℂ) *
          (chartLocalDpartial θ q.2.1 * (q.2.1 - q.2.2) +
            star (q.2.1 - q.2.2) * localDbar θ q.2.1))
  have hF : ContinuousAt F p := by
    dsimp [F]
    exact hcχ.mul (((hcθ.mul ((hGc.div hAcx hAcn).mul
      (((hAcx.sub hAcy).mul ((htc.inv₀ htcn).neg.add
        ((hAcy.mul hn2c).div (htc.pow 2) htc2n))).add ((hrc.mul hD).mul hz)))).add
      (hGc.mul hL)).add ((((hAcx.inv₀ hAcn).mul hrc).mul hGc).mul
        ((hpθ.mul hz).add (hz.star.mul hbθ))))
  apply hF.congr_of_eventuallyEq
  have het : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, 0 < q.1 :=
    continuousAt_fst (isOpen_Ioi.mem_nhds ht)
  have hex : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.1 ∈ Ω :=
    continuous_snd.fst.continuousAt (Ω.isOpen.mem_nhds hx)
  have hey : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.2 ∈ Ω :=
    continuous_snd.snd.continuousAt (Ω.isOpen.mem_nhds hy)
  filter_upwards [het, hex, hey] with q hqt hqx hqy
  rw [chartCompactResidualKernel_pos A H hA hH hApos hHpos θ χ hqt,
    chartCutoffFrozenHeatResidual_density_product A H θ hqt q.2.1 q.2.2
      (hApos _ hqx) (hHpos _ hqx) (hApos _ hqy) (hHpos _ hqy)
      (hH.contDiffAt (Ω.isOpen.mem_nhds hqx)),
    chartCutoffFrozenHeatResidual_one_density_polynomial A H hqt q.2.1 q.2.2
      (hApos _ hqx) (hHpos _ hqx) (hApos _ hqy) (hHpos _ hqy)
      (hH.contDiffAt (Ω.isOpen.mem_nhds hqx))]

theorem continuousOn_chartCompactResidualKernel :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      chartCompactResidualKernel A H hA hH hApos hHpos θ χ p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) := by
  intro p hp
  by_cases hx : p.2.1 ∈ tsupport θ
  · by_cases hy : p.2.2 ∈ tsupport χ
    · exact (continuousAt_chartCompactResidualKernel_of_mem A H hA hH hApos hHpos θ χ
        hp.1 (θ.tsupport_subset hx) (χ.tsupport_subset hy)).continuousWithinAt
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      have he : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.2 ∉ tsupport χ :=
        continuous_snd.snd.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)
      filter_upwards [he] with q hq
      exact chartCompactResidualKernel_source_zero A H hA hH hApos hHpos θ χ q.1 q.2.1 hq
  · apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    have he : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.1 ∉ tsupport θ :=
      continuous_snd.fst.continuousAt ((isClosed_tsupport θ).isOpen_compl.mem_nhds hx)
    filter_upwards [he] with q hq
    exact chartCompactResidualKernel_target_zero A H hA hH hApos hHpos θ χ q.1 hq q.2.2

theorem measurable_chartCompactResidualKernel :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      chartCompactResidualKernel A H hA hH hApos hHpos θ χ p.1 p.2.1 p.2.2) := by
  have hz : ContinuousOn (fun _ : ℝ × ℂ × ℂ => (0 : ℂ)) (Ioi 0 ×ˢ univ)ᶜ :=
    continuous_const.continuousOn
  have hm := (continuousOn_chartCompactResidualKernel A H hA hH hApos hHpos θ χ).measurable_piecewise
    hz (measurableSet_Ioi.prod MeasurableSet.univ)
  convert hm using 1
  funext p
  by_cases ht : 0 < p.1
  · simp only [Set.piecewise, mem_prod, mem_Ioi, mem_univ, and_true, if_pos ht]
  · simp only [Set.piecewise, mem_prod, mem_Ioi, mem_univ, and_true, if_neg ht,
      chartCompactResidualKernel]

end ArithCoh.Archimedean
