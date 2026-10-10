module

public import RequestProject.Archimedean.ChartFrozenResidualPolynomial

/-! Joint positive-time continuity of the actual unit-cutoff residual on
its genuine chart. The formula comes from the checked weighted differential
operator, including its original source density. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

@[local fun_prop] private theorem unitResidual_continuousAt_ofReal (r : ℝ) :
    ContinuousAt Complex.ofReal r := Complex.continuous_ofReal.continuousAt

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)

include hA hH hApos hHpos in
theorem continuousAt_chartUnitResidual {p : ℝ × ℂ × ℂ}
    (ht : 0 < p.1) (hx : p.2.1 ∈ Ω) (hy : p.2.2 ∈ Ω) :
    ContinuousAt (fun q : ℝ × ℂ × ℂ =>
      chartCutoffFrozenHeatResidual A H (fun _ => 1) q.1 q.2.1 q.2.2) p := by
  have hAx : ContinuousAt (fun q : ℝ × ℂ × ℂ => A q.2.1) p :=
    (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have hAy : ContinuousAt (fun q : ℝ × ℂ × ℂ => A q.2.2) p :=
    (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds hy)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
  have hHy : ContinuousAt (fun q : ℝ × ℂ × ℂ => H q.2.2) p :=
    (hH.continuousOn.continuousAt (Ω.isOpen.mem_nhds hy)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
  have hD : ContinuousAt (fun q : ℝ × ℂ × ℂ => chartHeatLogMetricDerivative H q.2.1) p :=
    (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hx)) (hHpos _ hx).ne').continuousAt.comp
        (f := fun q : ℝ × ℂ × ℂ => q.2.1) (x := p) continuous_snd.fst.continuousAt
  have htn : p.1 ≠ 0 := ht.ne'
  have htcn : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htn
  have htc2n : (p.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 htcn
  have hAxn : (A p.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hApos _ hx).ne'
  have hAyn : (A p.2.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hApos _ hy).ne'
  have hHyn : (H p.2.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hHpos _ hy).ne'
  have hden : (A p.2.2 : ℂ) * (H p.2.2 : ℂ) * (A p.2.1 : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hAyn hHyn) hAxn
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
  have hHcy : ContinuousAt (fun q : ℝ × ℂ × ℂ => (H q.2.2 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp (f := fun q : ℝ × ℂ × ℂ => H q.2.2) (x := p) hHy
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
    (chartFrozenHeatGaussian (A q.2.2) q.1 (q.2.1 - q.2.2) : ℂ) /
      ((A q.2.2 : ℂ) * (H q.2.2 : ℂ) * (A q.2.1 : ℂ)) *
    (((A q.2.1 : ℂ) - (A q.2.2 : ℂ)) *
        (-(q.1 : ℂ)⁻¹ + (A q.2.2 : ℂ) * (‖q.2.1 - q.2.2‖ ^ 2 : ℝ) / (q.1 : ℂ) ^ 2) +
      ((A q.2.2 / q.1 : ℝ) : ℂ) * chartHeatLogMetricDerivative H q.2.1 * (q.2.1 - q.2.2))
  have hF : ContinuousAt F p := by
    dsimp [F]
    exact (hGc.div ((hAcy.mul hHcy).mul hAcx) hden).mul
      (((hAcx.sub hAcy).mul ((htc.inv₀ htcn).neg.add
        ((hAcy.mul hn2c).div (htc.pow 2) htc2n))).add ((hrc.mul hD).mul hz))
  apply hF.congr_of_eventuallyEq
  have het : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, 0 < q.1 :=
    continuousAt_fst (isOpen_Ioi.mem_nhds ht)
  have hex : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.1 ∈ Ω :=
    continuous_snd.fst.continuousAt (Ω.isOpen.mem_nhds hx)
  have hey : ∀ᶠ q : ℝ × ℂ × ℂ in 𝓝 p, q.2.2 ∈ Ω :=
    continuous_snd.snd.continuousAt (Ω.isOpen.mem_nhds hy)
  filter_upwards [het, hex, hey] with q hqt hqx hqy
  exact chartCutoffFrozenHeatResidual_one_polynomial A H hqt q.2.1 q.2.2
    (hApos _ hqx) (hHpos _ hqx) (hApos _ hqy) (hH.contDiffAt (Ω.isOpen.mem_nhds hqx))

include hA hH hApos hHpos in
theorem continuousOn_chartUnitResidual :
    ContinuousOn (fun q : ℝ × ℂ × ℂ =>
      chartCutoffFrozenHeatResidual A H (fun _ => 1) q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ ((Ω : Set ℂ) ×ˢ (Ω : Set ℂ))) := by
  intro p hp
  exact (continuousAt_chartUnitResidual A H hA hH hApos hHpos hp.1 hp.2.1 hp.2.2).continuousWithinAt

include hA hH hApos hHpos in
theorem continuousOn_chartUnitResidualDensity :
    ContinuousOn (fun q : ℝ × ℂ × ℂ => ((A q.2.2 * H q.2.2 : ℝ) : ℂ) *
      chartCutoffFrozenHeatResidual A H (fun _ => 1) q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ ((Ω : Set ℂ) ×ˢ (Ω : Set ℂ))) := by
  intro p hp
  have hAy : ContinuousAt (fun q : ℝ × ℂ × ℂ => A q.2.2) p :=
    (hA.continuousOn.continuousAt (Ω.isOpen.mem_nhds hp.2.2)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
  have hHy : ContinuousAt (fun q : ℝ × ℂ × ℂ => H q.2.2) p :=
    (hH.continuousOn.continuousAt (Ω.isOpen.mem_nhds hp.2.2)).comp
      (f := fun q : ℝ × ℂ × ℂ => q.2.2) (x := p) continuous_snd.snd.continuousAt
  have hw : ContinuousAt (fun q : ℝ × ℂ × ℂ => ((A q.2.2 * H q.2.2 : ℝ) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp
      (f := fun q : ℝ × ℂ × ℂ => A q.2.2 * H q.2.2) (x := p) (hAy.mul hHy)
  exact (hw.mul (continuousAt_chartUnitResidual A H hA hH hApos hHpos
    hp.1 hp.2.1 hp.2.2)).continuousWithinAt

end ArithCoh.Archimedean
