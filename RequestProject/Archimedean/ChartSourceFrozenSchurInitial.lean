module

public import RequestProject.Archimedean.ChartSourceFrozenHeatSchur
public import RequestProject.Archimedean.ChartComplexCutoff
public import RequestProject.Archimedean.ChartCompactSourceFrozenInitialContinuous

/-! Strong initial convergence of the actual frozen plane operator on
smooth input representatives. The initial value is the product of its
actual target and source cutoffs. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

private theorem sourceFrozen_L2_norm_sq (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖f‖ ^ 2 = ∫ x : ℂ, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem tendsto_chartSourceFrozenOperatorTotal_initial_continuous {Ω : Opens ℂ}
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ x ∈ Ω, 0 < A x)
    (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)
    (f v : Lp ℂ 2 (volume : Measure ℂ)) (g : ℂ → ℂ)
    (hg : ContinuousOn g Ω) (hf : (f : ℂ → ℂ) =ᵐ[volume] g)
    (hv : (v : ℂ → ℂ) =ᵐ[volume] fun x => (ψ x : ℂ) * (χ x : ℂ) * g x) :
    Tendsto (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f)
      (𝓝[>] 0) (𝓝 v) := by
  have hinit := tendsto_chartCompactSourceFrozenHeat_initial_L2_continuous hA hApos hg
    (postcompComplex ψ) (postcompComplex χ)
  have heq (t : ℝ) (ht : 0 < t) :
      (∫ x : ℂ, ‖(ψ x : ℂ) *
        ((∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) *
          ((χ y : ℂ) * g y)) - (χ x : ℂ) * g x)‖ ^ 2) =
      ‖chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f - v‖ ^ 2 := by
    rw [chartSourceFrozenOperatorTotal_pos A hA hApos ψ χ hψ hχ ht,
      sourceFrozen_L2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub
      (chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht f) v,
      chartSourceFrozenOperator_ae_eq_integral A hA hApos ψ χ hψ hχ t ht f,
      hv] with x hsub hop hvx
    rw [hsub, Pi.sub_apply, hop, hvx]
    have hi : (∫ y : ℂ, (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ) * f y) =
        (ψ x : ℂ) * ∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) *
          ((χ y : ℂ) * g y) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      rw [hy]
      simp only [chartSourceFrozenHeatKernel, Complex.ofReal_mul]
      ring
    rw [hi]
    congr 2
    ring
  have hsq : Tendsto (fun t =>
      ‖chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f - v‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    apply hinit.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact heq t ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun t => Real.sqrt
    (‖chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f - v‖ ^ 2))
      (𝓝[>] 0) (𝓝 (Real.sqrt (0 : ℝ))) at hs
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs

theorem tendsto_chartSourceFrozenOperatorTotal_initial {Ω : Opens ℂ}
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ x ∈ Ω, 0 < A x)
    (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)
    (f v : Lp ℂ 2 (volume : Measure ℂ)) (g : ℂ → ℂ)
    (hg : ContDiffOn ℝ ∞ g Ω) (hf : (f : ℂ → ℂ) =ᵐ[volume] g)
    (hv : (v : ℂ → ℂ) =ᵐ[volume] fun x => (ψ x : ℂ) * (χ x : ℂ) * g x) :
    Tendsto (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f)
      (𝓝[>] 0) (𝓝 v) :=
  tendsto_chartSourceFrozenOperatorTotal_initial_continuous A hA hApos ψ χ hψ hχ
    f v g hg.continuousOn hf hv

end ArithCoh.Archimedean
