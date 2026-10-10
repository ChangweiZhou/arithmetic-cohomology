module

public import RequestProject.Archimedean.ChartSourceFrozenSchurInitial
public import RequestProject.Archimedean.ChartAreaLineTestL2
public import RequestProject.Archimedean.ChartFrozenTestedWeakEquation

/-! New compact-input scalar Gaussian endpoint producer, 2026-10-10.
Initial convergence uses only the actual smooth-representative Schur
adapter. Positive-time scalar continuity follows from the already proved
literal derivative, and the actual Schur bound gives time integrability.
No all-L2 density extension or strong-family continuity input is used. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)
  (v f : 𝓓(Ω, ℂ))

def chartSourceFrozenSmoothScalar (t : ℝ) : ℂ :=
  ∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
    chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t p.2 p.1 * f p.2

include hA hH hApos hHpos in
theorem chartSourceFrozenSmoothScalar_eq_source_columns (t : ℝ) :
    chartSourceFrozenSmoothScalar A H ψ χ v f t =
      ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y x) * f y := by
  calc
    _ = ∫ y : ℂ, ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y x * f y :=
      integral_prod_symm _ (integrable_chartSourceFrozenHeatColumn_tested A H hA hH hApos hHpos
        f.contDiff.contDiffOn (postcompComplex ψ) (postcompComplex χ) v t)
    _ = _ := by simp_rw [integral_mul_const]

include hHpos in
theorem chartSourceFrozenSmoothScalar_eq_operator
    (u : Lp ℂ 2 (volume : Measure ℂ)) (hu : (u : ℂ → ℂ) =ᵐ[volume] f)
    {t : ℝ} (ht : 0 < t) :
    chartSourceFrozenSmoothScalar A H ψ χ v f t =
      inner ℂ (chartAreaLineTestL2 A H hA hH v)
        (chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t u) := by
  have hi := integrable_chartSourceFrozenHeatColumn_tested A H hA hH hApos hHpos
    f.contDiff.contDiffOn (postcompComplex ψ) (postcompComplex χ) v t
  have hk (x y : ℂ) : (chartSourceFrozenHeatKernel A ψ χ t x y : ℂ) =
      chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y x := by
    rw [chartSourceFrozenHeatColumn_apply A H hApos hHpos]
    simp only [chartSourceFrozenHeatKernel, postcompComplex_apply, Complex.ofReal_mul]
    ring
  rw [chartAreaLineTestL2_inner, chartSourceFrozenOperatorTotal_pos A hA hApos ψ χ hψ hχ ht]
  calc
    _ = ∫ x : ℂ, ∫ y : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y x * f y :=
      integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [chartSourceFrozenOperator_ae_eq_integral A hA hApos ψ χ hψ hχ t ht u]
        with x hx
      rw [hx, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      rw [hy, hk]
      ring

include hA hH hApos hHpos hψ hχ in
/-- The genuine compact-input initial scalar, retaining both cutoff factors. -/
theorem tendsto_chartSourceFrozenSmoothScalar_initial :
    Tendsto (chartSourceFrozenSmoothScalar A H ψ χ v f) (𝓝[>] 0)
      (𝓝 (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        ((ψ x : ℂ) * (χ x : ℂ) * f x))) := by
  have hf : MemLp f 2 (volume : Measure ℂ) := f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  let u : Lp ℂ 2 (volume : Measure ℂ) := hf.toLp f
  have hu : (u : ℂ → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  let g : ℂ → ℂ := fun x => (ψ x : ℂ) * (χ x : ℂ) * f x
  have hgc : Continuous g :=
    ((Complex.continuous_ofReal.comp ψ.contDiff.continuous).mul
      (Complex.continuous_ofReal.comp χ.contDiff.continuous)).mul f.contDiff.continuous
  have hgs : HasCompactSupport g := f.hasCompactSupport.mul_left
  have hgm : MemLp g 2 (volume : Measure ℂ) := hgc.memLp_of_hasCompactSupport hgs
  let u₀ : Lp ℂ 2 (volume : Measure ℂ) := hgm.toLp g
  have hu₀ : (u₀ : ℂ → ℂ) =ᵐ[volume] g := hgm.coeFn_toLp
  have hinit := tendsto_chartSourceFrozenOperatorTotal_initial A hA hApos ψ χ hψ hχ
    u u₀ f f.contDiff.contDiffOn hu hu₀
  have hi := ((innerSL ℂ (chartAreaLineTestL2 A H hA hH v)).continuous.tendsto u₀).comp hinit
  change Tendsto (fun t => inner ℂ (chartAreaLineTestL2 A H hA hH v)
    (chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t u)) (𝓝[>] 0)
    (𝓝 (inner ℂ (chartAreaLineTestL2 A H hA hH v) u₀)) at hi
  have hvalue : inner ℂ (chartAreaLineTestL2 A H hA hH v) u₀ =
      ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) * ((ψ x : ℂ) * (χ x : ℂ) * f x) := by
    rw [chartAreaLineTestL2_inner]
    apply integral_congr_ae
    filter_upwards [hu₀] with x hx
    rw [hx]
  rw [hvalue] at hi
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (chartSourceFrozenSmoothScalar_eq_operator A H hA hH hApos hHpos ψ χ hψ hχ v f u hu ht).symm

include hA hH hApos hHpos hψ hχ in
/-- Time integrability follows from the already proved scalar derivative
and the uniform actual Q operator bound. -/
theorem chartSourceFrozen_columns_tested_integrableOn_smooth {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
      chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t y x) * f y) (Ioo 0 T) := by
  have hf : MemLp f 2 (volume : Measure ℂ) := f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  let u : Lp ℂ 2 (volume : Measure ℂ) := hf.toLp f
  have hu : (u : ℂ → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  have hc : ContinuousOn (chartSourceFrozenSmoothScalar A H ψ χ v f) (Ioo 0 T) := by
    intro t ht
    exact (chartSourceFrozenHeatColumn_tested_hasDerivAt A H hA hH hApos hHpos
      f.contDiff.contDiffOn (postcompComplex ψ) (postcompComplex χ) v ht.1).continuousAt.continuousWithinAt
  let B := chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ
  have hi : IntegrableOn (chartSourceFrozenSmoothScalar A H ψ χ v f) (Ioo 0 T) := by
    apply (integrable_const (‖chartAreaLineTestL2 A H hA hH v‖ * (B * ‖u‖))).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo)
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => by
      rw [chartSourceFrozenSmoothScalar_eq_operator A H hA hH hApos hHpos ψ χ hψ hχ v f u hu ht.1,
        chartSourceFrozenOperatorTotal_pos A hA hApos ψ χ hψ hχ ht.1]
      apply (norm_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((chartSourceFrozenOperator A hA hApos ψ χ hψ hχ t ht.1).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right
          (chartSourceFrozenOperator_norm_le A hA hApos ψ χ hψ hχ t ht.1) (norm_nonneg u)))
  apply hi.congr
  exact Filter.Eventually.of_forall fun t =>
    chartSourceFrozenSmoothScalar_eq_source_columns A H hA hH hApos hHpos ψ χ v f t

end ArithCoh.Archimedean
