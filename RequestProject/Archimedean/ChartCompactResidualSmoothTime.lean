module

public import RequestProject.Archimedean.ChartCompactResidualSchur
public import RequestProject.Archimedean.ChartAreaLineTestL2
public import RequestProject.Archimedean.ChartSourceFrozenResidualTest
public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import Mathlib.MeasureTheory.Integral.Prod

/-! New compact-input scalar residual-time producer, 2026-10-10.
Only the already constructed literal kernel and fixed-time Schur operator
are used. Scalar measurability comes from the actual joint measurable
kernel; the proved Schur profile supplies genuine time integrability. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  (θ χ v f : 𝓓(Ω, ℂ))

/-- Actual joint absolute integrability, before exchanging the source and target. -/
theorem integrable_chartCompactResidual_smooth_test_product {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℂ × ℂ => ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
      (chartCompactResidualKernel A H hA hH hApos hHpos θ χ t p.1 p.2 * f p.2)) := by
  let w := chartSmoothMultiplierTest (fun x => ((A x * H x : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)) v
  let K : ℂ × ℂ → ℂ := fun p =>
    chartCompactResidualKernel A H hA hH hApos hHpos θ χ t p.1 p.2
  have hK : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro p
    have hc := (continuousOn_chartCompactResidualKernel A H hA hH hApos hHpos θ χ).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (t,p) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from ⟨ht, mem_univ _⟩))
    exact hc.comp (f := fun q : ℂ × ℂ => (t,q)) (x := p)
      (continuous_const.prodMk continuous_id).continuousAt
  let F : ℂ × ℂ → ℂ := fun p => star (w p.1) * (K p * f p.2)
  have hFc : Continuous F :=
    (continuous_star.comp (w.contDiff.continuous.comp continuous_fst)).mul
      (hK.mul (f.contDiff.continuous.comp continuous_snd))
  let S : Set (ℂ × ℂ) := tsupport w ×ˢ tsupport f
  have hS : IsCompact S := w.hasCompactSupport.prod f.hasCompactSupport
  have hs : Function.support F ⊆ S := by
    intro p hp
    constructor
    · by_contra hn
      have hz : w p.1 = 0 := image_eq_zero_of_notMem_tsupport hn
      exact (Function.mem_support.mp hp) (by simp only [F, hz, star_zero, zero_mul])
    · by_contra hn
      have hz : f p.2 = 0 := image_eq_zero_of_notMem_tsupport hn
      exact (Function.mem_support.mp hp) (by simp only [F, hz, mul_zero])
  have hi : Integrable F := (integrableOn_iff_integrable_of_support_subset hs).mp
    (hFc.continuousOn.integrableOn_compact hS)
  apply hi.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [F, K, w, chartSmoothMultiplierTest_apply]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring

def chartCompactResidualSmoothScalar (t : ℝ) : ℂ :=
  ∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
    (chartCompactResidualKernel A H hA hH hApos hHpos θ χ t p.1 p.2 * f p.2)

theorem chartCompactResidualSmoothScalar_stronglyMeasurable :
    StronglyMeasurable (chartCompactResidualSmoothScalar A H hA hH hApos hHpos θ χ v f) := by
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  let w := chartSmoothMultiplierTest (fun x => ((A x * H x : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)) v
  have he : (fun p : ℝ × (ℂ × ℂ) => ((A p.2.1 * H p.2.1 : ℝ) : ℂ) * star (v p.2.1) *
      (chartCompactResidualKernel A H hA hH hApos hHpos θ χ p.1 p.2.1 p.2.2 * f p.2.2)) =
      (fun p => star (w p.2.1) *
        (chartCompactResidualKernel A H hA hH hApos hHpos θ χ p.1 p.2.1 p.2.2 * f p.2.2)) := by
    funext p
    dsimp only [w, chartSmoothMultiplierTest_apply]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  change Measurable (fun p : ℝ × (ℂ × ℂ) => ((A p.2.1 * H p.2.1 : ℝ) : ℂ) * star (v p.2.1) *
    (chartCompactResidualKernel A H hA hH hApos hHpos θ χ p.1 p.2.1 p.2.2 * f p.2.2))
  rw [he]
  exact (continuous_star.measurable.comp (w.contDiff.continuous.measurable.comp
    (measurable_fst.comp measurable_snd))).mul
      ((measurable_chartCompactResidualKernel A H hA hH hApos hHpos θ χ).mul
        (f.contDiff.continuous.measurable.comp (measurable_snd.comp measurable_snd)))

theorem chartCompactResidualSmoothScalar_eq_columns {t : ℝ} (ht : 0 < t) :
    chartCompactResidualSmoothScalar A H hA hH hApos hHpos θ χ v f t =
      ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x) * f y := by
  calc
    _ = ∫ y : ℂ, ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        (chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y * f y) :=
      integral_prod_symm _ (integrable_chartCompactResidual_smooth_test_product
        A H hA hH hApos hHpos θ χ v f ht)
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        dsimp only
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [chartCompactResidualKernel_pos A H hA hH hApos hHpos θ χ ht x y,
            chartSourceFrozenResidualTest_apply A H hA hH hApos hHpos θ χ ht x y]
          ring

variable (hχ : ∀ y, ‖χ y‖ ≤ 1)
  (u : Lp ℂ 2 (volume : Measure ℂ)) (hu : (u : ℂ → ℂ) =ᵐ[volume] f)

include hu in
theorem chartCompactResidualSmoothScalar_eq_operator {t : ℝ} (ht : 0 < t) :
    chartCompactResidualSmoothScalar A H hA hH hApos hHpos θ χ v f t =
      inner ℂ (chartAreaLineTestL2 A H hA hH v)
        (chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht u) := by
  rw [chartAreaLineTestL2_inner]
  calc
    _ = ∫ x : ℂ, ∫ y : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        (chartCompactResidualKernel A H hA hH hApos hHpos θ χ t x y * f y) :=
      integral_prod _ (integrable_chartCompactResidual_smooth_test_product
        A H hA hH hApos hHpos θ χ v f ht)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [chartCompactResidualOperator_ae_eq_integral
        A H hA hH hApos hHpos θ χ hχ t ht u] with x hx
      rw [hx, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu] with y hy
      rw [hy]

include hχ in
/-- The actual source-first scalar residual is time integrable on compact
positive intervals, without a strong-family continuity premise. -/
theorem chartCompactResidual_columns_tested_integrableOn_smooth {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
      chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x) * f y) (Ioo 0 T) := by
  have hf : MemLp f 2 (volume : Measure ℂ) := f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  let u : Lp ℂ 2 (volume : Measure ℂ) := hf.toLp f
  have hu : (u : ℂ → ℂ) =ᵐ[volume] f := hf.coeFn_toLp
  let C := chartCompactResidualSchurConstant A H hA hH hApos hHpos θ χ hχ
  let V := ‖chartAreaLineTestL2 A H hA hH v‖
  have hp : IntegrableOn (fun t : ℝ => 1 + (Real.sqrt t)⁻¹) (Ioo 0 T) :=
    (integrable_const 1).add (integrableOn_chartHeatTime_inv_sqrt hT)
  have hi : IntegrableOn (chartCompactResidualSmoothScalar A H hA hH hApos hHpos θ χ v f)
      (Ioo 0 T) := by
    apply (((hp.const_mul C).mul_const ‖u‖).const_mul V).mono'
      (chartCompactResidualSmoothScalar_stronglyMeasurable A H hA hH hApos hHpos θ χ v f).aestronglyMeasurable
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => by
      rw [chartCompactResidualSmoothScalar_eq_operator A H hA hH hApos hHpos θ χ v f hχ u hu ht.1]
      apply (norm_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [one_div] using
        ((chartCompactResidualOperator A H hA hH hApos hHpos θ χ hχ t ht.1).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            (chartCompactResidualOperator_norm_le A H hA hH hApos hHpos θ χ hχ t ht.1) (norm_nonneg u)))
  apply hi.congr
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht =>
    chartCompactResidualSmoothScalar_eq_columns A H hA hH hApos hHpos θ χ v f ht.1)

end ArithCoh.Archimedean
