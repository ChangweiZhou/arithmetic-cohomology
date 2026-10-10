module

public import RequestProject.Archimedean.HeatKernelSchurConvolutionOperator
public import RequestProject.Archimedean.HeatKernelMassSupProfile
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The absolute products needed for operator convolution are derived from
actual Schur masses and an integrable time profile. Bounded L2 inputs include
the genuine compact test functions; compact receiving support controls every
L2 testing vector. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace

namespace ArithCoh.Archimedean

namespace L2SchurKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem kernel_row_integrable (S : L2SchurKernel μ μ) (x : X) : Integrable (S.kernel x) μ :=
  (S.row_integrable x).mono'
    (S.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun _ => le_rfl))

theorem integrable_comp_product_of_ae_bound (E F : L2SchurKernel μ μ)
    (u : Lp ℂ 2 μ) {M : ℝ} (hu : ∀ᵐ y ∂μ, ‖u y‖ ≤ M) (x : X) :
    Integrable (fun p : X × X => E.kernel x p.1 * F.kernel p.1 p.2 * u p.2) (μ.prod μ) := by
  have hi : Integrable (fun p : X × X => E.kernel x p.1 * F.kernel p.1 p.2) (μ.prod μ) := by
    apply integrable_prod_of_integral_norm_le μ μ _ (fun z => ‖E.kernel x z‖ * F.rowConstant)
      ((E.measurable.comp (measurable_const.prodMk measurable_fst)).mul F.measurable).stronglyMeasurable
    · exact Eventually.of_forall (fun z => (F.kernel_row_integrable z).const_mul (E.kernel x z))
    · exact (E.row_integrable x).mul_const F.rowConstant
    · exact Eventually.of_forall (fun z => by
        change (∫ y, ‖E.kernel x z * F.kernel z y‖ ∂μ) ≤
          ‖E.kernel x z‖ * F.rowConstant
        simp only [norm_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (F.row_bound z) (norm_nonneg (E.kernel x z)))
  have hm : AEStronglyMeasurable
      (fun p : X × X => E.kernel x p.1 * F.kernel p.1 p.2 * u p.2) (μ.prod μ) :=
    hi.aestronglyMeasurable.mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).aestronglyMeasurable
  apply (hi.norm.mul_const M).mono' hm
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

end L2SchurKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem integrable_heatConvolution_row_input_time_product
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t M : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))
    (u : X → ℂ) (hum : Measurable u) (hu : ∀ᵐ y ∂μ, ‖u y‖ ≤ M) (x : X) :
    Integrable (fun v : ℝ × X =>
      spatialKernelCompose μ (K (t - v.1)) (L v.1) x v.2 * u v.2)
      ((volume.restrict (Ioo 0 t)).prod μ) := by
  have hi := integrable_measureHeatConvolution_row_time_product μ hK hL htT hpq x
  apply (hi.norm.mul_const M).mono'
    (hi.aestronglyMeasurable.mul (hum.comp measurable_snd).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with v hv
  change ‖spatialKernelCompose μ (K (t - v.1)) (L v.1) x v.2 * u v.2‖ ≤
    ‖spatialKernelCompose μ (K (t - v.1)) (L v.1) x v.2‖ * M
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

/-- A bounded input gives a row bound without requiring a globally L1 input. -/
theorem norm_heatSpatialTime_action_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t s M : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (hM : 0 ≤ M)
    (u : X → ℂ) (hu : ∀ᵐ y ∂μ, ‖u y‖ ≤ M) (x : X) :
    ‖∫ y, spatialKernelCompose μ (K (t - s)) (L s) x y * u y ∂μ‖ ≤
      M * (p (t - s) * q s) := by
  have hi := integrable_spatialKernelCompose_row μ
    (MeasureHeatKernelEnvelope.joint_at μ hK (t - s)) (MeasureHeatKernelEnvelope.joint_at μ hL s) x
    (hK.row_integrable (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT) x)
    (hL.row_integrable s hs.1 (hs.2.le.trans htT))
    (hL.row_mass s hs.1 (hs.2.le.trans htT))
  calc
    _ ≤ ∫ y, M * ‖spatialKernelCompose μ (K (t - s)) (L s) x y‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hi.norm.const_mul M)
      filter_upwards [hu] with y hy
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = M * ∫ y, ‖spatialKernelCompose μ (K (t - s)) (L s) x y‖ ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measureHeatSpatialTimeIntegrand_row_mass_le μ hK hL htT hs x) hM

/-- The actual compact receiving support makes the tested time-space
product integrable for every plane L2 testing vector. -/
theorem integrable_heatConvolution_test_time_product
    {K L : ℝ → ℂ → ℂ → ℂ} {p q : ℝ → ℝ} {T t M : ℝ}
    (hK : MeasureHeatKernelEnvelope (volume : Measure ℂ) K p T)
    (hL : MeasureHeatKernelEnvelope (volume : Measure ℂ) L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))
    {S : Set ℂ} (hS : IsCompact S)
    (hKS : ∀ τ, 0 < τ → τ ≤ T → ∀ x ∉ S, ∀ z, K τ x z = 0)
    (u v : (Lp ℂ 2 (volume : Measure ℂ))) (hM : 0 ≤ M) (hu : ∀ᵐ y ∂volume, ‖u y‖ ≤ M) :
    Integrable (fun w : ℝ × ℂ => inner ℂ (v w.2)
      (∫ y : ℂ, spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y * u y))
      ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℂ)) := by
  let V := S.indicator (fun x : ℂ => ‖v x‖)
  have hV : Integrable V :=
    (integrable_indicator_iff hS.isClosed.measurableSet).mpr
      (((Lp.memLp v).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2)).integrableOn_isCompact hS).norm
  have hmK := measurable_measureHeatSpatialTimeIntegrand (volume : Measure ℂ) hK hL t
  have hmprod : Measurable (fun w : (ℝ × ℂ) × ℂ =>
      spatialKernelCompose volume (K (t - w.1.1)) (L w.1.1) w.1.2 w.2 * u w.2) :=
    (hmK.comp (show Measurable (fun w : (ℝ × ℂ) × ℂ => (w.1.1, w.1.2, w.2)) from by fun_prop)).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  have hm : AEStronglyMeasurable (fun w : ℝ × ℂ => inner ℂ (v w.2)
      (∫ y : ℂ, spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y * u y))
        ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℂ)) :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).aestronglyMeasurable.inner
      (hmprod.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).aestronglyMeasurable
  apply ((hpq.const_mul M).mul_prod hV).mono' hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with w hw
  have hs : w.1 ∈ Ioo 0 t := hw
  by_cases hx : w.2 ∈ S
  · rw [show V w.2 = ‖v w.2‖ from indicator_of_mem hx (fun x : ℂ => ‖v x‖)]
    calc
      _ ≤ ‖v w.2‖ * ‖∫ y : ℂ,
          spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y * u y‖ := norm_inner_le_norm _ _
      _ ≤ ‖v w.2‖ * (M * (p (t - w.1) * q w.1)) :=
        mul_le_mul_of_nonneg_left
          (norm_heatSpatialTime_action_le volume hK hL htT hs hM u hu w.2) (norm_nonneg (v w.2))
      _ = _ := by ring
  · have hz (y : ℂ) : spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y = 0 := by
      simp only [spatialKernelCompose,
        hKS (t - w.1) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT) w.2 hx,
        zero_mul, integral_zero]
    simp only [hz, zero_mul, integral_zero, inner_zero_right, norm_zero,
      show V w.2 = 0 from indicator_of_notMem hx _, mul_zero, le_refl]

end ArithCoh.Archimedean
