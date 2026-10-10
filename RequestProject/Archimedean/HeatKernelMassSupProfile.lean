module

public import RequestProject.Archimedean.HeatKernelMassComposition

/-! A single genuine space-time convolution preserves a mass/sup profile.
For profiles `p,q`, row and column masses are bounded by their actual time
convolution `m`, and the pointwise kernel is bounded by `2m/t`. This is the
base analytic producer for finite chart arrays; no Volterra series is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

structure MeasureHeatKernelEnvelope (K : ℝ → X → X → ℂ) (p : ℝ → ℝ) (T : ℝ) : Prop where
  measurable : Measurable (fun v : ℝ × X × X => K v.1 v.2.1 v.2.2)
  nonneg : ∀ u : ℝ, 0 < u → u ≤ T → 0 ≤ p u
  row_integrable : ∀ u : ℝ, 0 < u → u ≤ T → ∀ x, Integrable (K u x) μ
  column_integrable : ∀ u : ℝ, 0 < u → u ≤ T → ∀ y, Integrable (fun x => K u x y) μ
  row_mass : ∀ u : ℝ, 0 < u → u ≤ T → ∀ x, (∫ y, ‖K u x y‖ ∂μ) ≤ p u
  column_mass : ∀ u : ℝ, 0 < u → u ≤ T → ∀ y, (∫ x, ‖K u x y‖ ∂μ) ≤ p u
  sup_bound : ∀ u : ℝ, 0 < u → u ≤ T → ∀ x y, ‖K u x y‖ ≤ p u / u

theorem MeasureHeatKernelEnvelope.joint_at
    {K : ℝ → X → X → ℂ} {p : ℝ → ℝ} {T : ℝ}
    (h : MeasureHeatKernelEnvelope μ K p T) (u : ℝ) : KernelJointMeasurable (K u) :=
  h.measurable.comp (show Measurable (fun v : X × X => (u, v.1, v.2)) from by fun_prop)

theorem measurable_measureHeatSpatialTimeIntegrand
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (t : ℝ) : Measurable (fun v : ℝ × X × X =>
      spatialKernelCompose μ (K (t - v.1)) (L v.1) v.2.1 v.2.2) := by
  have hk : Measurable (fun v : (ℝ × X × X) × X => K (t - v.1.1) v.1.2.1 v.2) :=
    hK.measurable.comp (show Measurable (fun v : (ℝ × X × X) × X =>
      (t - v.1.1, v.1.2.1, v.2)) from by fun_prop)
  have hl : Measurable (fun v : (ℝ × X × X) × X => L v.1.1 v.2 v.1.2.2) :=
    hL.measurable.comp (show Measurable (fun v : (ℝ × X × X) × X =>
      (v.1.1, v.2, v.1.2.2)) from by fun_prop)
  exact ((hk.mul hl).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem measurable_measureHeatConvolution
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T) :
    Measurable (fun v : ℝ × X × X => measureHeatConvolution μ K L v.1 v.2.1 v.2.2) := by
  have hk : Measurable (fun v : ((ℝ × X × X) × ℝ) × X =>
      K (v.1.1.1 - v.1.2) v.1.1.2.1 v.2) :=
    hK.measurable.comp (show Measurable (fun v : ((ℝ × X × X) × ℝ) × X =>
      (v.1.1.1 - v.1.2, v.1.1.2.1, v.2)) from by fun_prop)
  have hl : Measurable (fun v : ((ℝ × X × X) × ℝ) × X =>
      L v.1.2 v.2 v.1.1.2.2) :=
    hL.measurable.comp (show Measurable (fun v : ((ℝ × X × X) × ℝ) × X =>
      (v.1.2, v.2, v.1.1.2.2)) from by fun_prop)
  have hi := (hk.mul hl).stronglyMeasurable.integral_prod_right' (ν := μ)
  have hs : MeasurableSet {v : (ℝ × X × X) × ℝ | 0 < v.2 ∧ v.2 < v.1.1} := by
    have hs₁ : MeasurableSet {v : (ℝ × X × X) × ℝ | 0 < v.2} :=
      measurableSet_lt measurable_const measurable_snd
    have hs₂ : MeasurableSet {v : (ℝ × X × X) × ℝ | v.2 < v.1.1} :=
      measurableSet_lt measurable_snd
        (show Measurable (fun v : (ℝ × X × X) × ℝ => v.1.1) from by fun_prop)
    exact hs₁.inter hs₂
  have ho := (hi.measurable.indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  have he : (fun v : ℝ × X × X => measureHeatConvolution μ K L v.1 v.2.1 v.2.2) =
      fun v : ℝ × X × X => ∫ s : ℝ,
        {w : (ℝ × X × X) × ℝ | 0 < w.2 ∧ w.2 < w.1.1}.indicator
          (fun w => ∫ z, K (w.1.1 - w.2) w.1.2.1 z * L w.2 z w.1.2.2 ∂μ) (v, s) := by
    funext v
    change (∫ s in Ioo 0 v.1, ∫ z, K (v.1 - s) v.2.1 z * L s z v.2.2 ∂μ) = _
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  rw [he]
  exact ho.measurable

theorem measureHeatSpatialTimeIntegrand_row_mass_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t s : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (x : X) :
    (∫ y, ‖spatialKernelCompose μ (K (t - s)) (L s) x y‖ ∂μ) ≤ p (t - s) * q s := by
  have hu : 0 < t - s := sub_pos.mpr hs.2
  have huT : t - s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hsT : s ≤ T := hs.2.le.trans htT
  exact (spatialKernelCompose_row_mass_le μ (MeasureHeatKernelEnvelope.joint_at μ hK (t - s)) (MeasureHeatKernelEnvelope.joint_at μ hL s) x
    (hK.row_integrable (t - s) hu huT x) (hL.row_integrable s hs.1 hsT)
    (hL.row_mass s hs.1 hsT)).trans
      (mul_le_mul_of_nonneg_right (hK.row_mass (t - s) hu huT x) (hL.nonneg s hs.1 hsT))

theorem measureHeatSpatialTimeIntegrand_column_mass_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t s : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (y : X) :
    (∫ x, ‖spatialKernelCompose μ (K (t - s)) (L s) x y‖ ∂μ) ≤ p (t - s) * q s := by
  have hu : 0 < t - s := sub_pos.mpr hs.2
  have huT : t - s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hsT : s ≤ T := hs.2.le.trans htT
  exact (spatialKernelCompose_column_mass_le μ (MeasureHeatKernelEnvelope.joint_at μ hK (t - s)) (MeasureHeatKernelEnvelope.joint_at μ hL s) y
    (hK.column_integrable (t - s) hu huT) (hL.column_integrable s hs.1 hsT y)
    (hK.column_mass (t - s) hu huT)).trans
      (mul_le_mul_of_nonneg_left (hL.column_mass s hs.1 hsT y) (hK.nonneg (t - s) hu huT))

theorem integrable_measureHeatConvolution_row_time_product
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (x : X) :
    Integrable (fun v : ℝ × X => spatialKernelCompose μ (K (t - v.1)) (L v.1) x v.2)
      ((volume.restrict (Ioo 0 t)).prod μ) := by
  have hm : Measurable (fun v : ℝ × X =>
      spatialKernelCompose μ (K (t - v.1)) (L v.1) x v.2) :=
    (measurable_measureHeatSpatialTimeIntegrand μ hK hL t).comp
      (show Measurable (fun v : ℝ × X => (v.1, x, v.2)) from by fun_prop)
  refine integrable_prod_of_integral_norm_le (volume.restrict (Ioo 0 t)) μ _ _
    hm.stronglyMeasurable ?_ hpq ?_
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    exact integrable_spatialKernelCompose_row μ (MeasureHeatKernelEnvelope.joint_at μ hK (t - s)) (MeasureHeatKernelEnvelope.joint_at μ hL s) x
      (hK.row_integrable (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT) x)
      (hL.row_integrable s hs.1 (hs.2.le.trans htT)) (hL.row_mass s hs.1 (hs.2.le.trans htT))
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    exact fun s hs => measureHeatSpatialTimeIntegrand_row_mass_le μ hK hL htT hs x

theorem integrable_measureHeatConvolution_column_time_product
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (y : X) :
    Integrable (fun v : ℝ × X => spatialKernelCompose μ (K (t - v.1)) (L v.1) v.2 y)
      ((volume.restrict (Ioo 0 t)).prod μ) := by
  have hm : Measurable (fun v : ℝ × X =>
      spatialKernelCompose μ (K (t - v.1)) (L v.1) v.2 y) :=
    (measurable_measureHeatSpatialTimeIntegrand μ hK hL t).comp
      (show Measurable (fun v : ℝ × X => (v.1, v.2, y)) from by fun_prop)
  refine integrable_prod_of_integral_norm_le (volume.restrict (Ioo 0 t)) μ _ _
    hm.stronglyMeasurable ?_ hpq ?_
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    exact integrable_spatialKernelCompose_column μ (MeasureHeatKernelEnvelope.joint_at μ hK (t - s)) (MeasureHeatKernelEnvelope.joint_at μ hL s) y
      (hK.column_integrable (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT))
      (hL.column_integrable s hs.1 (hs.2.le.trans htT) y)
      (hK.column_mass (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT))
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    exact fun s hs => measureHeatSpatialTimeIntegrand_column_mass_le μ hK hL htT hs y

theorem integrable_measureHeatConvolution_row
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (x : X) :
    Integrable (measureHeatConvolution μ K L t x) μ :=
  (integrable_measureHeatConvolution_row_time_product μ hK hL htT hpq x).integral_prod_right

theorem integrable_measureHeatConvolution_column
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (y : X) :
    Integrable (fun x => measureHeatConvolution μ K L t x y) μ :=
  (integrable_measureHeatConvolution_column_time_product μ hK hL htT hpq y).integral_prod_right

theorem measureHeatConvolution_row_mass_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (x : X) :
    (∫ y, ‖measureHeatConvolution μ K L t x y‖ ∂μ) ≤ ∫ s in Ioo 0 t, p (t - s) * q s := by
  have hi := integrable_measureHeatConvolution_row_time_product μ hK hL htT hpq x
  refine (integral_norm_integral_swap_le (volume.restrict (Ioo 0 t)) μ _ hi).trans ?_
  apply integral_mono_ae hi.norm.integral_prod_left hpq
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  exact fun s hs => measureHeatSpatialTimeIntegrand_row_mass_le μ hK hL htT hs x

theorem measureHeatConvolution_column_mass_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (y : X) :
    (∫ x, ‖measureHeatConvolution μ K L t x y‖ ∂μ) ≤ ∫ s in Ioo 0 t, p (t - s) * q s := by
  have hi := integrable_measureHeatConvolution_column_time_product μ hK hL htT hpq y
  refine (integral_norm_integral_swap_le (volume.restrict (Ioo 0 t)) μ _ hi).trans ?_
  apply integral_mono_ae hi.norm.integral_prod_left hpq
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  exact fun s hs => measureHeatSpatialTimeIntegrand_column_mass_le μ hK hL htT hs y

theorem integral_norm_measureHeatSpatialTimeProduct_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t s : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (ht : 0 < t) (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (x y : X) :
    (∫ z, ‖K (t - s) x z * L s z y‖ ∂μ) ≤ (2 / t) * (p (t - s) * q s) := by
  have hu : 0 < t - s := sub_pos.mpr hs.2
  have huT : t - s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hsT : s ≤ T := hs.2.le.trans htT
  have hp := hK.nonneg (t - s) hu huT
  have hq := hL.nonneg s hs.1 hsT
  have hkmeas : Measurable (K (t - s) x) :=
    hK.measurable.comp (show Measurable (fun z : X => (t - s, x, z)) from by fun_prop)
  have hlmeas : Measurable (fun z => L s z y) :=
    hL.measurable.comp (show Measurable (fun z : X => (s, z, y)) from by fun_prop)
  have hi := integrable_mul_of_uniform_bound μ _ _ hkmeas
    (hL.column_integrable s hs.1 hsT y) (hK.sup_bound (t - s) hu huT x)
  by_cases hh : s ≤ t / 2
  · have hd : p (t - s) / (t - s) ≤ 2 * p (t - s) / t :=
      (div_le_div_iff₀ hu ht).2 (by nlinarith [mul_nonneg hp (show 0 ≤ t - 2 * s by linarith)])
    calc
      _ ≤ ∫ z, (p (t - s) / (t - s)) * ‖L s z y‖ ∂μ :=
        integral_mono hi.norm
          ((hL.column_integrable s hs.1 hsT y).norm.const_mul _) (fun z => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hK.sup_bound (t - s) hu huT x z) (norm_nonneg _))
      _ = (p (t - s) / (t - s)) * ∫ z, ‖L s z y‖ ∂μ := integral_const_mul _ _
      _ ≤ (p (t - s) / (t - s)) * q s :=
        mul_le_mul_of_nonneg_left (hL.column_mass s hs.1 hsT y) (div_nonneg hp hu.le)
      _ ≤ (2 * p (t - s) / t) * q s := mul_le_mul_of_nonneg_right hd hq
      _ = _ := by ring
  · have hd : q s / s ≤ 2 * q s / t :=
      (div_le_div_iff₀ hs.1 ht).2 (by nlinarith [mul_nonneg hq (show 0 ≤ 2 * s - t by linarith)])
    calc
      _ ≤ ∫ z, (q s / s) * ‖K (t - s) x z‖ ∂μ :=
        integral_mono hi.norm ((hK.row_integrable (t - s) hu huT x).norm.const_mul _)
          (fun z => by
            rw [norm_mul, mul_comm (q s / s)]
            exact mul_le_mul_of_nonneg_left (hL.sup_bound s hs.1 hsT z y) (norm_nonneg _))
      _ = (q s / s) * ∫ z, ‖K (t - s) x z‖ ∂μ := integral_const_mul _ _
      _ ≤ (q s / s) * p (t - s) :=
        mul_le_mul_of_nonneg_left (hK.row_mass (t - s) hu huT x) (div_nonneg hq hs.1.le)
      _ ≤ (2 * q s / t) * p (t - s) := mul_le_mul_of_nonneg_right hd hp
      _ = _ := by ring

theorem integrable_measureHeatConvolution_spatial
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t s : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (x y : X) :
    Integrable (fun z => K (t - s) x z * L s z y) μ := by
  exact integrable_mul_of_uniform_bound μ _ _
    (hK.measurable.comp (show Measurable (fun z : X => (t - s, x, z)) from by fun_prop))
    (hL.column_integrable s hs.1 (hs.2.le.trans htT) y)
    (hK.sup_bound (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT) x)

/-- Absolute integrability on the actual time-space product for each pair of
endpoints. This permits later integral/series exchanges without relying on
cancellation in the spatial integral. -/
theorem integrable_measureHeatConvolution_time_space_product
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (ht : 0 < t) (htT : t ≤ T)
    (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (x y : X) :
    Integrable (fun v : ℝ × X => K (t - v.1) x v.2 * L v.1 v.2 y)
      ((volume.restrict (Ioo 0 t)).prod μ) := by
  have hm : Measurable (fun v : ℝ × X => K (t - v.1) x v.2 * L v.1 v.2 y) :=
    (hK.measurable.comp (show Measurable (fun v : ℝ × X => (t - v.1, x, v.2)) from by fun_prop)).mul
      (hL.measurable.comp (show Measurable (fun v : ℝ × X => (v.1, v.2, y)) from by fun_prop))
  refine integrable_prod_of_integral_norm_le (volume.restrict (Ioo 0 t)) μ _ _
    hm.stronglyMeasurable ?_ (hpq.const_mul (2 / t)) ?_
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    exact fun s hs => integrable_measureHeatConvolution_spatial μ hK hL htT hs x y
  · apply ae_restrict_of_forall_mem measurableSet_Ioo
    exact fun s hs => integral_norm_measureHeatSpatialTimeProduct_le μ hK hL ht htT hs x y

theorem norm_measureHeatSpatialTimeIntegrand_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t s : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (ht : 0 < t) (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (x y : X) :
    ‖spatialKernelCompose μ (K (t - s)) (L s) x y‖ ≤ (2 / t) * (p (t - s) * q s) :=
  (norm_integral_le_integral_norm _).trans
    (integral_norm_measureHeatSpatialTimeProduct_le μ hK hL ht htT hs x y)

theorem integrableOn_measureHeatConvolution_time
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (ht : 0 < t) (htT : t ≤ T)
    (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (x y : X) :
    IntegrableOn (fun s => spatialKernelCompose μ (K (t - s)) (L s) x y) (Ioo 0 t) := by
  have hm : Measurable (fun s => spatialKernelCompose μ (K (t - s)) (L s) x y) :=
    (measurable_measureHeatSpatialTimeIntegrand μ hK hL t).comp
      (show Measurable (fun s : ℝ => (s, x, y)) from by fun_prop)
  apply (hpq.const_mul (2 / t)).mono' hm.aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  exact fun s hs => norm_measureHeatSpatialTimeIntegrand_le μ hK hL ht htT hs x y

theorem norm_measureHeatConvolution_profile_le
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (ht : 0 < t) (htT : t ≤ T)
    (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t)) (x y : X) :
    ‖measureHeatConvolution μ K L t x y‖ ≤
      (2 / t) * ∫ s in Ioo 0 t, p (t - s) * q s := by
  unfold measureHeatConvolution
  calc
    _ ≤ ∫ s in Ioo 0 t, (2 / t) * (p (t - s) * q s) :=
      norm_integral_le_of_norm_le (hpq.const_mul (2 / t))
        (ae_restrict_of_forall_mem measurableSet_Ioo
          (fun s hs => norm_measureHeatSpatialTimeIntegrand_le μ hK hL ht htT hs x y))
    _ = _ := integral_const_mul _ _

end ArithCoh.Archimedean
