module

public import RequestProject.Archimedean.HeatKernelMassSupProfile

/-! New reconstruction, 2026-10-10; requires fresh Lean validation.
Absolute two-spatial-variable bounds for the literal right-associated
second heat correction. The midpoint split uses genuine row/column masses;
no cancellation or reassociation of a pre-integrated kernel is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K E : ℝ → X → X → ℂ} {B T t s r : ℝ} {q : ℝ → ℝ}

theorem measurable_measureHeatSecondSpatialProduct
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E q T) (t s r : ℝ) (x y : X) :
    Measurable (fun v : X × X => K (t - s) x v.1 *
      (E (s - r) v.1 v.2 * E r v.2 y)) := by
  exact (hK.measurable.comp (show Measurable (fun v : X × X =>
    (t - s, x, v.1)) from by fun_prop)).mul
    ((hE.measurable.comp (show Measurable (fun v : X × X =>
      (s - r, v.1, v.2)) from by fun_prop)).mul
      (hE.measurable.comp (show Measurable (fun v : X × X =>
        (r, v.2, y)) from by fun_prop)))

private theorem secondSpatial_row_norm_le
    (hE : MeasureHeatKernelEnvelope μ E q T)
    (hs : 0 < s) (hsT : s ≤ T) (hr : r ∈ Ioo 0 s) (a : ℂ) (z y : X) :
    (∫ w, ‖a * (E (s-r) z w * E r w y)‖ ∂μ) ≤
      ‖a‖ * ((2 / s) * (q (s-r) * q r)) := by
  calc
    _ = ‖a‖ * ∫ w, ‖E (s-r) z w * E r w y‖ ∂μ := by
      simp_rw [norm_mul a]
      exact integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_norm_measureHeatSpatialTimeProduct_le μ hE hE hs hsT hr z y)
      (norm_nonneg a)

theorem integrable_measureHeatSecondSpatialProduct
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (hr : r ∈ Ioo 0 s) (x y : X) :
    Integrable (fun v : X × X => K (t-s) x v.1 *
      (E (s-r) v.1 v.2 * E r v.2 y)) (μ.prod μ) := by
  have hsT : s ≤ T := hs.2.le.trans htT
  refine integrable_prod_of_integral_norm_le μ μ _
    (fun z => ‖K (t-s) x z‖ * ((2/s) * (q (s-r) * q r)))
    (measurable_measureHeatSecondSpatialProduct μ hK hE t s r x y).stronglyMeasurable
    (Filter.Eventually.of_forall fun z =>
      (integrable_measureHeatConvolution_spatial μ hE hE hsT hr z y).const_mul (K (t-s) x z)) ?_ ?_
  · exact (hK.row_integrable (t-s) (sub_pos.mpr hs.2)
      ((sub_le_self t hs.1.le).trans htT) x).norm.mul_const _
  · exact Filter.Eventually.of_forall fun z =>
      secondSpatial_row_norm_le μ hE hs.1 hsT hr (K (t-s) x z) z y

theorem integral_norm_measureHeatSecondSpatialProduct_le_inner_time
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (hr : r ∈ Ioo 0 s) (x y : X) :
    (∫ v : X × X, ‖K (t-s) x v.1 *
      (E (s-r) v.1 v.2 * E r v.2 y)‖ ∂μ.prod μ) ≤
        (2/s) * (B * (q (s-r) * q r)) := by
  have hsT : s ≤ T := hs.2.le.trans htT
  have haT : t-s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hi := integrable_measureHeatSecondSpatialProduct μ hK hE htT hs hr x y
  have hb : 0 ≤ (2/s) * (q (s-r) * q r) := by
    have h₁ := hE.nonneg (s-r) (sub_pos.mpr hr.2) ((sub_le_self s hr.1.le).trans hsT)
    have h₂ := hE.nonneg r hr.1 (hr.2.le.trans hsT)
    exact mul_nonneg (div_nonneg (by norm_num) hs.1.le) (mul_nonneg h₁ h₂)
  rw [integral_prod _ hi.norm]
  calc
    _ ≤ ∫ z, ‖K (t-s) x z‖ * ((2/s) * (q (s-r) * q r)) ∂μ :=
      integral_mono hi.norm.integral_prod_left
        ((hK.row_integrable (t-s) (sub_pos.mpr hs.2) haT x).norm.mul_const _)
        (fun z => secondSpatial_row_norm_le μ hE hs.1 hsT hr (K (t-s) x z) z y)
    _ = (∫ z, ‖K (t-s) x z‖ ∂μ) * ((2/s) * (q (s-r) * q r)) :=
      integral_mul_const _ _
    _ ≤ B * ((2/s) * (q (s-r) * q r)) :=
      mul_le_mul_of_nonneg_right (hK.row_mass (t-s) (sub_pos.mpr hs.2) haT x) hb
    _ = _ := by ring

theorem integral_norm_measureHeatSecondSpatialProduct_le_outer_time
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (hr : r ∈ Ioo 0 s) (x y : X) :
    (∫ v : X × X, ‖K (t-s) x v.1 *
      (E (s-r) v.1 v.2 * E r v.2 y)‖ ∂μ.prod μ) ≤
        (B/(t-s)) * (q (s-r) * q r) := by
  have hsT : s ≤ T := hs.2.le.trans htT
  have ha : 0 < t-s := sub_pos.mpr hs.2
  have haT : t-s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hb : 0 < s-r := sub_pos.mpr hr.2
  have hbT : s-r ≤ T := (sub_le_self s hr.1.le).trans hsT
  have hrT : r ≤ T := hr.2.le.trans hsT
  have hB := hK.nonneg (t-s) ha haT
  have hq := hE.nonneg (s-r) hb hbT
  have hi := integrable_measureHeatSecondSpatialProduct μ hK hE htT hs hr x y
  have hz (w : X) : Integrable (fun z => K (t-s) x z *
      (E (s-r) z w * E r w y)) μ := by
    have h := integrable_mul_of_uniform_bound μ _ _
      (hK.measurable.comp (show Measurable (fun z : X => (t-s,x,z)) from by fun_prop))
      (hE.column_integrable (s-r) hb hbT w) (hK.sup_bound (t-s) ha haT x)
    simpa only [mul_assoc] using h.mul_const (E r w y)
  have hbound (w : X) :
      (∫ z, ‖K (t-s) x z * (E (s-r) z w * E r w y)‖ ∂μ) ≤
        ((B/(t-s)) * q (s-r)) * ‖E r w y‖ := by
    calc
      _ ≤ ∫ z, ((B/(t-s)) * ‖E (s-r) z w‖) * ‖E r w y‖ ∂μ := by
        apply integral_mono (hz w).norm
          (((hE.column_integrable (s-r) hb hbT w).norm.const_mul _).mul_const _)
        intro z
        simp only [norm_mul]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (hK.sup_bound (t-s) ha haT x z)
            (mul_nonneg (norm_nonneg (E (s-r) z w)) (norm_nonneg (E r w y)))
      _ = ((B/(t-s)) * ∫ z, ‖E (s-r) z w‖ ∂μ) * ‖E r w y‖ := by
        rw [integral_mul_const, integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hE.column_mass (s-r) hb hbT w) (div_nonneg hB ha.le))
        (norm_nonneg _)
  rw [integral_prod_symm _ hi.norm]
  calc
    _ ≤ ∫ w, ((B/(t-s)) * q (s-r)) * ‖E r w y‖ ∂μ :=
      integral_mono hi.norm.integral_prod_right
        ((hE.column_integrable r hr.1 hrT y).norm.const_mul _) hbound
    _ = ((B/(t-s)) * q (s-r)) * ∫ w, ‖E r w y‖ ∂μ := integral_const_mul _ _
    _ ≤ ((B/(t-s)) * q (s-r)) * q r :=
      mul_le_mul_of_nonneg_left (hE.column_mass r hr.1 hrT y)
        (mul_nonneg (div_nonneg hB ha.le) hq)
    _ = _ := by ring

theorem integral_norm_measureHeatSecondSpatialProduct_le
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E q T)
    (ht : 0 < t) (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (hr : r ∈ Ioo 0 s) (x y : X) :
    (∫ v : X × X, ‖K (t-s) x v.1 *
      (E (s-r) v.1 v.2 * E r v.2 y)‖ ∂μ.prod μ) ≤
        (4*B/t) * (q (s-r) * q r) := by
  have hsT : s ≤ T := hs.2.le.trans htT
  have hB := hK.nonneg (t-s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT)
  have hq : 0 ≤ q (s-r) * q r := mul_nonneg
    (hE.nonneg (s-r) (sub_pos.mpr hr.2) ((sub_le_self s hr.1.le).trans hsT))
    (hE.nonneg r hr.1 (hr.2.le.trans hsT))
  by_cases hh : s ≤ t/2
  · apply (integral_norm_measureHeatSecondSpatialProduct_le_outer_time μ hK hE htT hs hr x y).trans
    apply mul_le_mul_of_nonneg_right _ hq
    apply (div_le_div_iff₀ (sub_pos.mpr hs.2) ht).2
    nlinarith [mul_nonneg hB (show 0 ≤ t-2*s by linarith), mul_nonneg hB ht.le]
  · apply (integral_norm_measureHeatSecondSpatialProduct_le_inner_time μ hK hE htT hs hr x y).trans
    have he : (2/s)*B ≤ 4*B/t := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hs.1 ht).2
      nlinarith [mul_nonneg hB (show 0 ≤ 2*s-t by linarith)]
    calc
      (2/s)*(B*(q (s-r)*q r)) = ((2/s)*B)*(q (s-r)*q r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he hq

end ArithCoh.Archimedean
