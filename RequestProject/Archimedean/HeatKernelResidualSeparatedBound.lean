module

public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds
public import RequestProject.Archimedean.ChartHeatTimeBeta

/-! The literal residual resolvent has an integrable half-power bound at
separated plane endpoints. The first two powers use genuine Gaussian
separation and row/column masses; the remaining series uses its proved
geometric tail. No off-diagonal bound for the final series is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem heatGaussian_div_time_le_of_separated {c d t : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) {x y : ℂ} (hxy : d ≤ ‖x-y‖) :
    Real.exp (-c*‖x-y‖^2/t)/t ≤ 1/(c*d^2) := by
  have ha : 0 < c*d^2 := by positivity
  have hdxy : d^2 ≤ ‖x-y‖^2 := by nlinarith [norm_nonneg (x-y)]
  have he : Real.exp (-c*‖x-y‖^2/t) ≤ Real.exp (-(c*d^2/t)) := by
    apply Real.exp_le_exp.mpr
    have hh : -(c*‖x-y‖^2) ≤ -(c*d^2) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hdxy hc.le)
    have hh' : -(c*‖x-y‖^2)/t ≤ -(c*d^2)/t :=
      div_le_div_of_nonneg_right hh ht.le
    convert hh' using 1 <;> ring
  have hmul : (c*d^2/t)*Real.exp (-(c*d^2/t)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
  calc
    _ ≤ Real.exp (-(c*d^2/t))/t := div_le_div_of_nonneg_right he ht.le
    _ = ((c*d^2/t)*Real.exp (-(c*d^2/t)))/(c*d^2) := by
      field_simp [hc.ne', hd.ne', ht.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hmul ha.le

theorem heatResidualGaussian_separated_bound
    {E : ℝ → ℂ → ℂ → ℂ} {c B T d : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hd : 0 < d)
    (hGaussian : ∀ t > 0, t ≤ T → ∀ x y,
      ‖E t x y‖ ≤ (B/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t))
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) {x y : ℂ} (hxy : d ≤ ‖x-y‖) :
    ‖E t x y‖ ≤ (B/(c*d^2))/Real.sqrt t := by
  calc
    _ ≤ (B/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) := hGaussian t ht htT x y
    _ = (B/Real.sqrt t)*(Real.exp (-c*‖x-y‖^2/t)/t) := by ring
    _ ≤ (B/Real.sqrt t)*(1/(c*d^2)) :=
      mul_le_mul_of_nonneg_left (heatGaussian_div_time_le_of_separated hc hd ht hxy) (by positivity)
    _ = _ := by ring

theorem norm_heatResidualConvolution_separated_le
    {E : ℝ → ℂ → ℂ → ℂ} {C T d N : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hd : 0 < d)
    (hE : MeasureHeatKernelEnvelope (volume : Measure ℂ) E (heatResidualProfile C 0) T)
    (hsep : ∀ t > 0, t ≤ T → ∀ x y, d/2 ≤ ‖x-y‖ → ‖E t x y‖ ≤ N/Real.sqrt t)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) {x y : ℂ} (hxy : d ≤ ‖x-y‖) :
    ‖measureHeatConvolution (volume : Measure ℂ) E E t x y‖ ≤ 2*N*C*Real.pi := by
  have hb (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖spatialKernelCompose (volume : Measure ℂ) (E (t-s)) (E s) x y‖ ≤
        (2*N*C)*((Real.sqrt (t-s))⁻¹*(Real.sqrt s)⁻¹) := by
    have hu : 0 < t-s := sub_pos.mpr hs.2
    have huT : t-s ≤ T := (sub_le_self t hs.1.le).trans htT
    have hsT : s ≤ T := hs.2.le.trans htT
    have hip := integrable_measureHeatConvolution_spatial volume hE hE htT hs x y
    have hir := (hE.row_integrable (t-s) hu huT x).norm
    have hic := (hE.column_integrable s hs.1 hsT y).norm
    have hbound (z : ℂ) :
        ‖E (t-s) x z * E s z y‖ ≤
          (N/Real.sqrt (t-s))*‖E s z y‖ + ‖E (t-s) x z‖*(N/Real.sqrt s) := by
      rw [norm_mul]
      by_cases hxz : d/2 ≤ ‖x-z‖
      · exact (mul_le_mul_of_nonneg_right (hsep (t-s) hu huT x z hxz) (norm_nonneg _)).trans
          (le_add_of_nonneg_right (by positivity))
      · have hzy : d/2 ≤ ‖z-y‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub x z y
          have hlt := lt_of_not_ge hxz
          linarith
        exact (mul_le_mul_of_nonneg_left (hsep s hs.1 hsT z y hzy) (norm_nonneg _)).trans
          (le_add_of_nonneg_left (by positivity))
    have hm := (hic.const_mul (N/Real.sqrt (t-s))).add (hir.mul_const (N/Real.sqrt s))
    have hr := hE.row_mass (t-s) hu huT x
    have hc := hE.column_mass s hs.1 hsT y
    simp only [heatResidualProfile, pow_zero, mul_one] at hr hc
    calc
      _ ≤ ∫ z : ℂ, ‖E (t-s) x z * E s z y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℂ, (N/Real.sqrt (t-s))*‖E s z y‖ + ‖E (t-s) x z‖*(N/Real.sqrt s) :=
        integral_mono_ae hip.norm hm (Filter.Eventually.of_forall hbound)
      _ = (N/Real.sqrt (t-s))*(∫ z : ℂ, ‖E s z y‖) +
          (∫ z : ℂ, ‖E (t-s) x z‖)*(N/Real.sqrt s) := by
        rw [integral_add (hic.const_mul _) (hir.mul_const _), integral_const_mul, integral_mul_const]
      _ ≤ (N/Real.sqrt (t-s))*(C/Real.sqrt s) + (C/Real.sqrt (t-s))*(N/Real.sqrt s) :=
        add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
          (mul_le_mul_of_nonneg_right hr (by positivity))
      _ = _ := by simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ∫ s in Ioo 0 t, (2*N*C)*((Real.sqrt (t-s))⁻¹*(Real.sqrt s)⁻¹) := by
      apply norm_integral_le_of_norm_le ((integrableOn_chartHeatTime_inv_sqrt_pair ht).const_mul _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo hb
    _ = _ := by rw [integral_const_mul, integral_chartHeatTime_inv_sqrt_pair ht]

theorem measureHeatResidualSum_eq_two_add_tail
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hsmall : 2*Real.pi*C*Real.sqrt t < 1) (x y : X) :
    measureHeatResidualSum μ E t x y = E t x y - measureHeatConvolution μ E E t x y +
      measureHeatResidualTail μ E 2 t x y := by
  have hs := (summable_measureHeatLeftSignedResidual μ hC hE ht htT hsmall x y).sum_add_tsum_nat_add 2
  have hzero : measureHeatLeftSignedResidual μ E 0 t x y = E t x y := by
    simp only [measureHeatLeftSignedResidual, measureHeatLeftResidual, pow_zero, one_mul]
  have hone : measureHeatLeftSignedResidual μ E 1 t x y = -measureHeatConvolution μ E E t x y := by
    simp only [measureHeatLeftSignedResidual, measureHeatLeftResidual, pow_one, neg_one_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hzero, hone] at hs
  simpa only [measureHeatResidualSum, measureHeatResidualTail, sub_eq_add_neg] using hs.symm

theorem norm_measureHeatResidualTail_two_halfPower_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2) (x y : X) :
    ‖measureHeatResidualTail μ E 2 t x y‖ ≤ (8*Real.pi^2*C^3)/Real.sqrt t := by
  have hsmall : 2*Real.pi*C*Real.sqrt t < 1 := hhalf.trans_lt (by norm_num)
  have hinv : (1-2*Real.pi*C*Real.sqrt t)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hsmall)).mpr
    linarith
  calc
    _ ≤ (C/Real.sqrt t/t)*(2*Real.pi*C*Real.sqrt t)^2*(1-2*Real.pi*C*Real.sqrt t)⁻¹ :=
      norm_measureHeatResidualTail_le μ hC hE 2 ht htT hsmall x y
    _ ≤ (C/Real.sqrt t/t)*(2*Real.pi*C*Real.sqrt t)^2*2 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (8*Real.pi^2*C^3)*(Real.sqrt t)^2/(Real.sqrt t*t) := by ring
    _ = _ := by rw [Real.sq_sqrt ht.le]; field_simp [ht.ne']

theorem norm_measureHeatResidualSum_separated_halfPower_le
    {E : ℝ → ℂ → ℂ → ℂ} {C T d N t : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hd : 0 < d)
    (hE : MeasureHeatKernelEnvelope (volume : Measure ℂ) E (heatResidualProfile C 0) T)
    (hsep : ∀ s > 0, s ≤ T → ∀ x y, d/2 ≤ ‖x-y‖ → ‖E s x y‖ ≤ N/Real.sqrt s)
    (ht : 0 < t) (htT : t ≤ T) (ht1 : t ≤ 1)
    (hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2) {x y : ℂ} (hxy : d ≤ ‖x-y‖) :
    ‖measureHeatResidualSum volume E t x y‖ ≤
      (N + 2*N*C*Real.pi + 8*Real.pi^2*C^3)/Real.sqrt t := by
  have he := hsep t ht htT x y ((half_le_self hd.le).trans hxy)
  have hconv := norm_heatResidualConvolution_separated_le hC hN hd hE hsep ht htT hxy
  have htail := norm_measureHeatResidualTail_two_halfPower_le volume hC hE ht htT hhalf x y
  have hmid : 2*N*C*Real.pi ≤ (2*N*C*Real.pi)/Real.sqrt t := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ht1) (by positivity)).trans_eq (mul_one _)
  rw [measureHeatResidualSum_eq_two_add_tail volume hC hE ht htT
    (hhalf.trans_lt (by norm_num)) x y]
  calc
    _ ≤ ‖E t x y‖ + ‖measureHeatConvolution volume E E t x y‖ +
        ‖measureHeatResidualTail volume E 2 t x y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ N/Real.sqrt t + (2*N*C*Real.pi)/Real.sqrt t + (8*Real.pi^2*C^3)/Real.sqrt t :=
      add_le_add (add_le_add he (hconv.trans hmid)) htail
    _ = _ := by ring

end ArithCoh.Archimedean
