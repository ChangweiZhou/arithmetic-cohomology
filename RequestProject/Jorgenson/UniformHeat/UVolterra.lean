module

public import RequestProject.Jorgenson.UniformHeat.ULocal
public import RequestProject.Archimedean.ChartHeatFirstCutoffCommutatorComparison
public import RequestProject.Archimedean.ChartHeatFirstCutoffCommutatorRescaling
public import RequestProject.Archimedean.ChartHeatLocalCorrectedUnitComparison
public import RequestProject.Archimedean.ChartHeatLocalFullVolterraTail
public import RequestProject.Archimedean.ChartHeatLocalizedUnitEnvelopes
public import RequestProject.Archimedean.ChartHeatNestedDiskCutoffCommutatorComparison
public import RequestProject.Archimedean.ChartHeatSecondCutoffCommutatorComparison
public import RequestProject.Archimedean.ChartHeatSecondCutoffCommutatorRescaling

/-!
Uniform localized Volterra tail and cutoff-commutator bounds for plane families.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

theorem exists_uniform_mulH_weight_bounds {Ω : Opens ℂ} (Fm : UniformHeat.PlaneFamily Ω)
    {H : ℂ → ℝ} (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ a > 0, ∃ b, a ≤ b ∧ ∀ υ ∈ Icc (0 : ℝ) 1, ∀ z ∈ K,
      a ≤ Fm.A υ z * H z ∧ Fm.A υ z * H z ≤ b := by
  obtain ⟨a₁, ha₁, b₁, hab₁, h₁⟩ := Fm.exists_uniform_weight_bounds hK hKΩ
  obtain ⟨a₂, ha₂, b₂, hab₂, h₂⟩ := exists_positive_chart_weight_bounds hH.continuousOn hHpos hK hKΩ
  refine ⟨a₁ * a₂, mul_pos ha₁ ha₂, b₁ * b₂, mul_le_mul hab₁ hab₂ ha₂.le (ha₁.trans_le hab₁).le,
    fun υ hυ z hz => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (h₁ υ hυ z hz).1 (h₂ z hz).1 ha₂.le (ha₁.trans_le (h₁ υ hυ z hz).1).le
  · exact mul_le_mul (h₁ υ hυ z hz).2 (h₂ z hz).2 (ha₂.trans_le (h₂ z hz).1).le
      (ha₁.trans_le ((h₁ υ hυ z hz).1.trans (h₁ υ hυ z hz).2)).le



theorem exists_uniform_LocalFullVolterraTailBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ M ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ t > 0, t ≤ τ → ∀ x y : ℂ,
      Summable (fun n => measureHeatParametrixTerm volume
        (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
        (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) n t x y) ∧
      ‖measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
          (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t x y -
        (chartHeatLocalizedFirstKernel (Fm.A υ) ψ t x y -
          measureHeatConvolution volume (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t x y +
          measureHeatConvolution volume (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution volume
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)) t x y)‖ ≤
        M * Real.sqrt t := by
  obtain ⟨B, hB, C, hC, hU0⟩ :=
    exists_uniform_LocalResidualComparisonEnvelopes H Fm hH hHpos ψ hψ
  let d : ℝ := 4 * Real.pi * (C+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let τ : ℝ := min 1 ((d⁻¹)^2)
  have hτ : 0 < τ := by
    change 0 < min (1 : ℝ) ((d⁻¹)^2)
    exact lt_min zero_lt_one (sq_pos_of_pos (inv_pos.mpr hd))
  refine ⟨τ,hτ,min_le_left _ _,32*Real.pi^2*B*C^3,by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  obtain ⟨hQ, hU, hF, hD⟩ := hU0 υ hυ
  set A := Fm.A υ with hAdef
  have hE : MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile C 0) 1 := by
    have hp : heatResidualProfile C 0 = fun t => C / Real.sqrt t := by
      funext t
      simp only [heatResidualProfile, pow_zero, mul_one]
    rw [hp]
    exact hF
  intro t ht htτ x y
  have ht1 : t ≤ 1 := htτ.trans (min_le_left _ _)
  have htsq : t ≤ (d⁻¹)^2 := htτ.trans (min_le_right _ _)
  have hsqrt : Real.sqrt t ≤ d⁻¹ :=
    (Real.sqrt_le_iff).2 ⟨(inv_pos.mpr hd).le,htsq⟩
  have hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2 := by
    calc
      _ ≤ (2*Real.pi*C)*d⁻¹ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (2*Real.pi*C)/d := by rw [div_eq_mul_inv]
      _ ≤ 1/2 := by
        apply (div_le_iff₀ hd).2
        dsimp [d]
        nlinarith [Real.pi_pos]
  have hsmall : 2*Real.pi*C*Real.sqrt t < 1 :=
    hhalf.trans_lt (by norm_num)
  refine ⟨summable_measureHeatParametrixTerm volume hB hC hQ hE ht ht1 hsmall x y,?_⟩
  rw [measureHeatCorrectedKernel_eq_three_sub_tail volume hB hC hQ hE ht ht1 hsmall]
  have hnorm : ∀ a b : ℂ, ‖a-b-a‖ = ‖b‖ := by
    intro a b
    have he : a-b-a = -b := by ring
    rw [he,norm_neg]
  rw [hnorm]
  exact norm_measureHeatParametrixTail_two_le volume hB hC hQ hE ht ht1 hhalf x y



theorem exists_uniform_LocalizedUnitEnvelopes {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ x ∈ Ω, 0 < H x)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ B ≥ 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1),
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
          (fun _ => B) 1 ∧
        MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ)
          (fun t => C / Real.sqrt t) 1 := by
  obtain ⟨α, hα, β, hαβ, hAb⟩ := Fm.exists_uniform_weight_bounds ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨D, hD, c, hc, hRb⟩ := exists_uniform_chartCompactUnitResidual_gaussian_bound
     H Fm hH hHpos ψ.hasCompactSupport ψ.tsupport_subset
  have hβ : 0 < β := hα.trans_le hαβ
  let B₀ := β / Real.pi
  let C₀ := 2 * D * c / Real.pi
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hψmul (x y : ℂ) : |ψ x * ψ y| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul
        (by simpa only [Real.norm_eq_abs] using hψ x)
        (by simpa only [Real.norm_eq_abs] using hψ y) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one _
  refine ⟨(1 + Real.pi / α) * B₀, by positivity,
    (1 + Real.pi / c) * C₀, by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hAb := hAb υ hυ
  have hRb := hRb υ hυ
  set A := Fm.A υ with hAdef
  have hQbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℂ) :
      ‖chartHeatLocalizedFirstKernel A ψ t x y‖ ≤
        B₀ / t * Real.exp (-α * ‖x-y‖ ^ 2 / t) := by
    by_cases hx : ψ x = 0
    · simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
        hx, zero_mul, Complex.ofReal_zero, norm_zero]
      positivity
    by_cases hy : ψ y = 0
    · simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
        hy, mul_zero, zero_mul, Complex.ofReal_zero, norm_zero]
      positivity
    have hxS : x ∈ tsupport ψ := subset_closure hx
    have hyS : y ∈ tsupport ψ := subset_closure hy
    have hG := chartFrozenHeatGaussian_nonneg (hApos y (ψ.tsupport_subset hyS)) ht (x-y)
    calc
      _ = |ψ x * ψ y| * chartFrozenHeatGaussian (A y) t (x-y) := by
        simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
      _ ≤ 1 * chartFrozenHeatGaussian (A y) t (x-y) :=
        mul_le_mul_of_nonneg_right (hψmul x y) hG
      _ = chartFrozenHeatGaussian (A y) t (x-y) := one_mul _
      _ ≤ (β / α) * chartFrozenHeatGaussian α t (x-y) :=
        chartFrozenHeatGaussian_mono_bound hα ht (hAb y hyS).1 (hAb y hyS).2 (x-y)
      _ = _ := by
        unfold chartFrozenHeatGaussian
        have he : -(α / t) * ‖x-y‖ ^ 2 = -α * ‖x-y‖ ^ 2 / t := by ring
        rw [he]
        dsimp only [B₀]
        field_simp [hα.ne', ht.ne', Real.pi_ne_zero]
        <;> ring
  have hRbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℂ) :
      ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ ≤
        (C₀ / Real.sqrt t) / t * Real.exp (-c * ‖x-y‖ ^ 2 / t) := by
    by_cases hx : ψ x = 0
    · simp only [chartHeatLocalizedUnitResidual, if_pos ht, hx, zero_mul,
        Complex.ofReal_zero, norm_zero]
      positivity
    by_cases hy : ψ y = 0
    · simp only [chartHeatLocalizedUnitResidual, if_pos ht, hy, mul_zero,
        Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    have hxS : x ∈ tsupport ψ := subset_closure hx
    have hyS : y ∈ tsupport ψ := subset_closure hy
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hsq1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hinv : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hsq).mpr (by simpa only [one_mul] using hsq1)
    have htime : 1 + 1 / Real.sqrt t ≤ 2 / Real.sqrt t := by
      have htwo : 2 / Real.sqrt t = 1 / Real.sqrt t + 1 / Real.sqrt t := by ring
      rw [htwo]
      linarith only [hinv]
    calc
      _ = |ψ x * ψ y| *
          ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ := by
        simp only [chartHeatLocalizedUnitResidual, if_pos ht, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ :=
        mul_le_mul_of_nonneg_right (hψmul x y) (norm_nonneg _)
      _ = ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ := one_mul _
      _ ≤ D * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x-y) := hRb t ht x hxS y hyS
      _ ≤ D * (2 / Real.sqrt t) * chartFrozenHeatGaussian c t (x-y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hD.le)
          (chartFrozenHeatGaussian_nonneg hc ht (x-y))
      _ = _ := by
        unfold chartFrozenHeatGaussian
        have he : -(c / t) * ‖x-y‖ ^ 2 = -c * ‖x-y‖ ^ 2 / t := by ring
        rw [he]
        dsimp only [C₀]
        ring
  have hQ := chartHeatGaussianPlaneKernelEnvelope (T := 1) hα
    (measurable_chartHeatLocalizedFirstKernel A hA.continuousOn ψ)
    (fun _ _ _ => hB₀) hQbound
  have hR := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC₀ (Real.sqrt_nonneg t)) hRbound
  refine ⟨hQ, ?_⟩
  simpa only [div_eq_mul_inv, mul_assoc] using hR



theorem exists_uniform_FirstCutoffCommutatorRescaledBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ B > 0, ∃ C > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ ε > 0, ε ≤ 1 →
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x p : ℂ,
        ‖chartHeatFirstCutoffCommutatorRescaledDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ε x (v,p)‖ ≤
          (B*C/ε)*chartHeatFirstGaussianMajorant c (v,p) := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_uniform_LocalResidualComparisonBounds H Fm hH hHpos ψ hψ
  refine ⟨c,hc,B,hB,C,hC, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro ε hε hε1 v hv x p
  exact chartHeatFirstCutoffCommutatorRescaledDensity_norm_le A H hA hH hApos hHpos ψ hB.le
    (fun t ht ht1 y z => (hbound t ht ht1 y z).1)
    (fun t ht ht1 y z => (hbound t ht ht1 y z).2.2.2) hε hε1 hv x p



theorem exists_uniform_FirstCutoffCommutatorIntegralBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ ε > 0, ε ≤ 1 →
        Integrable (chartHeatFirstCutoffCommutatorRescaledDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ε x)
          chartHeatFirstUnitProductMeasure ∧
        ‖∫ z, chartHeatFirstCutoffCommutatorRescaledDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ε x z
          ∂chartHeatFirstUnitProductMeasure‖ ≤ K*ε := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_uniform_FirstCutoffCommutatorRescaledBound H Fm hH hHpos ψ hψ
  let N := B*C*(8/(c^2*d^4))
  let M := ∫ z, chartHeatFirstGaussianMajorant (c/2) z ∂chartHeatFirstUnitProductMeasure
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N*M,mul_nonneg hN hM, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hflat ε hε hε1
  have hm : AEStronglyMeasurable
      (chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x)
      chartHeatFirstUnitProductMeasure :=
    (measurable_chartHeatFirstCutoffCommutatorRescaledDensity
      A H hA hH hApos hHpos ψ ε x).aestronglyMeasurable
  have hi := (integrable_chartHeatFirstGaussianMajorant (half_pos hc)).const_mul (N*ε)
  have hae : ∀ᵐ z : ℝ × ℂ ∂chartHeatFirstUnitProductMeasure,
      z.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hb : ∀ᵐ z : ℝ × ℂ ∂chartHeatFirstUnitProductMeasure,
      ‖chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z‖ ≤
        (N*ε)*chartHeatFirstGaussianMajorant (c/2) z := by
    filter_upwards [hae] with z hz
    rcases z with ⟨v,p⟩
    by_cases hzero : chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x (v,p) = 0
    · rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
    · have hoff := chartHeatFirstCutoffCommutatorRescaledDensity_nonzero_distance
        A H hA hH hApos hHpos ψ hflat hε hz.1 p hzero
      have htail := chartHeatFirstGaussianMajorant_tail hc hd hε hz p hoff
      have hfactor := chartHeatGaussianCutoffTail_div_le_linear hc hd hε hε1
      calc
        _ ≤ (B*C/ε)*chartHeatFirstGaussianMajorant c (v,p) := hbound ε hε hε1 v hz x p
        _ ≤ (B*C/ε)*(Real.exp (-(c/2)*(d/ε)^2)*chartHeatFirstGaussianMajorant (c/2) (v,p)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (B*C*(Real.exp (-(c/2)*(d/ε)^2)/ε))*chartHeatFirstGaussianMajorant (c/2) (v,p) := by ring
        _ ≤ (B*C*((8/(c^2*d^4))*ε))*chartHeatFirstGaussianMajorant (c/2) (v,p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor (mul_nonneg hB.le hC.le)) (norm_nonneg _)
        _ = _ := by dsimp [N]; ring
  have herr := hi.mono' hm hb
  refine ⟨herr,?_⟩
  calc
    _ ≤ ∫ z, ‖chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z‖
        ∂chartHeatFirstUnitProductMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (N*ε)*chartHeatFirstGaussianMajorant (c/2) z ∂chartHeatFirstUnitProductMeasure :=
      integral_mono_ae herr.norm hi hb
    _ = (N*ε)*M := integral_const_mul _ _
    _ = _ := by ring



theorem exists_uniform_FirstCutoffCommutatorComparisonBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ t > 0, t ≤ 1 →
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ) t x x‖ ≤ K*Real.sqrt t := by
  obtain ⟨K,hK,hbound⟩ :=
    exists_uniform_FirstCutoffCommutatorIntegralBound H Fm hH hHpos ψ hψ hd
  refine ⟨K,hK, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hflat t ht ht1
  have hε : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hε1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  obtain ⟨hi,hb⟩ := hbound x hflat (Real.sqrt t) hε hε1
  have he := chartHeatFirstCutoffCommutatorComparison_eq_rescaled
    A H hA hH hApos hHpos ψ hψ hε hε1 x
  rw [Real.sq_sqrt ht.le] at he
  rw [he, ← integral_prod _ hi]
  exact hb



theorem exists_uniform_SecondCutoffCommutatorRescaledBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ D ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ ε > 0, ε ≤ 1 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ x p q : ℂ,
        ‖chartHeatSecondCutoffCommutatorRescaledDensity
          (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ε x ((s,r),(p,q))‖ ≤
          D*chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_uniform_LocalResidualComparisonBounds H Fm hH hHpos ψ hψ
  refine ⟨c,hc,2*B*C^2,by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro ε hε hε1 s hs r hr x p q
  exact chartHeatSecondCutoffCommutatorRescaledDensity_norm_le A H hA hH hApos hHpos ψ hB.le hC.le
    (fun t ht ht1 y z => (hbound t ht ht1 y z).1)
    (fun t ht ht1 y z => (hbound t ht ht1 y z).2.2.1)
    (fun t ht ht1 y z => (hbound t ht ht1 y z).2.1) hε hε1 hs hr x p q



theorem exists_uniform_SecondCutoffCommutatorIntegralBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ ε > 0, ε ≤ 1 →
        Integrable (chartHeatSecondCutoffCommutatorRescaledDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ε x)
          chartHeatSecondUnitProductMeasure ∧
        ‖∫ z, chartHeatSecondCutoffCommutatorRescaledDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ε x z
          ∂chartHeatSecondUnitProductMeasure‖ ≤ K*ε := by
  obtain ⟨c,hc,D,hD,hbound⟩ :=
    exists_uniform_SecondCutoffCommutatorRescaledBound H Fm hH hHpos ψ hψ
  let N := D*(2/(c*d^2))
  let M := ∫ z, chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N*M,mul_nonneg hN hM, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hflat ε hε hε1
  have hm : AEStronglyMeasurable
      (chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x)
      chartHeatSecondUnitProductMeasure :=
    (measurable_chartHeatSecondCutoffCommutatorRescaledDensity
      A H hA hH hApos hHpos ψ ε x).aestronglyMeasurable
  have hi := (integrable_chartHeatSecondGaussianMajorant (half_pos hc)).const_mul (N*ε)
  have hb : ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      ‖chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z‖ ≤
        (N*ε)*chartHeatSecondGaussianMajorant (c/2) z := by
    filter_upwards [chartHeatSecondUnitProductMeasure_ae_times] with z hz
    rcases z with ⟨⟨s,r⟩,⟨p,q⟩⟩
    by_cases hrs : r < s
    · have hr : r ∈ Ioo (0 : ℝ) s := ⟨hz.2.1,hrs⟩
      by_cases hzero : chartHeatSecondCutoffCommutatorRescaledDensity
          A H hA hH hApos hHpos ψ ε x ((s,r),(p,q)) = 0
      · rw [hzero,norm_zero]
        exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
      · have hoff := chartHeatSecondCutoffCommutatorRescaledDensity_nonzero_distance
          A H hA hH hApos hHpos ψ hflat hε hr p q hzero
        have htail := chartHeatSecondGaussianMajorant_tail hc hd hε hz.1 hr p q hoff
        have hfactor := chartHeatSecondGaussianTail_factor_le hc hd hε hε1
        calc
          _ ≤ D*chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := hbound ε hε hε1 s hz.1 r hr x p q
          _ ≤ D*(Real.exp (-(c/2)*(d/ε)^2)*chartHeatSecondGaussianMajorant (c/2) ((s,r),(p,q))) :=
            mul_le_mul_of_nonneg_left htail hD
          _ ≤ D*((2/(c*d^2)*ε)*chartHeatSecondGaussianMajorant (c/2) ((s,r),(p,q))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)) hD
          _ = _ := by dsimp [N]; ring
    · simp only [chartHeatSecondCutoffCommutatorRescaledDensity,if_neg hrs,norm_zero]
      exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
  have herr := hi.mono' hm hb
  refine ⟨herr,?_⟩
  calc
    _ ≤ ∫ z, ‖chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z‖
        ∂chartHeatSecondUnitProductMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (N*ε)*chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure :=
      integral_mono_ae herr.norm hi hb
    _ = (N*ε)*M := integral_const_mul _ _
    _ = _ := by ring



theorem exists_uniform_SecondCutoffCommutatorComparisonBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ t > 0, t ≤ 1 →
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ) (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ)) t x x‖ ≤
          K*Real.sqrt t := by
  obtain ⟨K,hK,hbound⟩ :=
    exists_uniform_SecondCutoffCommutatorIntegralBound H Fm hH hHpos ψ hψ hd
  refine ⟨K,hK, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hflat t ht ht1
  have hε : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hε1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  obtain ⟨hi,hb⟩ := hbound x hflat (Real.sqrt t) hε hε1
  have he := chartHeatSecondCutoffCommutatorComparison_eq_rescaled
    A H hA hH hApos hHpos ψ hψ hε hε1 x hi
  rw [Real.sq_sqrt ht.le] at he
  rw [he]
  exact hb



theorem exists_uniform_RetainedFullUnitComparisonBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x : ℂ, (∀ z ∈ ball x d, ψ z = 1) → ∀ t > 0, t ≤ 1 →
      ‖(chartHeatLocalizedFirstKernel (Fm.A υ) ψ t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t x x +
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)) t x x) -
        (chartHeatLocalizedFirstKernel (Fm.A υ) ψ t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ) t x x +
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ) (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ)) t x x)‖ ≤
        C*Real.sqrt t := by
  obtain ⟨C₁,hC₁,hfirst⟩ :=
    exists_uniform_FirstCutoffCommutatorComparisonBound H Fm hH hHpos ψ hψ hd
  obtain ⟨C₂,hC₂,hsecond⟩ :=
    exists_uniform_SecondCutoffCommutatorComparisonBound H Fm hH hHpos ψ hψ hd
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hfirst := hfirst υ hυ
  have hsecond := hsecond υ hυ
  set A := Fm.A υ with hAdef
  intro x hflat t ht ht1
  have hnorm (a b c d e : ℂ) : ‖(a-b+c)-(a-d+e)‖ ≤ ‖b-d‖+‖c-e‖ := by
    have he : (a-b+c)-(a-d+e) = -(b-d)+(c-e) := by ring
    rw [he]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  calc
    _ ≤ _ := hnorm _ _ _ _ _
    _ ≤ C₁*Real.sqrt t+C₂*Real.sqrt t :=
      add_le_add (hfirst x hflat t ht ht1) (hsecond x hflat t ht ht1)
    _ = _ := by ring



theorem exists_uniform_LocalCorrectedUnitComparison {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {d : ℝ} (hd : 0 < d)
    (hflat : ∀ x ∈ K, ∀ z ∈ ball x d, ψ z = 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ K, ∀ t > 0, t ≤ τ →
      ‖chartHeatLocalCorrectedDiagonal (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ t x -
        chartHeatRetainedUnitDiagonal (Fm.A υ) H ψ t x‖ ≤ C * Real.sqrt t := by
  obtain ⟨τ,hτ,hτ1,M,hM,htail⟩ :=
    exists_uniform_LocalFullVolterraTailBound H Fm hH hHpos ψ hψ
  obtain ⟨N,hN,hcompare⟩ :=
    exists_uniform_RetainedFullUnitComparisonBound H Fm hH hHpos ψ hψ hd
  obtain ⟨a,ha,b,hab,hweights⟩ := exists_uniform_mulH_weight_bounds Fm hH hHpos hK hKΩ
  refine ⟨τ,hτ,hτ1,(M+N)/a,by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have htail := htail υ hυ
  have hcompare := hcompare υ hυ
  have hweights := hweights υ hυ
  set A := Fm.A υ with hAdef
  intro x hx t ht htτ
  have ht1 : t ≤ 1 := htτ.trans hτ1
  have hψx : ψ x = 1 := hflat x hx x (mem_ball_self hd)
  have hw : ‖(((A x*H x : ℝ) : ℂ)⁻¹)‖ ≤ a⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (hApos x (hKΩ hx)) (hHpos x (hKΩ hx)))]
    simpa only [one_div] using one_div_le_one_div_of_le ha (hweights x hx).1
  have hraw := (norm_sub_le_norm_sub_add_norm_sub
    (measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x)
    (chartHeatLocalizedFirstKernel A ψ t x x -
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x +
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) t x x)
    (chartHeatLocalizedFirstKernel A ψ t x x -
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedUnitResidual A H ψ) t x x +
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x)).trans
      (add_le_add (htail t ht htτ x x).2 (hcompare x (hflat x hx) t ht ht1))
  rw [chartHeatRetainedUnitDiagonal_eq_localized_convolutions A H hA hH hApos hHpos
    ψ hψ (hKΩ hx) hψx ht ht1]
  unfold chartHeatLocalCorrectedDiagonal
  rw [← mul_sub, norm_mul]
  calc
    _ ≤ a⁻¹ * (M*Real.sqrt t + N*Real.sqrt t) :=
      mul_le_mul hw hraw (norm_nonneg _) (inv_nonneg.mpr ha.le)
    _ = ((M+N)/a)*Real.sqrt t := by ring

end ArithCoh.Archimedean
