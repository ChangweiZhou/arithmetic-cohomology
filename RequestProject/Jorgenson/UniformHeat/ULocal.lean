module

public import RequestProject.Jorgenson.UniformHeat.USecond
public import RequestProject.Jorgenson.UniformHeat.PlaneEnvelopes
public import RequestProject.Archimedean.ChartCompactUnitResidualBound
public import RequestProject.Archimedean.ChartHeatLocalizedUnitGaussianBounds
public import RequestProject.Archimedean.ChartHeatLocalizedFullResidual
public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds
public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds

/-!
Uniform localized residual envelopes for plane families.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

theorem exists_uniform_chartCompactResidualCoefficientBounds {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ x ∈ Ω, 0 < H x) (θ : 𝓓(Ω, ℂ)) {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ α > 0, ∃ M > 0, ∀ υ ∈ Icc (0 : ℝ) 1,
      ChartCompactResidualCoefficientBounds (Fm.A υ) H θ S α M :=
  UniformHeat.exists_uniform_residualCoefficientBounds Fm H hH hHpos θ hS hsub

theorem exists_uniform_chartCompactResidualKernel_gaussian_bound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ x ∈ Ω, 0 < H x) (θ χ : 𝓓(Ω, ℂ)) (hχ : ∀ y, ‖χ y‖ ≤ 1) :
    ∃ B > 0, ∃ c > 0, ∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ t > 0, ∀ x y,
      ‖chartCompactResidualKernel (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos θ χ t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) :=
  UniformHeat.exists_uniform_compactResidualKernel_gaussian_bound Fm H hH hHpos θ χ hχ



theorem exists_uniform_chartCompactUnitResidual_gaussian_bound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ x ∈ Ω, 0 < H x)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ B > 0, ∃ c > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ t > 0, ∀ x ∈ S, ∀ y ∈ S,
      ‖(((Fm.A υ) y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual (Fm.A υ) H (fun _ => 1) t x y‖ ≤
        B * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian c t (x - y) := by
  obtain ⟨α, hα, M, hM, hb⟩ :=
    exists_uniform_chartCompactResidualCoefficientBounds H Fm hH hHpos (0 : 𝓓(Ω, ℂ)) hS hsub
  let C : ℝ := ((M ^ 2 + M ^ 3) + M ^ 3) *
    (2 * M / α * chartHeatGaussianPolynomialConstant α 3)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (chartHeatGaussianPolynomialConstant_nonneg hα 3))
  refine ⟨C + 1, by positivity, α / 2, half_pos hα, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hb := hb υ hυ
  set A := Fm.A υ with hAdef
  intro t ht x hx y hy
  have hraw := chartCutoffFrozenHeatResidual_one_density_norm_le A H ht hM.le x y
    (hApos x (hsub hx)) (hHpos x (hsub hx))
    (hApos y (hsub hy)) (hHpos y (hsub hy))
    (hH.contDiffAt (Ω.isOpen.mem_nhds (hsub hx)))
    (hb.inverse_upper x hx) (hb.metric_upper y hy)
    (hb.metric_lipschitz x hx y hy) (hb.logDerivative_upper x hx)
  have hg := chartFrozenHeatGaussian_residual_polynomial_bound hα ht
    (hb.metric_lower y hy) (hb.metric_upper y hy)
    (show 0 ≤ (0 : ℝ) from le_rfl) (show 0 ≤ M ^ 2 + M ^ 3 by positivity)
    (show 0 ≤ M ^ 3 by positivity) (x - y)
  have hpoly :
      (M ^ 3 * ‖x - y‖ ^ 3 / t ^ 2 + (M ^ 2 + M ^ 3) * ‖x - y‖ / t) *
        chartFrozenHeatGaussian (A y) t (x - y) ≤
      C * (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t (x - y) := by
    convert hg using 1 <;> dsimp [C] <;> ring
  exact (hraw.trans hpoly).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (chartFrozenHeatGaussian_nonneg (half_pos hα) ht (x - y)))



theorem exists_uniform_LocalizedUnitGaussianBounds {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ x ∈ Ω, 0 < H x)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ∃ a > 0, ∃ B > 0, ∃ c > 0, ∃ C > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1),
      ∀ t > 0, t ≤ 1 → ∀ x y : ℂ,
        ‖chartHeatLocalizedFirstKernel (Fm.A υ) ψ t x y‖ ≤
          B / t * Real.exp (-a * ‖x-y‖^2 / t) ∧
        ‖chartHeatLocalizedUnitResidual (Fm.A υ) H ψ t x y‖ ≤
          (C / Real.sqrt t) / t * Real.exp (-c * ‖x-y‖^2 / t) := by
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
  refine ⟨α,hα,B₀,by dsimp [B₀]; positivity,c,hc,C₀,by dsimp [C₀]; positivity, fun υ hυ => ?_⟩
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
  intro t ht ht1 x y
  exact ⟨hQbound t ht ht1 x y,hRbound t ht ht1 x y⟩



theorem exists_uniform_LocalizedFullResidualGaussianBound {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ C > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ t > 0, t ≤ 1 → ∀ x y : ℂ,
      ‖chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ t x y‖ ≤
        (C / Real.sqrt t) / t * Real.exp (-c * ‖x-y‖^2 / t) := by
  obtain ⟨B,hB,c,hc,hbound⟩ := exists_uniform_chartCompactResidualKernel_gaussian_bound
     H Fm hH hHpos (postcompComplex ψ) (postcompComplex ψ)
    (fun z => by simpa only [postcompComplex_norm] using hψ z)
  refine ⟨c,hc,2*B*c/Real.pi,by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro t ht ht1 x y
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hinv : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hsqrt).mpr (by simpa only [one_mul] using hsqrt1)
  have htime : 1 + 1 / Real.sqrt t ≤ 2 / Real.sqrt t := by
    have he : 2 / Real.sqrt t = 1 / Real.sqrt t + 1 / Real.sqrt t := by ring
    rw [he]
    linarith only [hinv]
  calc
    _ ≤ B*(1+1/Real.sqrt t)*chartFrozenHeatGaussian c t (x-y) := hbound t ht x y
    _ ≤ B*(2/Real.sqrt t)*chartFrozenHeatGaussian c t (x-y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime hB.le)
        (chartFrozenHeatGaussian_nonneg hc ht (x-y))
    _ = _ := by
      unfold chartFrozenHeatGaussian
      have he : -(c/t)*‖x-y‖^2 = -c*‖x-y‖^2/t := by ring
      rw [he]
      ring



theorem exists_uniform_LocalResidualComparisonBounds {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ B > 0, ∃ C > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ t > 0, t ≤ 1 → ∀ x y : ℂ,
      ‖chartHeatLocalizedFirstKernel (Fm.A υ) ψ t x y‖ ≤
        B/t*Real.exp (-c*‖x-y‖^2/t) ∧
      ‖chartHeatLocalizedUnitResidual (Fm.A υ) H ψ t x y‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) ∧
      ‖chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ t x y‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) ∧
      ‖chartHeatLocalizedCutoffCommutator (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ t x y‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) := by
  obtain ⟨a,ha,B,hB,cU,hcU,CU,hCU,hunit⟩ :=
    exists_uniform_LocalizedUnitGaussianBounds H Fm hH hHpos ψ hψ
  obtain ⟨cF,hcF,CF,hCF,hfull⟩ :=
    exists_uniform_LocalizedFullResidualGaussianBound H Fm hH hHpos ψ hψ
  let c := min a (min cU cF)
  have hc : 0 < c := lt_min ha (lt_min hcU hcF)
  have hca : c ≤ a := min_le_left _ _
  have hcU' : c ≤ cU := (min_le_right _ _).trans (min_le_left _ _)
  have hcF' : c ≤ cF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,B,hB,CU+CF,add_pos hCU hCF, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hunit := hunit υ hυ
  have hfull := hfull υ hυ
  set A := Fm.A υ with hAdef
  intro t ht ht1 x y
  let J := (1/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ ≤ CU*J := by
    calc
      _ ≤ (CU/Real.sqrt t)/t*Real.exp (-cU*‖x-y‖^2/t) := (hunit t ht ht1 x y).2
      _ ≤ (CU/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) :=
        mul_le_mul_of_nonneg_left (chartHeatGaussian_exp_rate_mono hcU' ht (x-y)) (by positivity)
      _ = _ := by dsimp [J]; ring
  have hF : ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y‖ ≤ CF*J := by
    calc
      _ ≤ (CF/Real.sqrt t)/t*Real.exp (-cF*‖x-y‖^2/t) := hfull t ht ht1 x y
      _ ≤ (CF/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) :=
        mul_le_mul_of_nonneg_left (chartHeatGaussian_exp_rate_mono hcF' ht (x-y)) (by positivity)
      _ = _ := by dsimp [J]; ring
  have hscale : (CU+CF)*J = ((CU+CF)/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) := by
    dsimp [J]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · exact (hunit t ht ht1 x y).1.trans
      (mul_le_mul_of_nonneg_left (chartHeatGaussian_exp_rate_mono hca ht (x-y)) (by positivity))
  · rw [← hscale]
    exact hU.trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
  · rw [← hscale]
    exact hF.trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
  · rw [← hscale]
    calc
      _ ≤ ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y‖ +
          ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ := norm_sub_le _ _
      _ ≤ CF*J+CU*J := add_le_add hF hU
      _ = _ := by ring



theorem exists_uniform_LocalResidualComparisonEnvelopes {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ B ≥ 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1),
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
        (fun _ => B) 1 ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ)
        (fun t => C/Real.sqrt t) 1 ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ)
        (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) (fun t => C/Real.sqrt t) 1 ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ)
        (chartHeatLocalizedCutoffCommutator (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) (fun t => C/Real.sqrt t) 1 := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_uniform_LocalResidualComparisonBounds H Fm hH hHpos ψ hψ
  refine ⟨(1+Real.pi/c)*B,by positivity,(1+Real.pi/c)*C,by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  have hQ := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedFirstKernel A hA.continuousOn ψ)
    (fun _ _ _ => hB.le) (fun t ht ht1 x y => (hbound t ht ht1 x y).1)
  have hU := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC.le (Real.sqrt_nonneg t))
    (fun t ht ht1 x y => (hbound t ht ht1 x y).2.1)
  have hF := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC.le (Real.sqrt_nonneg t))
    (fun t ht ht1 x y => (hbound t ht ht1 x y).2.2.1)
  have hD := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC.le (Real.sqrt_nonneg t))
    (fun t ht ht1 x y => (hbound t ht ht1 x y).2.2.2)
  refine ⟨hQ, ?_, ?_, ?_⟩
  · simpa only [div_eq_mul_inv,mul_assoc] using hU
  · simpa only [div_eq_mul_inv,mul_assoc] using hF
  · simpa only [div_eq_mul_inv,mul_assoc] using hD

end ArithCoh.Archimedean
