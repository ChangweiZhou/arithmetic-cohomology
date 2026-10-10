module

public import RequestProject.Archimedean.ChartHeatSecondCutoffCommutatorRescaling
public import RequestProject.Archimedean.ChartHeatSecondIntegralRescaling
public import RequestProject.Archimedean.ChartHeatSecondCutoffMeasurability
public import RequestProject.Archimedean.HeatKernelSecondFubini

/-! The genuine second differential-cutoff comparison, with both source
density factors and right-associated convolutions. All product integrability
and changes of integration order are derived from the actual envelopes. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem measurable_chartHeatSecondCutoffCommutatorRescaledDensity {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ε : ℝ) (x : ℂ) :
    Measurable (chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x) := by
  have hQ := (measurable_chartHeatLocalizedFirstKernel A hA.continuousOn ψ).comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ε^2*(1-z.1.1),x,x+ε • z.2.1)) from by fun_prop)
  have hF1 := (measurable_chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ).comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ε^2*(z.1.1-z.1.2),x+ε • z.2.1,x+ε • z.2.2)) from by fun_prop)
  have hF2 := (measurable_chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ).comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ε^2*z.1.2,x+ε • z.2.2,x)) from by fun_prop)
  have hU1 := (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ).comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ε^2*(z.1.1-z.1.2),x+ε • z.2.1,x+ε • z.2.2)) from by fun_prop)
  have hU2 := (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ).comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ε^2*z.1.2,x+ε • z.2.2,x)) from by fun_prop)
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    ((hQ.mul ((hF1.mul hF2).sub (hU1.mul hU2))).const_smul (ε^8)) measurable_const

theorem exists_chartHeatSecondCutoffCommutatorIntegralBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0, ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ ε > 0, ε ≤ 1 →
        Integrable (chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x)
          chartHeatSecondUnitProductMeasure ∧
        ‖∫ z, chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z
          ∂chartHeatSecondUnitProductMeasure‖ ≤ K*ε := by
  obtain ⟨c,hc,D,hD,hbound⟩ :=
    exists_chartHeatSecondCutoffCommutatorRescaledBound A H hA hH hApos hHpos ψ hψ
  let N := D*(2/(c*d^2))
  let M := ∫ z, chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N*M,mul_nonneg hN hM,?_⟩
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

theorem chartHeatSecond_maskedProduct_integral_eq_nested
    (f : ℝ → ℝ → ℂ → ℂ → ℂ) (t : ℝ)
    (hi : Integrable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      if z.1.2 < z.1.1 then f z.1.1 z.1.2 z.2.1 z.2.2 else 0)
      (((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) t))).prod
        ((volume : Measure ℂ).prod volume))) :
    (∫ z : (ℝ × ℝ) × (ℂ × ℂ),
      (if z.1.2 < z.1.1 then f z.1.1 z.1.2 z.2.1 z.2.2 else 0)
      ∂(((volume.restrict (Ioo (0 : ℝ) t)).prod (volume.restrict (Ioo (0 : ℝ) t))).prod
        ((volume : Measure ℂ).prod volume))) =
      ∫ s in Ioo (0 : ℝ) t, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ, f s r p q := by
  have hslice := Measure.ae_ae_of_ae_prod hi.prod_right_ae
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hslice,ae_restrict_mem measurableSet_Ioo] with s hs hsT
  calc
    _ = ∫ r in Ioo (0 : ℝ) t, if r < s then (∫ p : ℂ, ∫ q : ℂ, f s r p q) else 0 := by
      apply integral_congr_ae
      filter_upwards [hs] with r hr
      by_cases hrs : r < s
      · simp only [if_pos hrs] at hr ⊢
        exact integral_prod _ hr
      · simp only [if_neg hrs,integral_zero]
    _ = _ := heatTimeTriangle_row_eq (fun s r => ∫ p : ℂ, ∫ q : ℂ, f s r p q) t s hsT

theorem chartHeatSecondCutoffCommutatorComparison_eq_rescaled {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℂ)
    (hi : Integrable (chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x)
      chartHeatSecondUnitProductMeasure) :
    measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) (ε^2) x x -
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) (ε^2) x x =
      ∫ z, chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z
        ∂chartHeatSecondUnitProductMeasure := by
  obtain ⟨B,hB,C,hC,hQ,hU,hF,hJ⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  have hε2 : ε^2 ≤ 1 := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  let Q := chartHeatLocalizedFirstKernel A ψ
  let F := chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
  let U := chartHeatLocalizedUnitResidual A H ψ
  let f : ℝ → ℝ → ℂ → ℂ → ℂ := fun s r z y =>
    Q (ε^2-s) x z * (F (s-r) z y * F r y x - U (s-r) z y * U r y x)
  let P : (ℝ × ℝ) × (ℂ × ℂ) → ℂ := fun z =>
    if z.1.2 < z.1.1 then f z.1.1 z.1.2 z.2.1 z.2.2 else 0
  have hP : P = fun z => measureHeatSecondProduct Q F (ε^2) x x z -
      measureHeatSecondProduct Q U (ε^2) x x z := by
    funext z
    simp only [P,f,measureHeatSecondProduct]
    split_ifs <;> ring
  have hiF := integrable_measureHeatSecondProduct (volume : Measure ℂ)
    hQ hF hC (sq_pos_of_pos hε) hε2 x x
  have hiU := integrable_measureHeatSecondProduct (volume : Measure ℂ)
    hQ hU hC (sq_pos_of_pos hε) hε2 x x
  have hiP : Integrable P
      (((volume.restrict (Ioo (0 : ℝ) (ε^2))).prod (volume.restrict (Ioo (0 : ℝ) (ε^2)))).prod
        ((volume : Measure ℂ).prod volume)) := by
    rw [hP]
    exact hiF.sub hiU
  let g : ℝ → ℝ → ℂ → ℂ → ℂ := fun s r p q =>
    ε^8 • f (ε^2*s) (ε^2*r) (x+ε • p) (x+ε • q)
  have hres : chartHeatSecondCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x =
      fun z => if z.1.2 < z.1.1 then g z.1.1 z.1.2 z.2.1 z.2.2 else 0 := by
    funext z
    have hu : ε^2-ε^2*z.1.1 = ε^2*(1-z.1.1) := by ring
    have hv : ε^2*z.1.1-ε^2*z.1.2 = ε^2*(z.1.1-z.1.2) := by ring
    simp only [chartHeatSecondCutoffCommutatorRescaledDensity,g,f,Q,F,U,hu,hv]
  have hig : Integrable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      if z.1.2 < z.1.1 then g z.1.1 z.1.2 z.2.1 z.2.2 else 0)
      chartHeatSecondUnitProductMeasure := by
    rw [← hres]
    exact hi
  have heg := chartHeatSecond_maskedProduct_integral_eq_nested g 1 hig
  rw [← hres] at heg
  calc
    _ = ∫ z, P z
        ∂(((volume.restrict (Ioo (0 : ℝ) (ε^2))).prod (volume.restrict (Ioo (0 : ℝ) (ε^2)))).prod
          ((volume : Measure ℂ).prod volume)) := by
      rw [hP,integral_sub hiF hiU,
        measureHeatConvolution_second_eq_product (volume : Measure ℂ) hQ hF hC (sq_pos_of_pos hε) hε2,
        measureHeatConvolution_second_eq_product (volume : Measure ℂ) hQ hU hC (sq_pos_of_pos hε) hε2]
    _ = ∫ s in Ioo (0 : ℝ) (ε^2), ∫ r in Ioo (0 : ℝ) s, ∫ z : ℂ, ∫ y : ℂ, f s r z y :=
      chartHeatSecond_maskedProduct_integral_eq_nested f (ε^2) hiP
    _ = ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ, g s r p q :=
      chartHeatSecond_spaceTimeIntegral_rescale f hε x
    _ = _ := heg.symm

theorem exists_chartHeatSecondCutoffCommutatorComparisonBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0, ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ t > 0, t ≤ 1 →
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x‖ ≤
          K*Real.sqrt t := by
  obtain ⟨K,hK,hbound⟩ :=
    exists_chartHeatSecondCutoffCommutatorIntegralBound A H hA hH hApos hHpos ψ hψ hd
  refine ⟨K,hK,?_⟩
  intro x hflat t ht ht1
  have hε : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hε1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  obtain ⟨hi,hb⟩ := hbound x hflat (Real.sqrt t) hε hε1
  have he := chartHeatSecondCutoffCommutatorComparison_eq_rescaled
    A H hA hH hApos hHpos ψ hψ hε hε1 x hi
  rw [Real.sq_sqrt ht.le] at he
  rw [he]
  exact hb

end ArithCoh.Archimedean
