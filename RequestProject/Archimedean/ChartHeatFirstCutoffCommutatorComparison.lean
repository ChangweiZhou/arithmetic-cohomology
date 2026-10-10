module

public import RequestProject.Archimedean.ChartHeatFirstCutoffCommutatorRescaling
public import RequestProject.Archimedean.ChartHeatGaussianCutoffPowerTail
public import RequestProject.Archimedean.ChartHeatDiagonalIntegralRescaling

/-! The actual first full/unit correction comparison. Joint absolute
integrability is produced before using Fubini; the cutoff commutator's
off-disk support absorbs the inverse epsilon from exact rescaling. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatGaussianCutoffTail_div_le_linear {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-(c/2)*(d/ε)^2)/ε ≤ (8/(c^2*d^4))*ε := by
  have hε2 : ε^2 ≤ 1 := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hε3 : ε^3 ≤ ε := by
    calc
      ε^3 = ε^2*ε := by ring
      _ ≤ 1*ε := mul_le_mul_of_nonneg_right hε2 hε.le
      _ = ε := one_mul _
  calc
    _ ≤ ((8/(c^2*d^4))*ε^4)/ε :=
      div_le_div_of_nonneg_right (chartHeatGaussianCutoffTail_le_fourth hc hd hε) hε.le
    _ = (8/(c^2*d^4))*ε^3 := by field_simp [hc.ne', hd.ne', hε.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hε3 (by positivity)

theorem measurable_chartHeatFirstCutoffCommutatorRescaledDensity {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (ε : ℝ) (x : ℂ) :
    Measurable (chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x) := by
  have hQ := (measurable_chartHeatLocalizedFirstKernel A hA.continuousOn ψ).comp
    (show Measurable (fun z : ℝ × ℂ => (ε^2*(1-z.1),x,x+ε • z.2)) from by fun_prop)
  have hJ := (measurable_chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ).comp
    (show Measurable (fun z : ℝ × ℂ => (ε^2*z.1,x+ε • z.2,x)) from by fun_prop)
  exact (hQ.mul hJ).const_smul (ε^4)

theorem exists_chartHeatFirstCutoffCommutatorIntegralBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0, ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ ε > 0, ε ≤ 1 →
        Integrable (chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x)
          chartHeatFirstUnitProductMeasure ∧
        ‖∫ z, chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x z
          ∂chartHeatFirstUnitProductMeasure‖ ≤ K*ε := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_chartHeatFirstCutoffCommutatorRescaledBound A H hA hH hApos hHpos ψ hψ
  let N := B*C*(8/(c^2*d^4))
  let M := ∫ z, chartHeatFirstGaussianMajorant (c/2) z ∂chartHeatFirstUnitProductMeasure
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N*M,mul_nonneg hN hM,?_⟩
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

theorem chartHeatFirstCutoffCommutatorComparison_eq_rescaled {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℂ) :
    measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) (ε^2) x x -
      measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedUnitResidual A H ψ) (ε^2) x x =
      ∫ v in Ioo (0 : ℝ) 1, ∫ p : ℂ,
        chartHeatFirstCutoffCommutatorRescaledDensity A H hA hH hApos hHpos ψ ε x (v,p) := by
  obtain ⟨B,hB,C,hC,hQ,hU,hF,hJ⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  have hε2 : ε^2 ≤ 1 := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hpq : IntegrableOn (fun s : ℝ => B*(C/Real.sqrt s)) (Ioo (0 : ℝ) (ε^2)) := by
    have hi := integrableOn_chartHeatTime_inv_sqrt (sq_pos_of_pos hε)
    simpa only [IntegrableOn,div_eq_mul_inv,mul_assoc] using hi.const_mul (B*C)
  have hiF := integrable_measureHeatConvolution_time_space_product (volume : Measure ℂ)
    hQ hF (sq_pos_of_pos hε) hε2 hpq x x
  have hiU := integrable_measureHeatConvolution_time_space_product (volume : Measure ℂ)
    hQ hU (sq_pos_of_pos hε) hε2 hpq x x
  calc
    _ = ∫ z : ℝ × ℂ,
        (chartHeatLocalizedFirstKernel A ψ (ε^2-z.1) x z.2 *
            chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ z.1 z.2 x -
          chartHeatLocalizedFirstKernel A ψ (ε^2-z.1) x z.2 *
            chartHeatLocalizedUnitResidual A H ψ z.1 z.2 x)
        ∂((volume.restrict (Ioo (0 : ℝ) (ε^2))).prod volume) := by
      rw [integral_sub hiF hiU, integral_prod _ hiF, integral_prod _ hiU]
      rfl
    _ = ∫ s in Ioo (0 : ℝ) (ε^2), ∫ z : ℂ,
        chartHeatLocalizedFirstKernel A ψ (ε^2-s) x z *
          chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ s z x := by
      simpa only [Pi.sub_apply,chartHeatLocalizedCutoffCommutator,mul_sub] using
        integral_prod _ (hiF.sub hiU)
    _ = _ := by
      rw [chartHeatDiagonal_spaceTimeIntegral_rescale _ (sq_pos_of_pos hε) x
        (fun _ => ε) (fun _ _ => hε)]
      have ht (v : ℝ) : ε^2-ε^2*v = ε^2*(1-v) := by ring
      have hj : ε^2*ε^2 = ε^4 := by ring
      simp only [chartHeatFirstCutoffCommutatorRescaledDensity, ht, hj]

theorem exists_chartHeatFirstCutoffCommutatorComparisonBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K ≥ 0, ∀ x : ℂ, (∀ z ∈ Metric.ball x d, ψ z = 1) →
      ∀ t > 0, t ≤ 1 →
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedUnitResidual A H ψ) t x x‖ ≤ K*Real.sqrt t := by
  obtain ⟨K,hK,hbound⟩ :=
    exists_chartHeatFirstCutoffCommutatorIntegralBound A H hA hH hApos hHpos ψ hψ hd
  refine ⟨K,hK,?_⟩
  intro x hflat t ht ht1
  have hε : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hε1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  obtain ⟨hi,hb⟩ := hbound x hflat (Real.sqrt t) hε hε1
  have he := chartHeatFirstCutoffCommutatorComparison_eq_rescaled
    A H hA hH hApos hHpos ψ hψ hε hε1 x
  rw [Real.sq_sqrt ht.le] at he
  rw [he, ← integral_prod _ hi]
  exact hb

end ArithCoh.Archimedean
