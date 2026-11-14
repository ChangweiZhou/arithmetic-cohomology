module

public import RequestProject.Jorgenson.UniformHeat.UFirst
public import RequestProject.Archimedean.ChartHeatSecondFrozenDensityBounds
public import RequestProject.Archimedean.ChartHeatSecondCutoffDefect
public import RequestProject.Archimedean.ChartHeatSecondNumeratorRemainder
public import RequestProject.Archimedean.ChartHeatSecondDensityRemainder
public import RequestProject.Archimedean.ChartHeatSecondIntegralError
public import RequestProject.Archimedean.ChartHeatSecondCorrectionNormalizedAsymptotic
public import RequestProject.Archimedean.ChartHeatOriginalSecondCorrectionAsymptotic
public import RequestProject.Archimedean.ChartHeatSecondFrozenEnvelopes
public import RequestProject.Archimedean.ChartHeatSelectedCutoffUnitAsymptotic

/-!
Uniform second heat-correction asymptotics for plane families.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000


theorem exists_uniform_SecondFrozenDensityMajorant
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ D ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R,
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
      ‖chartHeatSecondFrozenMetricDensity (Fm.A υ) H x (1-s) (s-r) r p q‖ ≤
        D * chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  obtain ⟨c, hc, B, hB, C, hC, hb⟩ :=
    exists_uniform_secondFrozenJetGaussianBounds Fm hH hHpos hKΩ
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨b, hbpos, Hmax, hbHmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  let D := (Amax * Hmax) ^ 2 * B * C ^ 2
  have hAmax : 0 ≤ Amax := (ha.trans_le haAmax).le
  have hHmax : 0 ≤ Hmax := (hbpos.trans_le hbHmax).le
  refine ⟨c, hc, D, by dsimp [D]; positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hb := hb υ hυ
  have hAb := hAb υ hυ
  set A := Fm.A υ with hAdef
  intro x hx s hs r hr p q
  have hAx : 0 < A x := hApos x (hKΩ hx)
  have hHx : 0 < H x := hHpos x (hKΩ hx)
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hweight : (A x * H x) ^ 2 ≤ (Amax * Hmax) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hAx.le hHx.le)
      (mul_le_mul (hAb x hx).2 (hHb x hx).2 hHx.le hAmax) 2
  have hQ := (hb x hx (1-s) hu 0 p).1
  have hJ := (hb x hx (s-r) hv p q).2
  have hL := (hb x hx r hw q 0).2
  simp only [zero_sub, norm_neg, sub_zero] at hQ hL
  have he : Real.exp (-c * ‖p‖ ^ 2 / (1-s)) *
      Real.exp (-c * ‖p-q‖ ^ 2 / (s-r)) * Real.exp (-c * ‖q‖ ^ 2 / r) =
      Real.exp (-c * chartHeatSecondGaussianEnergy (1-s) (s-r) r p q) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold chartHeatSecondGaussianEnergy
    ring
  rw [← chartHeatSecondFrozenProduct_density A H x hAx.ne' hHx.ne' hu.ne' hv.ne' hw.ne']
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (A x * H x))]
  calc
    _ ≤ (Amax * Hmax) ^ 2 *
        ((B / (1-s) * Real.exp (-c * ‖p‖ ^ 2 / (1-s))) *
          ((C / ((s-r) * Real.sqrt (s-r)) * Real.exp (-c * ‖p-q‖ ^ 2 / (s-r))) *
            (C / (r * Real.sqrt r) * Real.exp (-c * ‖q‖ ^ 2 / r)))) := by gcongr
    _ = D * (Real.exp (-c * ‖p‖ ^ 2 / (1-s)) *
        Real.exp (-c * ‖p-q‖ ^ 2 / (s-r)) * Real.exp (-c * ‖q‖ ^ 2 / r)) /
        ((1-s) * (s-r) * r * Real.sqrt (s-r) * Real.sqrt r) := by
      dsimp only [D]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [he, chartHeatSecondGaussianMajorant_formula c hs hr]; ring



theorem exists_uniform_SecondFrozenCutoffDefectBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ,
      AEStronglyMeasurable γ chartHeatSecondUnitProductMeasure →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        ‖γ ((s,r),(p,q))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 1 → d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖) →
      Integrable (chartHeatSecondFrozenCutoffDefect (Fm.A υ) H x γ) chartHeatSecondUnitProductMeasure ∧
      ‖∫ z, chartHeatSecondFrozenCutoffDefect (Fm.A υ) H x γ z ∂chartHeatSecondUnitProductMeasure‖ ≤ C*ε := by
  obtain ⟨c,hc,D,hD,hbound⟩ := exists_uniform_SecondFrozenDensityMajorant
    Fm hH hHpos hKΩ
  let K := 4*D/(c*d^2)
  let M := ∫ z, chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K*M, mul_nonneg hK hM, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1 γ hγ hγbound hoff
  have hF : Measurable (chartHeatSecondFrozenMetricProduct A H x) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (measurable_chartHeatSecondFrozenMetricDensity A H x) measurable_const
  have hm : AEStronglyMeasurable (chartHeatSecondFrozenCutoffDefect A H x γ)
      chartHeatSecondUnitProductMeasure := (hγ.sub aestronglyMeasurable_const).mul hF.aestronglyMeasurable
  have hi := (integrable_chartHeatSecondGaussianMajorant (half_pos hc)).const_mul (K*ε)
  have hb : ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      ‖chartHeatSecondFrozenCutoffDefect A H x γ z‖ ≤
        (K*ε)*chartHeatSecondGaussianMajorant (c/2) z := by
    filter_upwards [chartHeatSecondUnitProductMeasure_ae_times] with z hz
    rcases z with ⟨⟨s,r⟩,⟨p,q⟩⟩
    by_cases hrs : r < s
    · have hr : r ∈ Ioo (0 : ℝ) s := ⟨hz.2.1,hrs⟩
      by_cases hg : γ ((s,r),(p,q)) = 1
      · simp only [chartHeatSecondFrozenCutoffDefect, hg, sub_self, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hK hε.le) (norm_nonneg _)
      · have htwo : ‖γ ((s,r),(p,q))-1‖ ≤ 2 := by
          calc
            _ ≤ ‖γ ((s,r),(p,q))‖ + 1 := by
              simpa only [norm_one] using norm_sub_le (γ ((s,r),(p,q))) (1 : ℂ)
            _ ≤ 2 := by linarith [hγbound s hz.1 r hr p q]
        have htail := chartHeatSecondGaussianMajorant_tail hc hd hε hz.1 hr p q
          (hoff s hz.1 r hr p q hg)
        have hfactor := chartHeatSecondGaussianTail_factor_le hc hd hε hε1
        simp only [chartHeatSecondFrozenCutoffDefect, chartHeatSecondFrozenMetricProduct,
          if_pos hrs, norm_mul]
        calc
          _ ≤ 2*(D*chartHeatSecondGaussianMajorant c ((s,r),(p,q))) :=
            mul_le_mul htwo (hbound x hx s hz.1 r hr p q) (norm_nonneg _) (by norm_num)
          _ ≤ 2*(D*(Real.exp (-(c/2)*(d/ε)^2)*
              chartHeatSecondGaussianMajorant (c/2) ((s,r),(p,q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hD) (by norm_num)
          _ ≤ 2*(D*((2/(c*d^2)*ε)*
              chartHeatSecondGaussianMajorant (c/2) ((s,r),(p,q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)) hD) (by norm_num)
          _ = _ := by dsimp [K]; ring
    · simp only [chartHeatSecondFrozenCutoffDefect, chartHeatSecondFrozenMetricProduct,
        if_neg hrs, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hK hε.le) (norm_nonneg _)
  have herr := hi.mono' hm hb
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ∫ z, ‖chartHeatSecondFrozenCutoffDefect A H x γ z‖ ∂chartHeatSecondUnitProductMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (K*ε)*chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure :=
      integral_mono_ae herr.norm hi hb
    _ = (K*ε)*M := integral_const_mul _ _
    _ = _ := by ring


private theorem norm_second_product_sub_le (a b a₀ b₀ e e₀ : ℂ) :
    ‖a * b * e - a₀ * b₀ * e₀‖ ≤
      ‖a - a₀‖ * ‖b‖ * ‖e‖ + ‖a₀‖ * ‖b - b₀‖ * ‖e‖ +
        ‖a₀‖ * ‖b₀‖ * ‖e - e₀‖ := by
  have hid : a * b * e - a₀ * b₀ * e₀ =
      (a - a₀) * b * e + a₀ * (b - b₀) * e + a₀ * b₀ * (e - e₀) := by ring
  rw [hid]
  simpa only [norm_mul] using
    (norm_add_le ((a - a₀) * b * e + a₀ * (b - b₀) * e)
      (a₀ * b₀ * (e - e₀))).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem exists_uniform_SecondNumeratorRemainderBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ 1 → w ≤ 1 →
      ∀ p q : ℂ, x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledNumerator (Fm.A υ) H x ε u v w p q -
          chartHeatSecondFrozenNumerator (Fm.A υ) H x u v w p q‖ ≤
        C * ε / (Real.sqrt v * Real.sqrt w) *
          Real.exp (-c * chartHeatSecondGaussianEnergy u v w p q) := by
  obtain ⟨B, hB, hnorm⟩ := exists_uniform_secondAmplitudeNormBound Fm hH hHpos hKΩ
  obtain ⟨D, hD, hdiff⟩ := exists_uniform_secondAmplitudeVariationBound Fm hH hHpos hKΩ
  obtain ⟨α, hα, F, hF, hexp⟩ :=
    exists_uniform_secondExponentialVariationBound Fm hH hHpos hKΩ
  let C₀ := 4 * B * D + B ^ 2 * F
  let C := C₀ * (4 * chartHeatGaussianPolynomialConstant α 9)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨α / 2, half_pos hα, C, by
    dsimp [C]
    exact mul_nonneg hC₀ (mul_nonneg (by norm_num)
      (chartHeatGaussianPolynomialConstant_nonneg hα 9)), fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hnorm := hnorm υ hυ
  have hdiff := hdiff υ hυ
  have hexp := hexp υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε u v w hu hv hw hu1 hw1 p q hp hq
  let E := chartHeatSecondGaussianEnergy u v w p q
  let P := 1 + Real.sqrt E
  let V := ‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2
  let W := ‖q‖ / w + ‖q‖ ^ 3 / w ^ 2
  let G := Real.exp (-α * E)
  have hE : 0 ≤ E := (chartHeatSecondGaussianEnergy_components hu hv hw p q).1
  have hP : 1 ≤ P := by dsimp [P]; linarith [Real.sqrt_nonneg E]
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hG : 0 ≤ G := Real.exp_nonneg _
  obtain ⟨hpE, hqE, hdE, hwE⟩ := chartHeatSecondGaussianEnergy_norms hu hv hw hu1 hw1 p q
  have hS₁ : 1 + ‖p‖ + ‖q‖ ≤ 2 * P := by dsimp [P]; linarith
  have hS₂ : 1 + ‖q‖ + ‖(0 : ℂ)‖ ≤ 2 * P := by
    simp only [norm_zero]
    dsimp [P]
    linarith [Real.sqrt_nonneg E]
  have hx₀ : x + ε • (0 : ℂ) ∈ closedBall z₀ R := by simpa only [smul_zero, add_zero] using hx
  obtain ⟨hvN, hv₀⟩ := hnorm x hx ε hε v hv p q hp hq
  obtain ⟨hwN, hw₀⟩ := hnorm x hx ε hε w hw q 0 hq hx₀
  simp only [sub_zero] at hwN hw₀
  have hvD : ‖chartHeatSecondRescaledAmplitude A H x ε v p q -
      chartHeatSecondLinearAmplitude A H x v p q‖ ≤ 2 * D * ε * P * V := by
    calc
      _ ≤ D * ε * (1 + ‖p‖ + ‖q‖) * V := hdiff x hx ε hε v hv p q hp hq
      _ ≤ D * ε * (2 * P) * V := by gcongr
      _ = _ := by ring
  have hwD : ‖chartHeatSecondRescaledAmplitude A H x ε w q 0 -
      chartHeatSecondLinearAmplitude A H x w q 0‖ ≤ 2 * D * ε * P * W := by
    have h := hdiff x hx ε hε w hw q 0 hq hx₀
    simp only [sub_zero] at h
    calc
      _ ≤ D * ε * (1 + ‖q‖ + ‖(0 : ℂ)‖) * W := h
      _ ≤ D * ε * (2 * P) * W := by gcongr
      _ = _ := by ring
  obtain ⟨heN, heD⟩ := hexp x hx ε hε u v w hu hv hw hu1 hw1 p q hp hq
  have he : ‖(chartHeatSecondMetricExponential A x ε u v w p q : ℂ)‖ ≤ G := by
    have hpos : 0 < chartHeatSecondMetricExponential A x ε u v w p q := Real.exp_pos _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact heN
  have hed : ‖(chartHeatSecondMetricExponential A x ε u v w p q : ℂ) -
      (Real.exp (-A x * E) : ℂ)‖ ≤ F * ε * P ^ 3 * G := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using heD
  have hpoly : ‖chartHeatSecondRescaledNumerator A H x ε u v w p q -
      chartHeatSecondFrozenNumerator A H x u v w p q‖ ≤
      C₀ * ε * (P ^ 3 * V * W * G) := by
    unfold chartHeatSecondRescaledNumerator chartHeatSecondFrozenNumerator
    calc
      _ ≤ _ := norm_second_product_sub_le _ _ _ _ _ _
      _ ≤ (2 * D * ε * P * V) * (B * W) * G +
          (B * V) * (2 * D * ε * P * W) * G +
          (B * V) * (B * W) * (F * ε * P ^ 3 * G) := by gcongr
      _ = 4 * B * D * ε * P * V * W * G + B ^ 2 * F * ε * P ^ 3 * V * W * G := by ring
      _ ≤ 4 * B * D * ε * P ^ 3 * V * W * G +
          B ^ 2 * F * ε * P ^ 3 * V * W * G := by
        gcongr
        simpa only [pow_one] using pow_le_pow_right₀ hP (show 1 ≤ (3 : ℕ) by decide)
      _ = _ := by dsimp only [C₀]; ring
  have habsorb := chartHeatSecondEnergy_two_amplitudes_absorb hα hu hv hw hu1 hw1 p q 3
  norm_num only [Nat.reduceAdd] at habsorb
  calc
    _ ≤ C₀ * ε * (P ^ 3 * V * W * G) := hpoly
    _ ≤ C₀ * ε * ((4 * chartHeatGaussianPolynomialConstant α 9) /
        (Real.sqrt v * Real.sqrt w) * Real.exp (-(α / 2) * E)) :=
      mul_le_mul_of_nonneg_left habsorb (mul_nonneg hC₀ hε.le)
    _ = _ := by dsimp only [C]; ring



theorem exists_uniform_SecondDensityRemainderBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledMetricDensity (Fm.A υ) H x ε (1-s) (s-r) r p q -
          chartHeatSecondFrozenMetricDensity (Fm.A υ) H x (1-s) (s-r) r p q‖ ≤
        C * ε * chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  obtain ⟨c, hc, N, hN, hbound⟩ :=
    exists_uniform_SecondNumeratorRemainderBound Fm hH hHpos hKΩ
  obtain ⟨b, hb, Hmax, hbmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  refine ⟨c, hc, N / (Real.pi ^ 3 * b), by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε s hs r hr p q hp hq
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hHx : 0 < H x := hHpos x (hKΩ hx)
  have hden : 0 < Real.pi ^ 3 * b * (1-s) * (s-r) * r := by positivity
  have hcoeff : (Real.pi ^ 3 * H x * (1-s) * (s-r) * r)⁻¹ ≤
      (Real.pi ^ 3 * b * (1-s) * (s-r) * r)⁻¹ := by
    apply inv_anti₀ hden
    gcongr
    exact (hHb x hx).1
  have h := hbound x hx ε hε (1-s) (s-r) r hu hv hw
    (by linarith [hs.1]) (hr.2.trans hs.2).le p q hp hq
  unfold chartHeatSecondRescaledMetricDensity chartHeatSecondFrozenMetricDensity
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos (by positivity : 0 < Real.pi ^ 3 * H x * (1-s) * (s-r) * r)]
  calc
    _ ≤ (Real.pi ^ 3 * b * (1-s) * (s-r) * r)⁻¹ *
        (N * ε / (Real.sqrt (s-r) * Real.sqrt r) *
          Real.exp (-c * chartHeatSecondGaussianEnergy (1-s) (s-r) r p q)) :=
      mul_le_mul hcoeff h (norm_nonneg _) (inv_nonneg.mpr hden.le)
    _ = _ := by
      rw [chartHeatSecondGaussianMajorant_formula c hs hr]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring



theorem exists_uniform_SecondIntegralErrorBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ,
      AEStronglyMeasurable γ chartHeatSecondUnitProductMeasure →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        ‖γ ((s,r),(p,q))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 0 →
          x + ε • p ∈ closedBall z₀ R ∧ x + ε • q ∈ closedBall z₀ R) →
      Integrable (chartHeatSecondCutoffError (Fm.A υ) H x ε γ) chartHeatSecondUnitProductMeasure ∧
        ‖∫ z, chartHeatSecondCutoffError (Fm.A υ) H x ε γ z ∂chartHeatSecondUnitProductMeasure‖ ≤ C * ε := by
  obtain ⟨c, hc, N, hN, hbound⟩ := exists_uniform_SecondDensityRemainderBound
    Fm hH hHpos hKΩ
  let M := ∫ z, chartHeatSecondGaussianMajorant c z ∂chartHeatSecondUnitProductMeasure
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N * M, mul_nonneg hN hM, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hbound := hbound υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε γ hγ hγbound hsupport
  have hm := aestronglyMeasurable_chartHeatSecondCutoffError hA.continuousOn hH hHpos
    (hKΩ hx) ε hγ (fun s hs r hr p q hg =>
      ⟨hKΩ (hsupport s hs r hr p q hg).1, hKΩ (hsupport s hs r hr p q hg).2⟩)
  have hi := (integrable_chartHeatSecondGaussianMajorant hc).const_mul (N * ε)
  have hb : ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      ‖chartHeatSecondCutoffError A H x ε γ z‖ ≤
        (N * ε) * chartHeatSecondGaussianMajorant c z := by
    filter_upwards [chartHeatSecondUnitProductMeasure_ae_times] with z hz
    rcases z with ⟨⟨s,r⟩,⟨p,q⟩⟩
    by_cases hrs : r < s
    · simp only [chartHeatSecondCutoffError, if_pos hrs]
      by_cases hg : γ ((s,r),(p,q)) = 0
      · simp only [hg, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
      · have hr : r ∈ Ioo (0 : ℝ) s := ⟨hz.2.1,hrs⟩
        obtain ⟨hp, hq⟩ := hsupport s hz.1 r hr p q hg
        rw [norm_mul]
        calc
          _ ≤ 1 * ‖chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q -
              chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q‖ :=
            mul_le_mul_of_nonneg_right (hγbound s hz.1 r hr p q) (norm_nonneg _)
          _ ≤ _ := by
            rw [one_mul]
            exact hbound x hx ε hε s hz.1 r hr p q hp hq
    · simp only [chartHeatSecondCutoffError, if_neg hrs, norm_zero]
      exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
  have herr : Integrable (chartHeatSecondCutoffError A H x ε γ) chartHeatSecondUnitProductMeasure :=
    hi.mono' hm hb
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ∫ z, ‖chartHeatSecondCutoffError A H x ε γ z‖ ∂chartHeatSecondUnitProductMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (N * ε) * chartHeatSecondGaussianMajorant c z ∂chartHeatSecondUnitProductMeasure :=
      integral_mono_ae herr.norm hi hb
    _ = (N * ε) * M := integral_const_mul _ _
    _ = _ := by ring



theorem exists_uniform_SecondCorrectionNormalizedAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ,
      AEStronglyMeasurable γ chartHeatSecondUnitProductMeasure →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        ‖γ ((s,r),(p,q))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 0 →
          x+ε • p ∈ closedBall z₀ R ∧ x+ε • q ∈ closedBall z₀ R) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 1 → d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖) →
      Integrable (chartHeatSecondRescaledCutoffProduct (Fm.A υ) H x ε γ) chartHeatSecondUnitProductMeasure ∧
      ‖(∫ z, chartHeatSecondRescaledCutoffProduct (Fm.A υ) H x ε γ z ∂chartHeatSecondUnitProductMeasure) -
        chartHeatSecondDiagonalConstantNormalized (Fm.A υ) H x‖ ≤ C*ε := by
  obtain ⟨CE,hCE,herror⟩ := exists_uniform_SecondIntegralErrorBound Fm hH hHpos hKΩ
  obtain ⟨CD,hCD,hdefect⟩ := exists_uniform_SecondFrozenCutoffDefectBound
    Fm hH hHpos hKΩ hd
  refine ⟨CE+CD, add_nonneg hCE hCD, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have herror := herror υ hυ
  have hdefect := hdefect υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1 γ hγ hγbound hsupport hoff
  obtain ⟨hiE,hE⟩ := herror x hx ε hε γ hγ hγbound hsupport
  obtain ⟨hiD,hD⟩ := hdefect x hx ε hε hε1 γ hγ hγbound hoff
  obtain ⟨hiF,hF⟩ := chartHeatSecondFrozenMetricProduct_integrable hA hH hApos hHpos hKΩ x hx
  let E := chartHeatSecondCutoffError A H x ε γ
  let D := chartHeatSecondFrozenCutoffDefect A H x γ
  let F := chartHeatSecondFrozenMetricProduct A H x
  have hiED : Integrable (fun z => E z + D z) chartHeatSecondUnitProductMeasure := hiE.add hiD
  have hi : Integrable (chartHeatSecondRescaledCutoffProduct A H x ε γ)
      chartHeatSecondUnitProductMeasure :=
    (hiED.add hiF).congr (Filter.Eventually.of_forall fun z =>
      (chartHeatSecondRescaledCutoffProduct_split A H x ε γ z).symm)
  have hint : (∫ z, chartHeatSecondRescaledCutoffProduct A H x ε γ z
      ∂chartHeatSecondUnitProductMeasure) =
      (∫ z, E z ∂chartHeatSecondUnitProductMeasure) +
      (∫ z, D z ∂chartHeatSecondUnitProductMeasure) +
      (∫ z, F z ∂chartHeatSecondUnitProductMeasure) := by
    calc
      _ = ∫ z, E z + D z + F z ∂chartHeatSecondUnitProductMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall fun z =>
          chartHeatSecondRescaledCutoffProduct_split A H x ε γ z)
      _ = (∫ z, E z + D z ∂chartHeatSecondUnitProductMeasure) +
          ∫ z, F z ∂chartHeatSecondUnitProductMeasure := integral_add hiED hiF
      _ = _ := congrArg (fun z : ℂ => z + ∫ z, F z ∂chartHeatSecondUnitProductMeasure)
        (integral_add hiE hiD)
  refine ⟨hi, ?_⟩
  rw [hint, hF, add_sub_cancel_right]
  exact (norm_add_le _ _).trans ((add_le_add hE hD).trans_eq (by ring))



theorem exists_uniform_OriginalSecondCorrectionAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ, Measurable γ →
      (∀ s ∈ Ioo (0 : ℝ) (ε^2), ∀ r ∈ Ioo (0 : ℝ) (ε^2), ∀ z y : ℂ,
        ‖γ ((s,r),(z,y))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) (ε^2), ∀ r ∈ Ioo (0 : ℝ) s, ∀ z y : ℂ,
        γ ((s,r),(z,y)) ≠ 0 → z ∈ closedBall z₀ R ∧ y ∈ closedBall z₀ R) →
      (∀ s ∈ Ioo (0 : ℝ) (ε^2), ∀ r ∈ Ioo (0 : ℝ) s, ∀ z y : ℂ,
        γ ((s,r),(z,y)) ≠ 1 → d ≤ ‖z-x‖ ∨ d ≤ ‖y-x‖) →
      Integrable (fun z : (ℝ × ℝ) × (ℂ × ℂ) => if z.1.2 < z.1.1 then γ z *
        chartHeatSecondDiagonalDensity (Fm.A υ) H (ε^2-z.1.1) (z.1.1-z.1.2) z.1.2 x z.2.1 z.2.2 else 0)
        (((volume.restrict (Ioo (0 : ℝ) (ε^2))).prod
          (volume.restrict (Ioo (0 : ℝ) (ε^2)))).prod ((volume : Measure ℂ).prod volume)) ∧
      ‖chartHeatCutoffSecondDiagonalCorrection (Fm.A υ) H (fun s r z y => γ ((s,r),(z,y))) (ε^2) x -
        chartHeatSecondDiagonalConstantNormalized (Fm.A υ) H x‖ ≤ C*ε := by
  obtain ⟨C,hC,hnormalized⟩ := exists_uniform_SecondCorrectionNormalizedAsymptotic
    Fm hH hHpos hKΩ hd
  refine ⟨C,hC, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hnormalized := hnormalized υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1 γ hγ hγbound hsupport hdefect
  have ht : 0 < ε^2 := sq_pos_of_pos hε
  have ht1 : ε^2 ≤ 1 := by nlinarith
  have hi := integrable_chartHeatOriginalSecondDiagonalProduct A H hA hH hApos hHpos
    (isCompact_closedBall z₀ R) hKΩ ht ht1 hx hγ.aestronglyMeasurable hγbound hsupport
  let Γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ := fun z =>
    γ ((ε^2*z.1.1,ε^2*z.1.2),(x+ε • z.2.1,x+ε • z.2.2))
  have hΓ : Measurable Γ := hγ.comp
    (show Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      ((ε^2*z.1.1,ε^2*z.1.2),(x+ε • z.2.1,x+ε • z.2.2))) from by fun_prop)
  have htime (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ε^2*s ∈ Ioo (0 : ℝ) (ε^2) :=
    ⟨mul_pos ht hs.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 ht⟩
  have hinner (s r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s) :
      ε^2*r ∈ Ioo (0 : ℝ) (ε^2*s) :=
    ⟨mul_pos ht hr.1, mul_lt_mul_of_pos_left hr.2 ht⟩
  have hΓbound (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s)
      (p q : ℂ) : ‖Γ ((s,r),(p,q))‖ ≤ 1 :=
    hγbound _ (htime s hs) _ (htime r ⟨hr.1,hr.2.trans hs.2⟩) _ _
  have hΓsupport (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s)
      (p q : ℂ) (hg : Γ ((s,r),(p,q)) ≠ 0) :
      x+ε • p ∈ closedBall z₀ R ∧ x+ε • q ∈ closedBall z₀ R :=
    hsupport _ (htime s hs) _ (hinner s r hr) _ _ hg
  have hΓdefect (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s)
      (p q : ℂ) (hg : Γ ((s,r),(p,q)) ≠ 1) : d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖ := by
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε] using
      hdefect _ (htime s hs) _ (hinner s r hr) _ _ hg
  obtain ⟨hni,hnb⟩ := hnormalized x hx ε hε hε1 Γ hΓ.aestronglyMeasurable
    hΓbound hΓsupport hΓdefect
  refine ⟨hi,?_⟩
  rw [chartHeatCutoffSecondDiagonalCorrection_eq_normalized hH hApos hHpos hKΩ hx hε
    (fun s r z y => γ ((s,r),(z,y))) hsupport]
  have hnested := chartHeatSecondRescaledCutoffProduct_integral_eq_nested A H x ε Γ hni
  change ‖(∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ,
      Γ ((s,r),(p,q))*chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q) -
      chartHeatSecondDiagonalConstantNormalized A H x‖ ≤ C*ε
  rw [← hnested]
  exact hnb



theorem exists_uniform_SecondFrozenEnvelopes
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ B ≥ 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ T : ℝ,
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatSecondFrozenKernel (Fm.A υ) H x)
          (fun _ => B) T ∧
        MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatSecondFrozenResidualJet (Fm.A υ) H x)
          (fun t => C / Real.sqrt t) T := by
  obtain ⟨c, hc, B, hB, C, hC, hb⟩ :=
    exists_uniform_secondFrozenJetGaussianBounds Fm hH hHpos hKΩ
  let κ := 1 + Real.pi / c
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ * B, mul_nonneg hκ hB, κ * C, mul_nonneg hκ hC, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hb := hb υ hυ
  set A := Fm.A υ with hAdef
  intro x hx T
  have hQ := chartHeatGaussianPlaneKernelEnvelope (T := T) hc
    (measurable_chartHeatSecondFrozenKernel A H x)
    (fun t ht htT => hB)
    (fun t ht htT p q => (hb x hx t ht p q).1)
  have hJ := chartHeatGaussianPlaneKernelEnvelope (T := T) hc
    (measurable_chartHeatSecondFrozenResidualJet A H x)
    (show ∀ t, 0 < t → t ≤ T → 0 ≤ C / Real.sqrt t from
      fun t ht htT => div_nonneg hC (Real.sqrt_nonneg _))
    (show ∀ t, 0 < t → t ≤ T → ∀ p q,
        ‖chartHeatSecondFrozenResidualJet A H x t p q‖ ≤
          (C / Real.sqrt t) / t * Real.exp (-c * ‖p - q‖ ^ 2 / t) from by
      intro t ht htT p q
      calc
        _ ≤ C / (t * Real.sqrt t) * Real.exp (-c * ‖p - q‖ ^ 2 / t) :=
          (hb x hx t ht p q).2
        _ = _ := by rw [div_div, mul_comm (Real.sqrt t) t])
  refine ⟨hQ, ?_⟩
  simpa only [κ, div_eq_mul_inv, mul_assoc] using hJ



theorem exists_uniform_SelectedCutoffUnitAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hrR : r ≤ R) (hd : 0 < d)
    (ψ : ℂ → ℝ) (hψm : Measurable ψ) (hψ : ∀ z : ℂ, ‖ψ z‖ ≤ 1)
    (hsupport : ∀ z : ℂ, ψ z ≠ 0 → z ∈ closedBall z₀ R)
    (hsep : ∀ x ∈ closedBall z₀ r, ∀ z : ℂ, ψ z ≠ 1 → d ≤ ‖z-x‖) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ r, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖chartHeatRetainedUnitDiagonal (Fm.A υ) H ψ (ε^2) x -
        (((Real.pi*(ε^2)*H x : ℝ) : ℂ)⁻¹ + chartHeatDiagonalCorrectionConstant (Fm.A υ) H x)‖ ≤ C*ε := by
  obtain ⟨C₁,hC₁,hfirst⟩ :=
    exists_uniform_OriginalFirstCorrectionAsymptotic Fm hH hHpos hKΩ hd
  obtain ⟨C₂,hC₂,hsecond⟩ :=
    exists_uniform_OriginalSecondCorrectionAsymptotic Fm hH hHpos hKΩ hd
  have hsq (z : ℂ) : ‖(ψ z : ℂ)^2‖ ≤ 1 := by
    calc
      _ = ‖ψ z‖^2 := by rw [norm_pow,Complex.norm_real]
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (hψ z) 2
      _ = 1 := by norm_num
  have hsqsupport (z : ℂ) (hz : (ψ z : ℂ)^2 ≠ 0) : z ∈ closedBall z₀ R := by
    apply hsupport z
    intro hzero
    apply hz
    simp only [hzero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)]
  have hm₁ : Measurable (fun z : ℝ × ℂ => (ψ z.2 : ℂ)^2) := by fun_prop
  have hm₂ : Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ψ z.2.1 : ℂ)^2*(ψ z.2.2 : ℂ)^2) := by fun_prop
  have hpair (z y : ℂ) : ‖(ψ z : ℂ)^2*(ψ y : ℂ)^2‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ (1 : ℝ)*1 := mul_le_mul (hsq z) (hsq y) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hpairsupport (z y : ℂ) (hzy : (ψ z : ℂ)^2*(ψ y : ℂ)^2 ≠ 0) :
      z ∈ closedBall z₀ R ∧ y ∈ closedBall z₀ R :=
    ⟨hsqsupport z (mul_ne_zero_iff.mp hzy).1,hsqsupport y (mul_ne_zero_iff.mp hzy).2⟩
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hfirst := hfirst υ hυ
  have hsecond := hsecond υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hrR
  have hsqdefect (z : ℂ) (hz : (ψ z : ℂ)^2 ≠ 1) : d ≤ ‖z-x‖ := by
    apply hsep x hx z
    intro hone
    exact hz (by simp only [hone,Complex.ofReal_one,one_pow])
  have hpairdefect (z y : ℂ) (hzy : (ψ z : ℂ)^2*(ψ y : ℂ)^2 ≠ 1) :
      d ≤ ‖z-x‖ ∨ d ≤ ‖y-x‖ := by
    by_cases hz : (ψ z : ℂ)^2 = 1
    · right
      apply hsqdefect y
      intro hy
      exact hzy (by rw [hz,hy,one_mul])
    · exact Or.inl (hsqdefect z hz)
  obtain ⟨hi₁,hb₁⟩ := hfirst x hxR ε hε hε1
    (fun z : ℝ × ℂ => (ψ z.2 : ℂ)^2) hm₁
    (fun _ _ z => hsq z) (fun _ _ z => hsqsupport z) (fun _ _ z => hsqdefect z)
  obtain ⟨hi₂,hb₂⟩ := hsecond x hxR ε hε hε1
    (fun z : (ℝ × ℝ) × (ℂ × ℂ) => (ψ z.2.1 : ℂ)^2*(ψ z.2.2 : ℂ)^2) hm₂
    (fun _ _ _ _ z y => hpair z y)
    (fun _ _ _ _ z y => hpairsupport z y)
    (fun _ _ _ _ z y => hpairdefect z y)
  have hQ := chartHeatUnitFrozenKernel_diagonal A H x
    (hApos x (hKΩ hxR)).ne' (hHpos x (hKΩ hxR)).ne' (sq_pos_of_pos hε).ne'
  rw [← hQ]
  calc
    _ = ‖-(chartHeatDiskFirstCorrection A H ψ (ε^2) x -
          chartHeatFirstDiagonalConstantNormalized A H x) +
        (chartHeatDiskSecondCorrection A H ψ (ε^2) x -
          chartHeatSecondDiagonalConstantNormalized A H x)‖ := by
      congr 1
      unfold chartHeatRetainedUnitDiagonal chartHeatDiagonalCorrectionConstant
      ring
    _ ≤ ‖chartHeatDiskFirstCorrection A H ψ (ε^2) x -
          chartHeatFirstDiagonalConstantNormalized A H x‖ +
        ‖chartHeatDiskSecondCorrection A H ψ (ε^2) x -
          chartHeatSecondDiagonalConstantNormalized A H x‖ := by
      simpa only [norm_neg] using norm_add_le
        (-(chartHeatDiskFirstCorrection A H ψ (ε^2) x - chartHeatFirstDiagonalConstantNormalized A H x))
        (chartHeatDiskSecondCorrection A H ψ (ε^2) x - chartHeatSecondDiagonalConstantNormalized A H x)
    _ ≤ C₁*ε+C₂*ε := add_le_add hb₁ hb₂
    _ = _ := by ring

end ArithCoh.Archimedean
