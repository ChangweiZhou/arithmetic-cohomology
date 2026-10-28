module

public import RequestProject.Jorgenson.UniformHeat.UTaylor
public import RequestProject.Archimedean.ChartHeatActualJetCutoffDefect
public import RequestProject.Archimedean.ChartHeatFirstCorrectionRemainder
public import RequestProject.Archimedean.ChartHeatFirstCorrectionIntegralError
public import RequestProject.Archimedean.ChartHeatFirstCorrectionNormalizedAsymptotic
public import RequestProject.Archimedean.ChartHeatOriginalFirstCorrectionAsymptotic

/-!
Uniform first heat-correction asymptotics for plane families.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000


theorem exists_uniform_ActualJetCutoffDefect_bound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : ℝ × ℂ → ℂ,
      AEStronglyMeasurable γ ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 1 →
        d ≤ ‖(ε * Real.sqrt (v * (1 - v))) • r‖) →
      Integrable (fun q : ℝ × ℂ => (γ q - 1) *
        chartHeatFirstDiagonalJetIntegrand (Fm.A υ) H x ε q.1 q.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
      ‖∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, (γ (v, r) - 1) *
        chartHeatFirstDiagonalJetIntegrand (Fm.A υ) H x ε v r‖ ≤ C * ε := by
  obtain ⟨a, ha, C₁, hC₁, C₂, hC₂, hjet⟩ :=
    exists_uniform_firstDiagonalJetIntegrand_bound Fm hH hHpos hKΩ
  let G := chartHeatGaussianPolynomialConstant (a / 2) 6 * (2 * Real.pi / (a / 2))
  let b := (a / 2) * d ^ 2
  have hG : 0 ≤ G := by dsimp [G, chartHeatGaussianPolynomialConstant]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨2 * G * (2 * C₁ + C₂) / b, by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hjet := hjet υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1 γ hγmeas hγ hγone
  let T : ℝ → ℝ := fun v => C₁ / ε * (Real.sqrt v)⁻¹ + C₂
  have ht₁ : IntegrableOn (fun v : ℝ => C₁ / ε * (Real.sqrt v)⁻¹) (Ioo (0 : ℝ) 1) :=
    (integrableOn_chartHeatTime_inv_sqrt zero_lt_one).const_mul (C₁ / ε)
  have ht₂ : IntegrableOn (fun _ : ℝ => C₂) (Ioo (0 : ℝ) 1) := integrable_const _
  have hT : IntegrableOn T (Ioo (0 : ℝ) 1) := ht₁.add ht₂
  have hTpos : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ T v := by
    intro v hv
    dsimp [T]
    positivity
  have hmeas : AEStronglyMeasurable (fun q : ℝ × ℂ => (γ q - 1) *
      chartHeatFirstDiagonalJetIntegrand A H x ε q.1 q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    (hγmeas.sub aestronglyMeasurable_const).mul
      (measurable_chartHeatFirstDiagonalJetIntegrand A H x ε).aestronglyMeasurable
  obtain ⟨hdef, hbound⟩ := chartHeatCutoffJetDefect_integrable_bound ha
    (div_nonneg hd.le hε.le) 6 hT hTpos
    (hjet x hx ε hε) hγ
    (fun v hv r hr => chartHeatCutoffJetDefect_radius hε (hγone v hv r hr)) hmeas
  have hTint : (∫ v in Ioo (0 : ℝ) 1, T v) = 2 * C₁ / ε + C₂ := by
    change (∫ v in Ioo (0 : ℝ) 1, C₁ / ε * (Real.sqrt v)⁻¹ + C₂) = _
    rw [integral_add ht₁ ht₂, integral_const_mul, integral_chartHeatTime_inv_sqrt zero_lt_one]
    simp [measureReal_def, Real.volume_Ioo] <;> ring
  have hE : -(a / 2) * (d / ε) ^ 2 = -(b / ε ^ 2) := by
    dsimp [b]
    field_simp [hε.ne']
    <;> ring
  rw [hTint, hE] at hbound
  have hsq : ε ^ 2 ≤ ε := by nlinarith [mul_le_mul_of_nonneg_left hε1 hε.le]
  have hexp := chartHeatGaussianJetTail_exp_le_square hb hε
  have hinv := chartHeatGaussianJetTail_inv_scale_le hb hε
  refine ⟨hdef, hbound.trans ?_⟩
  calc
    2 * Real.exp (-(b / ε ^ 2)) * (2 * C₁ / ε + C₂) * G =
        (4 * C₁ * G) * (ε⁻¹ * Real.exp (-(b / ε ^ 2))) +
          (2 * C₂ * G) * Real.exp (-(b / ε ^ 2)) := by ring
    _ ≤ (4 * C₁ * G) * (ε / b) + (2 * C₂ * G) * (ε ^ 2 / b) := by
      gcongr
    _ ≤ (4 * C₁ * G) * (ε / b) + (2 * C₂ * G) * (ε / b) := by
      gcongr
    _ = _ := by ring



theorem exists_uniform_FirstCorrectionNormalizedError_bound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      x + (ε * Real.sqrt (v * (1 - v))) • r ∈ closedBall z₀ R →
      ‖chartHeatFirstCorrectionNormalizedError (Fm.A υ) H x ε v r‖ ≤
        C * ε * ((1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)) := by
  obtain ⟨α, hα, C₀, hC₀, hTaylor⟩ :=
    exists_uniform_normalizedNumeratorTaylorBound Fm hH hHpos hKΩ
  obtain ⟨b, hb, N, hbN, hHbound⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  refine ⟨α, hα, C₀ / (Real.pi ^ 2 * b), by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hTaylor := hTaylor υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε v hv r hyr
  let q := Real.sqrt (v * (1 - v))
  have hv0 : 0 < v := hv.1
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hHx : 0 < H x := hb.trans_le (hHbound x hx).1
  have hden : 0 < Real.pi ^ 2 * H x * ε ^ 2 * v := by positivity
  have hN := hTaylor x hx v ⟨hv.1.le, hv.2.le⟩ r (ε * q) hyr
  rw [abs_of_nonneg (mul_nonneg hε.le hq)] at hN
  have hdiv : C₀ / (Real.pi ^ 2 * H x) ≤ C₀ / (Real.pi ^ 2 * b) :=
    div_le_div_of_nonneg_left hC₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hHbound x hx).1 (sq_nonneg _))
  have htime : q ^ 3 / v ≤ 1 := chartHeatNormalizedCubicTimeFactor_le hv.1 hv.2
  have hcoef : (Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ * C₀ * (ε * q) ^ 3 ≤
      (C₀ / (Real.pi ^ 2 * b)) * ε := by
    calc
      _ = (C₀ / (Real.pi ^ 2 * H x)) * ε * (q ^ 3 / v) := by
        field_simp [Real.pi_ne_zero, hHx.ne', hε.ne', hv.1.ne']
        <;> ring
      _ ≤ (C₀ / (Real.pi ^ 2 * b)) * ε * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hdiv hε.le) htime
          (div_nonneg (pow_nonneg hq _) hv.1.le) (by positivity)
      _ = _ := mul_one _
  unfold chartHeatFirstCorrectionNormalizedError
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hden]
  calc
    _ ≤ (Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ *
        (C₀ * (ε * q) ^ 3 * (1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hden.le)
    _ = ((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ * C₀ * (ε * q) ^ 3) *
        ((1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)



theorem exists_uniform_FirstCorrectionIntegralError_bound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ γ : ℝ × ℂ → ℂ,
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 0 →
        x + (ε * Real.sqrt (v * (1 - v))) • r ∈ closedBall z₀ R) →
      AEStronglyMeasurable
        (fun q : ℝ × ℂ => γ q * chartHeatFirstCorrectionNormalizedError (Fm.A υ) H x ε q.1 q.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) →
      Integrable
        (fun q : ℝ × ℂ => γ q * chartHeatFirstCorrectionNormalizedError (Fm.A υ) H x ε q.1 q.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
      ‖∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ,
        γ (v, r) * chartHeatFirstCorrectionNormalizedError (Fm.A υ) H x ε v r‖ ≤ C * ε := by
  obtain ⟨α, hα, C₀, hC₀, herror⟩ :=
    exists_uniform_FirstCorrectionNormalizedError_bound Fm hH hHpos hKΩ
  let G := chartHeatGaussianPolynomialConstant α 10 * (2 * Real.pi / α)
  have hG : 0 ≤ G := by dsimp [G, chartHeatGaussianPolynomialConstant]; positivity
  refine ⟨C₀ * G, mul_nonneg hC₀ hG, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have herror := herror υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε γ hγ hsupport hmeas
  let P : ℂ → ℝ := fun r => (1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ × ℂ → ℂ := fun q => γ q * chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2
  have hP : Integrable P := integrable_chartHeatGaussian_one_add_norm_pow hα 10
  have hmajor : Integrable (fun q : ℝ × ℂ => (C₀ * ε) * P q.2) (μ.prod volume) :=
    (hP.const_mul (C₀ * ε)).comp_snd μ
  have hpoint : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖F (v, r)‖ ≤ C₀ * ε * P r := by
    intro v hv r
    by_cases hz : γ (v, r) = 0
    · simp only [F, hz, zero_mul, norm_zero]
      dsimp [P]
      positivity
    · have he : ‖chartHeatFirstCorrectionNormalizedError A H x ε v r‖ ≤
          C₀ * ε * P r := by
        simpa only [P, mul_assoc] using herror x hx ε hε v hv r (hsupport v hv r hz)
      calc
        _ = ‖γ (v, r)‖ * ‖chartHeatFirstCorrectionNormalizedError A H x ε v r‖ := norm_mul _ _
        _ ≤ 1 * (C₀ * ε * P r) := mul_le_mul (hγ v hv r) he (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
  have hvAE : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hdom : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, ‖F q‖ ≤ (C₀ * ε) * P q.2 := by
    filter_upwards [hvAE] with q hq
    exact hpoint q.1 hq q.2
  have hF : Integrable F (μ.prod volume) := hmajor.mono' hmeas hdom
  refine ⟨hF, ?_⟩
  have hi : (∫ q : ℝ × ℂ, (C₀ * ε) * P q.2 ∂μ.prod volume) =
      (C₀ * ε) * (∫ r : ℂ, P r) := by
    rw [integral_prod_mul (fun _ : ℝ => C₀ * ε) P]
    simp [μ, measureReal_def, Real.volume_Ioo]
  calc
    _ = ‖∫ q : ℝ × ℂ, F q ∂μ.prod volume‖ := by
      rw [integral_prod F hF]
    _ ≤ ∫ q : ℝ × ℂ, ‖F q‖ ∂μ.prod volume := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × ℂ, (C₀ * ε) * P q.2 ∂μ.prod volume :=
      integral_mono_ae hF.norm hmajor hdom
    _ = (C₀ * ε) * (∫ r : ℂ, P r) := hi
    _ ≤ (C₀ * ε) * G := mul_le_mul_of_nonneg_left
      (integral_chartHeatGaussian_one_add_norm_pow_le hα 10) (mul_nonneg hC₀ hε.le)
    _ = _ := by ring



theorem exists_uniform_FirstCorrectionNormalizedAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : ℝ × ℂ → ℂ,
      AEStronglyMeasurable γ ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 0 →
        x + (ε * Real.sqrt (v * (1 - v))) • r ∈ closedBall z₀ R) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 1 →
        d ≤ ‖(ε * Real.sqrt (v * (1 - v))) • r‖) →
      let F : ℝ × ℂ → ℂ := fun q => γ q *
        ((((Real.pi ^ 2 * H x * ε ^ 2 * q.1)⁻¹ : ℝ) : ℂ) *
          chartHeatNormalizedDiagonalNumerator (Fm.A υ) H x q.1 q.2
            (ε * Real.sqrt (q.1 * (1 - q.1))))
      Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
        ‖(∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, F (v, r)) -
          chartHeatFirstDiagonalConstantNormalized (Fm.A υ) H x‖ ≤ C * ε := by
  obtain ⟨CD, hCD, hdefect⟩ := exists_uniform_ActualJetCutoffDefect_bound
    Fm hH hHpos hKΩ hd
  obtain ⟨CE, hCE, herror⟩ := exists_uniform_FirstCorrectionIntegralError_bound
    Fm hH hHpos hKΩ
  refine ⟨CD + CE, add_nonneg hCD hCE, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hdefect := hdefect υ hυ
  have herror := herror υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1 γ hγmeas hγ hsupport hγone
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let J : ℝ × ℂ → ℂ := fun q => chartHeatFirstDiagonalJetIntegrand A H x ε q.1 q.2
  let D : ℝ × ℂ → ℂ := fun q => (γ q - 1) * J q
  let E : ℝ × ℂ → ℂ := fun q => γ q * chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2
  let F : ℝ × ℂ → ℂ := fun q => γ q *
    ((((Real.pi ^ 2 * H x * ε ^ 2 * q.1)⁻¹ : ℝ) : ℂ) *
      chartHeatNormalizedDiagonalNumerator A H x q.1 q.2
        (ε * Real.sqrt (q.1 * (1 - q.1))))
  have hxA := hApos x (hKΩ hx)
  have hxH := hHpos x (hKΩ hx)
  have hJ : Integrable J (μ.prod volume) := integrable_chartHeatFirstDiagonalJetIntegrand hxA hxH hε
  obtain ⟨hD, hDb⟩ := hdefect x hx ε hε hε1 γ hγmeas hγ hγone
  have hEmeas := aestronglyMeasurable_chartHeatFirstCorrectionCutoffError hA.continuousOn hH hHpos
    x ε hγmeas (fun v hv r hr => hKΩ (hsupport v hv r hr))
  obtain ⟨hE, hEb⟩ := herror x hx ε hε γ hγ hsupport hEmeas
  have heq : F =ᵐ[μ.prod volume] (fun q => J q + D q + E q) := by
    have hvAE : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, q.1 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hvAE] with q hq
    dsimp only [F]
    rw [chartHeatFirstDiagonalNormalized_split hε.ne' hq.1 hq.2 hxH.ne']
    dsimp only [J, D, E, chartHeatFirstDiagonalJetIntegrand]
    ring
  have hF : Integrable F (μ.prod volume) := ((hJ.add hD).add hE).congr heq.symm
  refine ⟨hF, ?_⟩
  have hJint : (∫ q : ℝ × ℂ, J q ∂μ.prod volume) =
      chartHeatFirstDiagonalConstantNormalized A H x := by
    rw [integral_prod _ hJ]
    exact integral_chartHeatFirstDiagonalJetIntegrand hxA hxH hε
  have hFint : (∫ q : ℝ × ℂ, F q ∂μ.prod volume) =
      (∫ q : ℝ × ℂ, J q ∂μ.prod volume) +
        (∫ q : ℝ × ℂ, D q ∂μ.prod volume) + (∫ q : ℝ × ℂ, E q ∂μ.prod volume) := by
    have hJD : Integrable (fun q => J q + D q) (μ.prod volume) := hJ.add hD
    have hDi : Integrable D (μ.prod volume) := hD
    have hEi : Integrable E (μ.prod volume) := hE
    rw [integral_congr_ae heq, integral_add hJD hEi, integral_add hJ hDi]
  change ‖(∫ v : ℝ, (∫ r : ℂ, F (v, r)) ∂μ) - _‖ ≤ _
  rw [← integral_prod _ hF, hFint, hJint]
  have halg (a b c : ℂ) : a + b + c - a = b + c := by ring
  rw [halg, integral_prod _ hD, integral_prod _ hE]
  exact (norm_add_le _ _).trans ((add_le_add hDb hEb).trans_eq (by ring))



theorem exists_uniform_OriginalFirstCorrectionAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : ℝ × ℂ → ℂ, Measurable γ →
      (∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ, ‖γ (s,z)‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ, γ (s,z) ≠ 0 → z ∈ closedBall z₀ R) →
      (∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ, γ (s,z) ≠ 1 → d ≤ ‖z-x‖) →
      Integrable (fun q : ℝ × ℂ =>
          γ q * chartHeatFirstDiagonalDensity (Fm.A υ) H (ε ^ 2-q.1) q.1 x q.2)
          ((volume.restrict (Ioo (0 : ℝ) (ε ^ 2))).prod volume) ∧
        ‖chartHeatCutoffFirstDiagonalCorrection (Fm.A υ) H (fun s z => γ (s,z)) (ε ^ 2) x -
          chartHeatFirstDiagonalConstantNormalized (Fm.A υ) H x‖ ≤ C * ε := by
  obtain ⟨C, hC, hnormalized⟩ :=
    exists_uniform_FirstCorrectionNormalizedAsymptotic Fm hH hHpos hKΩ hd
  refine ⟨C, hC, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hnormalized := hnormalized υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε hε1 γ hγ hγbound hsupport hdefect
  have ht : 0 < ε ^ 2 := sq_pos_of_pos hε
  have ht1 : ε ^ 2 ≤ 1 := by nlinarith
  have hi := integrable_chartHeatOriginalFirstDiagonalProduct A H hA hH hApos hHpos
    (isCompact_closedBall z₀ R) hKΩ ht ht1 hx hγ.aestronglyMeasurable hγbound hsupport
  let Γ : ℝ × ℂ → ℂ := fun q =>
    γ (ε ^ 2 * q.1, x + (ε * Real.sqrt (q.1 * (1-q.1))) • q.2)
  have hΓ : Measurable Γ := hγ.comp
    (show Measurable (fun q : ℝ × ℂ =>
      (ε ^ 2 * q.1, x + (ε * Real.sqrt (q.1 * (1-q.1))) • q.2)) from by fun_prop)
  have htime (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      ε ^ 2 * v ∈ Ioo (0 : ℝ) (ε ^ 2) :=
    ⟨mul_pos ht hv.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hv.2 ht⟩
  have hΓbound (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) (r : ℂ) : ‖Γ (v,r)‖ ≤ 1 :=
    hγbound _ (htime v hv) _
  have hΓsupport (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) (r : ℂ) (hg : Γ (v,r) ≠ 0) :
      x + (ε * Real.sqrt (v * (1-v))) • r ∈ closedBall z₀ R :=
    hsupport _ (htime v hv) _ hg
  have hΓdefect (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) (r : ℂ) (hg : Γ (v,r) ≠ 1) :
      d ≤ ‖(ε * Real.sqrt (v * (1-v))) • r‖ := by
    simpa only [add_sub_cancel_left] using hdefect _ (htime v hv) _ hg
  obtain ⟨hni, hnb⟩ := hnormalized x hx ε hε hε1 Γ hΓ.aestronglyMeasurable
    hΓbound hΓsupport hΓdefect
  refine ⟨hi, ?_⟩
  rw [chartHeatCutoffFirstDiagonalCorrection_eq_normalized hH hApos hHpos hKΩ hx hε
    (fun s z => γ (s,z)) hsupport]
  exact hnb

end ArithCoh.Archimedean
