module

public import RequestProject.Archimedean.ChartHeatActualJetCutoffDefect
public import RequestProject.Archimedean.ChartHeatFirstCorrectionIntegralError
public import RequestProject.Archimedean.ChartHeatFirstDiagonalSplit

/-! The genuine local first-correction asymptotic, with an arbitrary bounded
chart cutoff equal to one near the diagonal. The coefficient is the actual
absolutely convergent metric-jet integral. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- Smoothness on the chart suffices for measurability of the cutoff error;
no behavior of the metric outside the chart is assumed. -/
theorem aestronglyMeasurable_chartHeatFirstCorrectionCutoffError
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContinuousOn A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (x : ℂ) (ε : ℝ) {γ : ℝ × ℂ → ℂ}
    (hγ : AEStronglyMeasurable γ ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume))
    (hsupport : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 0 →
      x + (ε * Real.sqrt (v * (1 - v))) • r ∈ Ω) :
    AEStronglyMeasurable (fun q : ℝ × ℂ => γ q *
      chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  classical
  let AA : ℂ → ℝ := (Ω : Set ℂ).piecewise A (fun _ => 0)
  let DD : ℂ → ℂ := (Ω : Set ℂ).piecewise (chartHeatLogMetricDerivative H) (fun _ => 0)
  have hAA : Measurable AA := hA.measurable_piecewise continuous_zero.continuousOn Ω.isOpen.measurableSet
  have hDc : ContinuousOn (chartHeatLogMetricDerivative H) Ω := fun z hz =>
    (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hz)) (hHpos z hz).ne').continuousAt.continuousWithinAt
  have hDD : Measurable DD := hDc.measurable_piecewise continuous_zero.continuousOn Ω.isOpen.measurableSet
  let δ : ℝ → ℝ := fun v => ε * Real.sqrt (v * (1 - v))
  have hδ : Measurable δ := by dsimp [δ]; fun_prop
  let z : ℝ × ℂ → ℂ := fun q => x + δ q.1 • q.2
  have hz : Measurable z := by dsimp [z, δ]; fun_prop
  let N : ℝ × ℂ → ℂ := fun q =>
    (((AA (z q) - A x : ℝ) : ℂ) * ((-1 + A x * (1 - q.1) * ‖q.2‖ ^ 2 : ℝ) : ℂ) +
      ((δ q.1 * A x : ℝ) : ℂ) * DD (z q) * q.2) *
        (chartHeatNormalizedDiagonalExponential (A x) (AA (z q)) q.1 q.2 : ℂ)
  have hN : Measurable N := by
    have hAZ := hAA.comp hz
    have hDZ := hDD.comp hz
    dsimp only [N]
    unfold chartHeatNormalizedDiagonalExponential
    fun_prop
  let E : ℝ × ℂ → ℂ := fun q =>
    (((Real.pi ^ 2 * H x * ε ^ 2 * q.1)⁻¹ : ℝ) : ℂ) *
      (N q - ((δ q.1 : ℝ) : ℂ) * chartHeatNormalizedDiagonalLinearJet A H x q.1 q.2 -
        ((δ q.1 : ℝ) : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet A H x q.1 q.2)
  have hE : Measurable E := by
    dsimp only [E]
    unfold chartHeatNormalizedDiagonalLinearJet chartHeatNormalizedDiagonalQuadraticJet
      chartHeatNormalizedAmplitudeLinearJet chartHeatNormalizedAmplitudeQuadraticJet
      chartHeatNormalizedExponentialLinearJet chartHeatNormalizedDiagonalExponential
    fun_prop
  apply (hγ.mul hE.aestronglyMeasurable).congr
  have hvAE : ∀ᵐ q : ℝ × ℂ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume,
      q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hvAE] with q hq
  change γ q * E q = γ q * chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2
  by_cases hzero : γ q = 0
  · simp only [hzero, zero_mul]
  · have hzΩ := hsupport q.1 hq q.2 hzero
    have hAz : AA (z q) = A (z q) := by
      change (if z q ∈ Ω then A (z q) else 0) = A (z q)
      exact if_pos hzΩ
    have hDz : DD (z q) = chartHeatLogMetricDerivative H (z q) := by
      change (if z q ∈ Ω then chartHeatLogMetricDerivative H (z q) else 0) = _
      exact if_pos hzΩ
    dsimp only [E, N]
    rw [hAz, hDz]
    simp only [Complex.ofReal_mul]
    rfl

/-- Uniform expansion of the actual normalized cutoff integral. Absolute
integrability and the O(ε) error are conclusions from smooth positive metrics. -/
theorem exists_chartHeatFirstCorrectionNormalizedAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : ℝ × ℂ → ℂ,
      AEStronglyMeasurable γ ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 0 →
        x + (ε * Real.sqrt (v * (1 - v))) • r ∈ closedBall z₀ R) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 1 →
        d ≤ ‖(ε * Real.sqrt (v * (1 - v))) • r‖) →
      let F : ℝ × ℂ → ℂ := fun q => γ q *
        ((((Real.pi ^ 2 * H x * ε ^ 2 * q.1)⁻¹ : ℝ) : ℂ) *
          chartHeatNormalizedDiagonalNumerator A H x q.1 q.2
            (ε * Real.sqrt (q.1 * (1 - q.1))))
      Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
        ‖(∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, F (v, r)) -
          chartHeatFirstDiagonalConstantNormalized A H x‖ ≤ C * ε := by
  obtain ⟨CD, hCD, hdefect⟩ := exists_chartHeatActualJetCutoffDefect_bound
    hA hH hApos hHpos hKΩ hd
  obtain ⟨CE, hCE, herror⟩ := exists_chartHeatFirstCorrectionIntegralError_bound
    hA hH hApos hHpos hKΩ
  refine ⟨CD + CE, add_nonneg hCD hCE, ?_⟩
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

end ArithCoh.Archimedean
