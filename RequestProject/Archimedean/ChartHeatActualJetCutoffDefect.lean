module

public import RequestProject.Archimedean.ChartHeatCutoffJetDefect
public import RequestProject.Archimedean.ChartHeatDiagonalJetUniformBounds
public import RequestProject.Archimedean.ChartHeatTimeHalfPowerIntegral

/-! The cutoff defect for the actual metric jets is uniformly O(ε).
The estimate uses a geometric neighborhood where the cutoff equals one,
without assuming radial symmetry or a heat expansion. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- Actual positive smooth metrics and a positive inner cutoff radius produce
a uniform integrable defect of order ε on a compact disk. -/
theorem exists_chartHeatActualJetCutoffDefect_bound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : ℝ × ℂ → ℂ,
      AEStronglyMeasurable γ ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 1 →
        d ≤ ‖(ε * Real.sqrt (v * (1 - v))) • r‖) →
      Integrable (fun q : ℝ × ℂ => (γ q - 1) *
        chartHeatFirstDiagonalJetIntegrand A H x ε q.1 q.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
      ‖∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, (γ (v, r) - 1) *
        chartHeatFirstDiagonalJetIntegrand A H x ε v r‖ ≤ C * ε := by
  obtain ⟨a, ha, C₁, hC₁, C₂, hC₂, hjet⟩ :=
    exists_chartHeatFirstDiagonalJetIntegrand_bound hA hH hApos hHpos hKΩ
  let G := chartHeatGaussianPolynomialConstant (a / 2) 6 * (2 * Real.pi / (a / 2))
  let b := (a / 2) * d ^ 2
  have hG : 0 ≤ G := by dsimp [G, chartHeatGaussianPolynomialConstant]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨2 * G * (2 * C₁ + C₂) / b, by positivity, ?_⟩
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

end ArithCoh.Archimedean
