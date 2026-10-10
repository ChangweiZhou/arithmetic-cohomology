module

public import RequestProject.Archimedean.ChartHeatOriginalFirstJointIntegrability
public import RequestProject.Archimedean.ChartHeatDiagonalIntegralRescaling
public import RequestProject.Archimedean.ChartHeatFirstCorrectionNormalizedAsymptotic

/-! Assembly for the literal original weighted first correction. Its joint
absolute integrability is established before the checked Haar identity is
used to transfer the genuine normalized metric expansion. The later original
curve attachment must reuse the published compact-positivity declaration. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatOriginalFirstCorrectionAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : ℝ × ℂ → ℂ, Measurable γ →
      (∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ, ‖γ (s,z)‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ, γ (s,z) ≠ 0 → z ∈ closedBall z₀ R) →
      (∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ, γ (s,z) ≠ 1 → d ≤ ‖z-x‖) →
      Integrable (fun q : ℝ × ℂ =>
          γ q * chartHeatFirstDiagonalDensity A H (ε ^ 2-q.1) q.1 x q.2)
          ((volume.restrict (Ioo (0 : ℝ) (ε ^ 2))).prod volume) ∧
        ‖chartHeatCutoffFirstDiagonalCorrection A H (fun s z => γ (s,z)) (ε ^ 2) x -
          chartHeatFirstDiagonalConstantNormalized A H x‖ ≤ C * ε := by
  obtain ⟨C, hC, hnormalized⟩ :=
    exists_chartHeatFirstCorrectionNormalizedAsymptotic hA hH hApos hHpos hKΩ hd
  refine ⟨C, hC, ?_⟩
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
