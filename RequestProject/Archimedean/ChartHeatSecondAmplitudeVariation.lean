module

public import RequestProject.Archimedean.ChartHeatSecondAmplitudeAlgebra
public import RequestProject.Archimedean.ChartHeatTwoPointMetricJet

/-! The actual variable-metric residual amplitude converges to its frozen
first jet, uniformly on compact disks. The estimate retains the relative
spatial displacement required for integrability at both time endpoints. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondRescaledAmplitude (A H : ℂ → ℝ) (x : ℂ)
    (ε v : ℝ) (p q : ℂ) : ℂ :=
  (((A (x + ε • p) - A (x + ε • q)) / ε : ℝ) : ℂ) *
      ((-(1 / v) + A (x + ε • q) * (‖p - q‖ ^ 2 / v ^ 2) : ℝ) : ℂ) +
    ((A (x + ε • q) * (1 / v) : ℝ) : ℂ) *
      chartHeatLogMetricDerivative H (x + ε • p) * (p - q)

def chartHeatSecondLinearAmplitude (A H : ℂ → ℝ) (x : ℂ)
    (v : ℝ) (p q : ℂ) : ℂ :=
  (fderiv ℝ A x (p - q) : ℂ) *
      ((-(1 / v) + A x * (‖p - q‖ ^ 2 / v ^ 2) : ℝ) : ℂ) +
    ((A x * (1 / v) : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * (p - q)

theorem exists_chartHeatSecondAmplitudeNormBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ v : ℝ, 0 < v → ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledAmplitude A H x ε v p q‖ ≤
          C * (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) ∧
        ‖chartHeatSecondLinearAmplitude A H x v p q‖ ≤
          C * (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) := by
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  intro x hx ε hε v hv p q hp hq
  have hdiff : x + ε • p - (x + ε • q) = ε • (p - q) := by
    rw [smul_sub]
    abel
  have hLip : |A (x + ε • p) - A (x + ε • q)| ≤ M * (ε * ‖p - q‖) := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le hDA
      (fun z hz => (hMb z hz).2.1) (convex_closedBall z₀ R) hq hp
    simpa only [Real.norm_eq_abs, hdiff, norm_smul, abs_of_pos hε] using h
  have hf : |(A (x + ε • p) - A (x + ε • q)) / ε| ≤ M * ‖p - q‖ := by
    rw [abs_div, abs_of_pos hε]
    apply (div_le_iff₀ hε).mpr
    simpa only [mul_assoc, mul_comm ε ‖p - q‖] using hLip
  have hf₀ : |fderiv ℝ A x (p - q)| ≤ M * ‖p - q‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hMb x hx).2.1 (norm_nonneg _))
  have hvar := chartHeatSecondAmplitude_bound hM
    (by positivity : 0 ≤ 1 / v) (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v ^ 2)
    (hMb _ hq).1 (hMb _ hp).2.2.2.1 hf
  have hlin := chartHeatSecondAmplitude_bound hM
    (by positivity : 0 ≤ 1 / v) (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v ^ 2)
    (hMb x hx).1 (hMb x hx).2.2.2.1 hf₀
  have hid : 2 * M ^ 2 * ‖p - q‖ * (1 / v + ‖p - q‖ ^ 2 / v ^ 2) =
      2 * M ^ 2 * (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) := by ring
  exact ⟨hvar.trans_eq hid, hlin.trans_eq hid⟩

/-- Every input to the comparison is produced from the original smooth
metric. There is no assumed amplitude remainder or heat expansion. -/
theorem exists_chartHeatSecondAmplitudeVariationBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ v : ℝ, 0 < v → ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledAmplitude A H x ε v p q -
          chartHeatSecondLinearAmplitude A H x v p q‖ ≤
        C * ε * (1 + ‖p‖ + ‖q‖) *
          (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) := by
  obtain ⟨L, hL, hjet⟩ := exists_chartHeatTwoPointMetricJetBound hA hH hHpos hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  have hDD (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      DifferentiableAt ℝ (chartHeatLogMetricDerivative H) z :=
    (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz)))
      (hHpos z (hKΩ hz)).ne').differentiableAt (by simp)
  have hALip (x z : ℂ) (hx : x ∈ closedBall z₀ R) (hz : z ∈ closedBall z₀ R) :
      |A z - A x| ≤ M * ‖z - x‖ := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le hDA
        (fun w hw => (hMb w hw).2.1) (convex_closedBall z₀ R) hx hz
  have hDLip (x z : ℂ) (hx : x ∈ closedBall z₀ R) (hz : z ∈ closedBall z₀ R) :
      ‖chartHeatLogMetricDerivative H z - chartHeatLogMetricDerivative H x‖ ≤
        M * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le hDD
      (fun w hw => (hMb w hw).2.2.2.2) (convex_closedBall z₀ R) hx hz
  refine ⟨2 * L * M + 2 * M ^ 2, by positivity, ?_⟩
  intro x hx ε hε v hv p q hp hq
  let S := 1 + ‖p‖ + ‖q‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpS : ‖p‖ ≤ S := by dsimp [S]; linarith [norm_nonneg q]
  have hqS : ‖q‖ ≤ S := by dsimp [S]; linarith [norm_nonneg p]
  have hρ : 0 ≤ ‖p - q‖ := norm_nonneg _
  have hρS : ‖p - q‖ ^ 2 + ‖q‖ * ‖p - q‖ ≤ 2 * S * ‖p - q‖ := by
    have h := norm_sub_le p q
    dsimp [S]
    nlinarith [norm_nonneg p, norm_nonneg q]
  have hdisp (r : ℂ) : ‖x + ε • r - x‖ = ε * ‖r‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hf : |(A (x + ε • p) - A (x + ε • q)) / ε - fderiv ℝ A x (p - q)| ≤
      (2 * L) * ε * S * ‖p - q‖ := by
    calc
      _ ≤ L * ε * (‖p - q‖ ^ 2 + ‖q‖ * ‖p - q‖) := hjet x hx ε hε p q hp hq
      _ ≤ L * ε * (2 * S * ‖p - q‖) :=
        mul_le_mul_of_nonneg_left hρS (mul_nonneg hL hε.le)
      _ = _ := by ring
  have hba : |A (x + ε • q) - A x| ≤ M * ε * S := by
    calc
      _ ≤ M * ‖x + ε • q - x‖ := hALip x _ hx hq
      _ = M * (ε * ‖q‖) := by rw [hdisp]
      _ ≤ M * (ε * S) := by gcongr
      _ = _ := by ring
  have hDDiff : ‖chartHeatLogMetricDerivative H (x + ε • p) -
      chartHeatLogMetricDerivative H x‖ ≤ M * ε * S := by
    calc
      _ ≤ M * ‖x + ε • p - x‖ := hDLip x _ hx hp
      _ = M * (ε * ‖p‖) := by rw [hdisp]
      _ ≤ M * (ε * S) := by gcongr
      _ = _ := by ring
  have hf₀ : |fderiv ℝ A x (p - q)| ≤ M * ‖p - q‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hMb x hx).2.1 hρ)
  have h := chartHeatSecondAmplitude_difference_bound hM (by positivity : 0 ≤ 2 * L)
    hε.le hS (by positivity : 0 ≤ 1 / v) (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v ^ 2)
    (hMb x hx).1 (hMb _ hq).1 (hMb _ hp).2.2.2.1 hf₀ hf hba hDDiff
  change ‖chartHeatSecondRescaledAmplitude A H x ε v p q -
      chartHeatSecondLinearAmplitude A H x v p q‖ ≤ _ at h
  calc
    _ ≤ ((2 * L) * M + 2 * M ^ 2) * ε * S * ‖p - q‖ *
        (1 / v + ‖p - q‖ ^ 2 / v ^ 2) := h
    _ = _ := by dsimp only [S]; ring

end ArithCoh.Archimedean
