module

public import RequestProject.Archimedean.ChartHeatMetricBounds
public import RequestProject.Archimedean.ChartHeatMetricTaylor

/-! The coefficient difference in the retained second correction preserves
the relative spatial displacement. All constants come from actual metrics. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatTwoPointMetricJetBound {Ω : Opens ℂ} {A H : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      |(A (x + ε • p) - A (x + ε • q)) / ε - fderiv ℝ A x (p - q)| ≤
        C * ε * (‖p - q‖ ^ 2 + ‖q‖ * ‖p - q‖) := by
  obtain ⟨CA, hCA, hTaylor⟩ := exists_chartHeatFirstOrderTaylorBound hA hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      DifferentiableAt ℝ (fderiv ℝ A) z :=
    ((hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  have hDLip (x : ℂ) (hx : x ∈ closedBall z₀ R)
      (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      ‖fderiv ℝ A z - fderiv ℝ A x‖ ≤ M * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le hDA
      (fun w hw => (hMb w hw).2.2.1) (convex_closedBall z₀ R) hx hz
  refine ⟨CA + M, add_nonneg hCA hM0, ?_⟩
  intro x hx ε hε p q hp hq
  let y := x + ε • p
  let z := x + ε • q
  have hyz : y - z = ε • (p - q) := by
    dsimp only [y, z]
    rw [smul_sub]
    abel
  have hzx : z - x = ε • q := by
    dsimp only [z]
    abel
  have hnyz : ‖y - z‖ = ε * ‖p - q‖ := by
    rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hnzx : ‖z - x‖ = ε * ‖q‖ := by
    rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hlinear : fderiv ℝ A x (y - z) = ε * fderiv ℝ A x (p - q) := by
    rw [hyz]
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul ε (p - q)
  have hTA : |A y - A z - fderiv ℝ A z (y - z)| ≤ CA * (ε * ‖p - q‖) ^ 2 := by
    simpa only [Real.norm_eq_abs, hnyz] using hTaylor z hq y hp
  have hDdiff : |fderiv ℝ A z (y - z) - fderiv ℝ A x (y - z)| ≤
      (M * (ε * ‖q‖)) * (ε * ‖p - q‖) := by
    have h := ((fderiv ℝ A z - fderiv ℝ A x).le_opNorm (y - z)).trans
      (mul_le_mul_of_nonneg_right (hDLip x hx z hq) (norm_nonneg _))
    simpa only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs, hnyz, hnzx] using h
  have hid : A y - A z - fderiv ℝ A x (y - z) =
      (A y - A z - fderiv ℝ A z (y - z)) +
        (fderiv ℝ A z (y - z) - fderiv ℝ A x (y - z)) := by ring
  have hrem : |A y - A z - fderiv ℝ A x (y - z)| ≤
      CA * (ε * ‖p - q‖) ^ 2 + (M * (ε * ‖q‖)) * (ε * ‖p - q‖) := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hTA hDdiff)
  have hquot : (A y - A z) / ε - fderiv ℝ A x (p - q) =
      (A y - A z - fderiv ℝ A x (y - z)) / ε := by
    rw [hlinear]
    field_simp [hε.ne']
  change |(A y - A z) / ε - fderiv ℝ A x (p - q)| ≤ _
  rw [hquot, abs_div, abs_of_pos hε]
  calc
    _ ≤ (CA * (ε * ‖p - q‖) ^ 2 +
        (M * (ε * ‖q‖)) * (ε * ‖p - q‖)) / ε :=
      div_le_div_of_nonneg_right hrem hε.le
    _ = ε * (CA * ‖p - q‖ ^ 2 + M * (‖q‖ * ‖p - q‖)) := by
      field_simp [hε.ne']
      <;> ring
    _ ≤ ε * ((CA + M) * ‖p - q‖ ^ 2 + (CA + M) * (‖q‖ * ‖p - q‖)) := by
      gcongr <;> linarith
    _ = _ := by ring

end ArithCoh.Archimedean
