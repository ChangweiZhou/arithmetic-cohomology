module

public import RequestProject.Archimedean.ChartHeatLogMetricDerivative
public import RequestProject.Archimedean.ChartHeatPositiveMetricBounds
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith

/-! Fresh common bounds on actual metric derivatives over a compact disk. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatMetricJetBounds {Ω : Opens ℂ} {A H : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ M, 1 ≤ M ∧ ∀ x ∈ closedBall z₀ R,
      |A x| ≤ M ∧ ‖fderiv ℝ A x‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M ∧
        ‖chartHeatLogMetricDerivative H x‖ ≤ M ∧
        ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖ ≤ M := by
  have hDA : ContDiffOn ℝ ∞ (fderiv ℝ A) Ω := by
    intro x hx
    exact ((hA.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).contDiffWithinAt
  have hDDA : ContinuousOn (fderiv ℝ (fderiv ℝ A)) Ω := by
    intro x hx
    exact ((hDA.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hDDAn : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ A) x‖) Ω :=
    (@continuous_norm (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) _).comp_continuousOn hDDA
  have hD : ContDiffOn ℝ ∞ (chartHeatLogMetricDerivative H) Ω := by
    intro x hx
    exact (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hx)) (hHpos x hx).ne').contDiffWithinAt
  have hDD : ContinuousOn (fderiv ℝ (chartHeatLogMetricDerivative H)) Ω := by
    intro x hx
    exact ((hD.contDiffAt (Ω.isOpen.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt
  let S : ℂ → ℝ := fun x => |A x| + ‖fderiv ℝ A x‖ +
    ‖fderiv ℝ (fderiv ℝ A) x‖ + ‖chartHeatLogMetricDerivative H x‖ +
    ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖
  have hS : ContinuousOn S Ω :=
    (((hA.continuousOn.abs.add hDA.continuousOn.norm).add hDDAn).add
      hD.continuousOn.norm).add hDD.norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ R).bddAbove_image (hS.mono hKΩ)
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro x hx
  have hb : S x ≤ max B 1 :=
    (hB (Set.mem_image_of_mem S hx)).trans (le_max_left _ _)
  dsimp [S] at hb
  have h₀ := abs_nonneg (A x)
  have h₁ := norm_nonneg (fderiv ℝ A x)
  have h₂ := norm_nonneg (fderiv ℝ (fderiv ℝ A) x)
  have h₃ := norm_nonneg (chartHeatLogMetricDerivative H x)
  have h₄ := norm_nonneg (fderiv ℝ (chartHeatLogMetricDerivative H) x)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ArithCoh.Archimedean
