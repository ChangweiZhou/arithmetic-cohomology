module

public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Genuine cutoffs for the local diagonal calculation. The target disk is
strictly inside the source disk, so one positive neighborhood radius works
for every target point. No cutoff existence is inferred on the outer boundary. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartHeatNestedDiskCutoff (z₀ : ℂ) {r R : ℝ} (hgap : r < R) :
    ∃ d > 0, ∃ ψ : 𝓓((⟨ball z₀ R, isOpen_ball⟩ : Opens ℂ), ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧
      (∀ z : ℂ, ψ z ≠ 0 → z ∈ closedBall z₀ R) ∧
      (∀ x ∈ closedBall z₀ r, ∀ z : ℂ, ψ z ≠ 1 → d ≤ ‖z-x‖) := by
  let d := (R-r)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let U : Opens ℂ := ⟨ball z₀ R, isOpen_ball⟩
  let S : Set ℂ := closedBall z₀ (r+d)
  have hS : IsCompact S := isCompact_closedBall z₀ (r+d)
  have hsub : S ⊆ U := by
    intro z hz
    change dist z z₀ < R
    have hz' : dist z z₀ ≤ r+d := hz
    dsimp [d] at hz'
    linarith
  let ψ := chartCompactTargetCutoff U S hS hsub
  refine ⟨d, hd, ψ, ?_, ?_, ?_⟩
  · exact chartCompactTargetCutoff_norm_le U S hS hsub
  · intro z hz
    have hzU := ψ.tsupport_subset (subset_tsupport ψ (Function.mem_support.mpr hz))
    change dist z z₀ ≤ R
    exact (show dist z z₀ < R from hzU).le
  · intro x hx z hz
    by_contra hfar
    have hnear : dist z x < d := by
      simpa only [dist_eq_norm] using lt_of_not_ge hfar
    have hzS : z ∈ S := by
      change dist z z₀ ≤ r+d
      calc
        dist z z₀ ≤ dist z x + dist x z₀ := dist_triangle z x z₀
        _ ≤ d+r := add_le_add hnear.le hx
        _ = r+d := by ring
    exact hz (chartCompactTargetCutoff_eq_one U S hS hsub hzS)

end ArithCoh.Archimedean
