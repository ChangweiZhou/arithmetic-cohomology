module

public import RequestProject.Jorgenson.Degeneration.PlumbingSmoothMetricFamily

/-! # Both actual plumbing branches and uniform membership of the varying neck -/

@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The second coordinate pulls back the SAME first-coordinate metric by its actual Jacobian. -/
theorem neckDensity_second_spatial (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    iteratedFDeriv ℝ n
      (fun w => neckDensity τ A₁ A₂ (neckSwap τ w) * swapJacobian τ w) z =
      iteratedFDeriv ℝ n (neckDensity τ A₂ A₁) z := by
  have he : (fun w => neckDensity τ A₁ A₂ (neckSwap τ w) * swapJacobian τ w)
      =ᶠ[𝓝 z] neckDensity τ A₂ A₁ := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact neckDensity_transform τ A₂ A₁ hw
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

/-- The transformed original metric has the correct all-order second-branch cusp limit. -/
theorem neckDensity_second_spatial_uniform {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1)
    (A₁ A₂ : ℂ → ℝ) (hA : ∀ z ∈ K, ContDiffAt ℝ ∞ A₂ z) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      (fun w => neckDensity (τ t) A₁ A₂ (neckSwap (τ t) w) * swapJacobian (τ t) w) z)
      (iteratedFDeriv ℝ n (graftedCuspDensity A₂)) F K := by
  have h := neckDensity_spatial_uniform_graftedCusp τ hτ K hK hinside A₂ A₁ hA n
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with t ht
  intro z hz
  simpa only [neckDensity_second_spatial (τ t) A₁ A₂ (hinside z hz).1] using ht z hz

/-- Compact sets of either fixed punctured disk belong uniformly to the actual varying annulus. -/
theorem compact_eventually_neck {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) :
    ∀ᶠ t in F, K ⊆ (τ t).neck := by
  filter_upwards [compact_neck_separation τ hτ K hK (fun z hz => (hinside z hz).1)]
    with t ht
  intro z hz
  refine ⟨?_, (hinside z hz).2⟩
  have hs := ht z hz
  dsimp [Parameter.logLength] at hs
  apply (Real.log_lt_log_iff (norm_pos_iff.mpr (τ t).nonzero)
    (norm_pos_iff.mpr (hinside z hz).1)).mp
  linarith [log_two_pos]

open ArithCoh.Jorgenson.Degeneration.Conformal

/-- The SAME original global metric, expressed in the second plumbing coordinate. -/
theorem graftedMetric_second_spatial_uniform
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X)))
    {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1)
    (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      (fun w => (graftedMetric B (τ t) hfirst hsecond A).weight (Sum.inr ())
        (neckSwap (τ t) w) * swapJacobian (τ t) w) z)
      (iteratedFDeriv ℝ n (graftedCuspDensity (A.weight ⟨B.second, hsecond⟩))) F K := by
  apply neckDensity_second_spatial_uniform τ hτ K hK hinside
  intro z hz
  have hzt : z ∈ B.second.target := B.second_disk (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hinside z hz).2.le)
  exact (A.smooth ⟨B.second, hsecond⟩).contDiffAt (B.second.open_target.mem_nhds hzt)

end ArithCoh.Jorgenson.Degeneration.Plumbing
