module

public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedSpatialLimit
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspAdaptedFamily

/-! # Smooth convergence of the neck coefficient of the original global metric family -/

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- Every spatial derivative of the SAME original global grafted metric has its cusp limit. -/
theorem graftedMetric_neck_spatial_uniform {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hinside : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1)
    (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      ((graftedMetric B (τ t) hfirst hsecond A).weight (Sum.inr ())) z)
      (iteratedFDeriv ℝ n (graftedCuspDensity (A.weight ⟨B.first, hfirst⟩))) F K := by
  apply neckDensity_spatial_uniform_graftedCusp τ hτ K hK hinside
  intro z hz
  have hzt : z ∈ B.first.target := B.first_disk (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hinside z hz).2.le)
  exact (A.smooth ⟨B.first, hfirst⟩).contDiffAt (B.first.open_target.mem_nhds hzt)

end ArithCoh.Jorgenson.Degeneration.Plumbing
