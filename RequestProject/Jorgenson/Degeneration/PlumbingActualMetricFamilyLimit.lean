module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspGlobalMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingTwoBranchMetricLimit

/-! # All-order convergence to the SAME constructed global cusp-limit metric -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

theorem graftedMetric_first_to_cuspGlobalMetric {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hi : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      ((graftedMetric B (τ t) hfirst hsecond A).weight (Sum.inr ())) z)
      (iteratedFDeriv ℝ n ((cuspGlobalMetric B hfirst hsecond A).weight (Sum.inr false))) F K :=
  graftedMetric_neck_spatial_uniform B hfirst hsecond A τ hτ K hK hi n

theorem graftedMetric_second_to_cuspGlobalMetric {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (hi : ∀ z ∈ K, z ≠ 0 ∧ ‖z‖ < 1) (n : ℕ) :
    TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ n
      (fun w => (graftedMetric B (τ t) hfirst hsecond A).weight (Sum.inr ())
        (neckSwap (τ t) w) * swapJacobian (τ t) w) z)
      (iteratedFDeriv ℝ n ((cuspGlobalMetric B hfirst hsecond A).weight (Sum.inr true))) F K :=
  graftedMetric_second_spatial_uniform B hfirst hsecond A τ hτ K hK hi n

theorem graftedMetric_exterior_cuspGlobalMetric (τ : Parameter) (i : BaseMetricIndex X) :
    (graftedMetric B τ hfirst hsecond A).weight (Sum.inl i) =
      (cuspGlobalMetric B hfirst hsecond A).weight (Sum.inl i) := rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
