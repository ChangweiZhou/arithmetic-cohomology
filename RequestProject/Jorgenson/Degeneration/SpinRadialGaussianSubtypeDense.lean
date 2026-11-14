module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianGraphDense
public import RequestProject.Jorgenson.Degeneration.OriginalGraphProjections
public import Mathlib.Topology.Maps.Basic
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "L" => closedRadialLaplacian ℓ 0 hℓ

def positiveGaussianOriginalGraph (p : {t : ℝ // 0 < t} × RadialTest) : (L).graph :=
  ⟨(radialGaussianOperator p.1.val p.1.property (testL2 p.2),
      -radialGaussianSecondOperator p.1.val p.1.property (testL2 p.2)),
    radialGaussianOperator_full_original_graph ℓ hℓ p.1.property (testL2 p.2)⟩

theorem positiveGaussianOriginalGraph_dense : DenseRange (positiveGaussianOriginalGraph ℓ hℓ) := by
  intro g
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  rw [← Set.range_comp]
  change g.val ∈ closure positiveGaussianTestGraphs
  have h := originalFreeGraph_gaussian_test_dense ℓ hℓ
    ⟨originalGraphInput L g,originalGraphInput_mem_domain L g⟩
  change (originalGraphInput L g,L ⟨originalGraphInput L g,originalGraphInput_mem_domain L g⟩) ∈
    closure positiveGaussianTestGraphs at h
  rw [originalGraph_action] at h
  exact h
end ArithCoh.Jorgenson.Degeneration.Spin
