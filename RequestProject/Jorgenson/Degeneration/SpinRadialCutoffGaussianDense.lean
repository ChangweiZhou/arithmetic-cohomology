module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianSubtypeDense
public import RequestProject.Jorgenson.Degeneration.SpinRadialSecondCutoffGraph
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialFreeCutoffGraph_gaussian_dense (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (φ : RadialTest) (g : (closedRadialLaplacian ℓ 0 hℓ).graph) :
    radialFreeCutoffGraph ℓ hℓ φ g ∈ closure
      (Set.range (fun p : {t : ℝ // 0 < t} × RadialTest =>
        radialFreeCutoffGraph ℓ hℓ φ (positiveGaussianOriginalGraph ℓ hℓ p))) := by
  have h := mem_closure_image (radialFreeCutoffGraph ℓ hℓ φ).continuous.continuousAt
    (positiveGaussianOriginalGraph_dense ℓ hℓ g)
  rwa [← Set.range_comp] at h
end ArithCoh.Jorgenson.Degeneration.Spin
