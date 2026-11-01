module
public import RequestProject.Jorgenson.Degeneration.SpinCentralCutoffGraphClosure
public import RequestProject.Jorgenson.Degeneration.OriginalCompletionSubtypeRange
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinSecondGraphComparison
@[expose] public noncomputable section
open Set Topology UniformSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem centralCutoffGraph_completion_exists (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    (g : (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) 0
      (plumbingModeLength_ne_zero τ)).graph) :
    ∃ u : Completion (LinearMap.range (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n)),
      (Plumbing.plumbingSpinCompletedRadialSecondGraph τ n u).val =
        radialPotentialGraphMap (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
          (plumbingModeLength_ne_zero τ)
          (radialFreeCutoffGraph (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ)
            (plumbingRadialTest τ (centralProfile τ ψ)) g) := by
  let ℓ := 2*Real.pi*(Real.pi/τ.logLength)
  let hℓ := plumbingModeLength_ne_zero τ
  let φ := plumbingRadialTest τ (centralProfile τ ψ)
  let L := closedRadialLaplacian ℓ (Cylinder.frequency n (1/2)) hℓ
  let RS := Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n
  let z : L.graph := ⟨radialPotentialGraphMap ℓ (Cylinder.frequency n (1/2)) hℓ
      (radialFreeCutoffGraph ℓ hℓ φ g),
    radialPotentialGraphMap_mem ℓ (Cylinder.frequency n (1/2)) hℓ
      ⟨radialFreeCutoffGraph ℓ hℓ φ g,radialFreeCutoffGraph_mem ℓ hℓ φ hψ hψ' g⟩⟩
  have hz : z ∈ closure (LinearMap.range RS : Set L.graph) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      LinearMap.coe_range,← Set.range_comp]
    exact centralCutoffGraph_mem_supportedClosure τ n ψ hψ hψ' g
  letI : CompleteSpace L.graph := originalSelfAdjointGraphComplete L
    (closedRadialLaplacian_isSelfAdjoint ℓ (Cylinder.frequency n (1/2)) hℓ)
  obtain ⟨u,hu⟩ := originalCompletionSubtype_exists (LinearMap.range RS) hz
  exact ⟨u,congrArg Subtype.val hu⟩
end ArithCoh.Jorgenson.Degeneration.Spin
