module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffGaussianDense
public import RequestProject.Jorgenson.Degeneration.SpinRadialPotentialGraph
public import RequestProject.Jorgenson.Degeneration.SpinCentralGaussianGraph
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem centralCutoffGraph_mem_supportedClosure (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    (g : (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) 0
      (plumbingModeLength_ne_zero τ)).graph) :
    radialPotentialGraphMap (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
      (plumbingModeLength_ne_zero τ)
      (radialFreeCutoffGraph (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ)
        (plumbingRadialTest τ (centralProfile τ ψ)) g) ∈ closure
      (Set.range (fun v : 𝓓(centralLogStrip τ,ℂ) =>
        (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n v).val)) := by
  let ℓ := 2*Real.pi*(Real.pi/τ.logLength)
  let hℓ := plumbingModeLength_ne_zero τ
  let φ := plumbingRadialTest τ (centralProfile τ ψ)
  let K := radialFreeCutoffGraph ℓ hℓ φ
  let V := radialPotentialGraphMap ℓ (Cylinder.frequency n (1/2)) hℓ
  have h := mem_closure_image V.continuous.continuousAt
    (radialFreeCutoffGraph_gaussian_dense ℓ hℓ φ g)
  apply closure_mono ?_ h
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  let v := centralSmoothCutoffLogTest τ ψ (radialGaussianSmoothedTest p.1.val p.2)
    (radialGaussianSmoothedTest_contDiff p.1.val p.2)
  have hm := radialPotentialGraphMap_mem ℓ (Cylinder.frequency n (1/2)) hℓ
    ⟨K (positiveGaussianOriginalGraph ℓ hℓ p),
      radialFreeCutoffGraph_mem ℓ hℓ φ hψ hψ' (positiveGaussianOriginalGraph ℓ hℓ p)⟩
  have hi : (V (K (positiveGaussianOriginalGraph ℓ hℓ p))).1 =
      (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n v).val.1 :=
    centralGaussianCutoff_actualTest τ ψ p.1.property p.2
  have he := Prod.ext hi ((closedRadialLaplacian ℓ (Cylinder.frequency n (1/2)) hℓ).mem_graph_snd_inj'
    hm (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n v).property hi)
  exact ⟨v,he.symm⟩
end ArithCoh.Jorgenson.Degeneration.Spin
