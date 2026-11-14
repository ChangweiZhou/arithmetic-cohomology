module
public import RequestProject.Jorgenson.Degeneration.SpinCentralCutoffTransfer
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinSecondGraphMaps
@[expose] public noncomputable section
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem centralCutoffSecondGraph_mem_range (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ)) (f : RadialTest)
    (g : (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength))
      (Cylinder.frequency n (1/2)) (plumbingModeLength_ne_zero τ)).graph)
    (hg : g.val.1 = radialBoundedMultiplier
      (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) (testL2 f)) :
    g ∈ (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n).range := by
  refine ⟨centralCutoffLogTest τ ψ f,?_⟩
  apply Subtype.ext
  have hi : (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n
      (centralCutoffLogTest τ ψ f)).val.1 = g.val.1 := by
    change testL2 (plumbingRadialTest τ (centralProfile τ (centralCutoffLogTest τ ψ f))) = _
    rw [hg,centralCutoffLogTest_multiplier]
  exact Prod.ext hi ((closedRadialLaplacian _ _ _).mem_graph_snd_inj'
    (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n
      (centralCutoffLogTest τ ψ f)).property g.property hi)
end ArithCoh.Jorgenson.Degeneration.Spin
