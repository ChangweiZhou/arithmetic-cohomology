module
public import RequestProject.Jorgenson.Degeneration.SpinCentralCutoffCompletion
@[expose] public noncomputable section
open Set Topology UniformSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
def centralCutoffGraphCompletion (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    (g : (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) 0
      (plumbingModeLength_ne_zero τ)).graph) :
Completion (LinearMap.range (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n)) :=
  (centralCutoffGraph_completion_exists τ n ψ hψ hψ' g).choose

theorem centralCutoffGraphCompletion_action (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    (g : (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) 0
      (plumbingModeLength_ne_zero τ)).graph) :
    (Plumbing.plumbingSpinCompletedRadialSecondGraph τ n (centralCutoffGraphCompletion τ n ψ hψ hψ' g)).val =
        radialPotentialGraphMap (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2))
          (plumbingModeLength_ne_zero τ)
          (radialFreeCutoffGraph (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ)
            (plumbingRadialTest τ (centralProfile τ ψ)) g) :=
  (centralCutoffGraph_completion_exists τ n ψ hψ hψ' g).choose_spec
end ArithCoh.Jorgenson.Degeneration.Spin
