module
public import RequestProject.Jorgenson.Degeneration.SpinCentralModeHeatCompletion
public import RequestProject.Jorgenson.Degeneration.OriginalGraphInputAction
@[expose] public noncomputable section
open Set Topology UniformSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
theorem centralModeHeatCompletion_originalAction (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ∃ hc : radialBoundedMultiplier (radialTestBoundedContinuous
        (plumbingRadialTest τ (centralProfile τ ψ)))
        (radialModeHeat (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ) n t u) ∈ (closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2)) (plumbingModeLength_ne_zero τ)).domain,
      closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength)) (Cylinder.frequency n (1/2)) (plumbingModeLength_ne_zero τ)
        ⟨radialBoundedMultiplier (radialTestBoundedContinuous
        (plumbingRadialTest τ (centralProfile τ ψ)))
        (radialModeHeat (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ) n t u),hc⟩ = Plumbing.plumbingSpinCompletedRadialSecondGraphOutput τ n
          (centralModeHeatCompletion τ n ψ hψ hψ' ht u) := by
  exact originalGraph_action_of_input _
    (Plumbing.plumbingSpinCompletedRadialSecondGraph τ n (centralModeHeatCompletion τ n ψ hψ hψ' ht u)) _
    (centralModeHeatCompletion_input τ n ψ hψ hψ' ht u)
end ArithCoh.Jorgenson.Degeneration.Spin
