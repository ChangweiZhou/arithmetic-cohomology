module
public import RequestProject.Jorgenson.Degeneration.SpinCentralCutoffChoice
public import RequestProject.Jorgenson.Degeneration.SpinRadialHeatFreeGraph
@[expose] public noncomputable section
open Set Topology UniformSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
def centralModeHeatCompletion (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    Completion (LinearMap.range (Plumbing.plumbingSpinCentralRadialSecondGraphLinear τ n)) :=
  centralCutoffGraphCompletion τ n ψ hψ hψ' (radialModeHeatFreeGraph (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ) n ht u)

theorem centralModeHeatCompletion_input (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    Plumbing.plumbingSpinCompletedRadialSecondGraphInput τ n
      (centralModeHeatCompletion τ n ψ hψ hψ' ht u) =
      radialBoundedMultiplier (radialTestBoundedContinuous
        (plumbingRadialTest τ (centralProfile τ ψ)))
        (radialModeHeat (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ) n t u) := by
  exact congrArg Prod.fst (centralCutoffGraphCompletion_action τ n ψ hψ hψ' (radialModeHeatFreeGraph (2*Real.pi*(Real.pi/τ.logLength)) (plumbingModeLength_ne_zero τ) n ht u))
end ArithCoh.Jorgenson.Degeneration.Spin
