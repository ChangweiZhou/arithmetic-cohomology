module
public import RequestProject.Jorgenson.Degeneration.SpinCentralModeHeatAction
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffOutput
@[expose] public noncomputable section
open Set Topology UniformSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (τ : Plumbing.Parameter) (n : ℤ)
    (ψ : 𝓓(centralLogStrip τ,ℂ))
    (hψ : star (radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ))) =
      radialTestBoundedContinuous (plumbingRadialTest τ (centralProfile τ ψ)))
    (hψ' : star (radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ)))) =
      radialTestBoundedContinuous (testDeriv (plumbingRadialTest τ (centralProfile τ ψ))))
    {t : ℝ} (ht : 0 < t) (u : RadialL2) 
local notation "ell" => 2*Real.pi*(Real.pi/τ.logLength)
local notation "hEll" => plumbingModeLength_ne_zero τ
local notation "k" => Cylinder.frequency n (1/2)
local notation "φ" => plumbingRadialTest τ (centralProfile τ ψ)
local notation "H" => radialModeHeat ell hEll n t u
local notation "Φ" => radialBoundedMultiplier (radialTestBoundedContinuous φ)
local notation "Ψ" => radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
local notation "Ω" => radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))

theorem centralModeHeatCompletion_commutator :
    radialCutoffOutputIdentity ell k hEll φ
      ⟨H,radialModeHeat_mem_originalDomain ell hEll n ht u⟩
      (Plumbing.plumbingSpinCompletedRadialSecondGraphOutput τ n
        (centralModeHeatCompletion τ n ψ hψ hψ' ht u)) := by
  exact radialCutoffOutput_of_action ell k hEll φ hψ hψ'
    ⟨H,radialModeHeat_mem_originalDomain ell hEll n ht u⟩ _
    (centralModeHeatCompletion_originalAction τ n ψ hψ hψ' ht u)
end ArithCoh.Jorgenson.Degeneration.Spin
