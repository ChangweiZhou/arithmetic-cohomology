module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffSpinLaplacian
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
local notation "L" => closedRadialLaplacian ℓ k hℓ
local notation "Φ" => radialBoundedMultiplier (radialTestBoundedContinuous φ)
local notation "Ψ" => radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
local notation "Ω" => radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))

def radialCutoffOutputIdentity (u : (L).domain) (y : RadialL2) : Prop :=
  ∃ hD : (u : RadialL2) ∈ (closedFactor ℓ 0 hℓ).domain,
    y = Φ (L u) -
      (Ψ (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hD⟩) +
        Ψ (closedFactor ℓ 0 hℓ ⟨(u : RadialL2),hD⟩)) - Ω (u : RadialL2)

theorem radialCutoffOutput_of_action
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ' : star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ))
    (u : (L).domain) (y : RadialL2)
    (hy : ∃ hc : Φ (u : RadialL2) ∈ (L).domain, L ⟨Φ (u : RadialL2),hc⟩ = y) :
    radialCutoffOutputIdentity ℓ k hℓ φ u y := by
  obtain ⟨hc,he⟩ := hy
  obtain ⟨hD,hc',he'⟩ := closedSpinLaplacian_cutoff_domain_action ℓ k hℓ φ hφ hφ' u
  exact ⟨hD,he.symm.trans he'⟩
end ArithCoh.Jorgenson.Degeneration.Spin
