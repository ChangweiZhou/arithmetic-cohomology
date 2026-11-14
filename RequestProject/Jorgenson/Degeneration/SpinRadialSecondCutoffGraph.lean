module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGraphDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffLaplacian
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "L" => closedRadialLaplacian ℓ 0 hℓ

def radialFreeCutoffGraph (φ : RadialTest) : (L).graph →L[ℂ] (RadialL2 × RadialL2) :=
  let Φ := radialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  let Ω := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
  (Φ.comp (originalGraphInput L)).prod
    ((Φ.comp (originalGraphOutput L)) -
      ((Ψ.comp (radialGraphDerivative ℓ 0 hℓ)) + (Ψ.comp (radialGraphDerivative ℓ 0 hℓ))) -
        (Ω.comp (originalGraphInput L)))

theorem radialFreeCutoffGraph_mem (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ' : star (radialTestBoundedContinuous (testDeriv φ)) =
      radialTestBoundedContinuous (testDeriv φ)) (g : (L).graph) :
    radialFreeCutoffGraph ℓ hℓ φ g ∈ (L).graph := by
  let u : (L).domain := ⟨originalGraphInput L g,originalGraphInput_mem_domain L g⟩
  obtain ⟨hu,hc,he⟩ := closedFreeLaplacian_cutoff_domain_action ℓ hℓ φ hφ hφ' u
  have h := (L).mem_graph
    ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2),hc⟩
  rw [he] at h
  have hLu : L u = originalGraphOutput L g := originalGraph_action L g
  rw [hLu] at h
  exact h
end ArithCoh.Jorgenson.Degeneration.Spin
