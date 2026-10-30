module
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeHeat
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialModeHeatFreeGraph (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ}
    (ht : 0 < t) (u : RadialL2) : (closedRadialLaplacian ℓ 0 hℓ).graph := by
  let v : (closedRadialLaplacian ℓ (Cylinder.frequency n (1/2)) hℓ).domain :=
    ⟨radialModeHeat ℓ hℓ n t u,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩
  refine ⟨((v : RadialL2),closedRadialLaplacian ℓ (Cylinder.frequency n (1/2)) hℓ v -
      radialPotentialMultiplier ℓ (Cylinder.frequency n (1/2)) hℓ v),?_⟩
  obtain ⟨hv,he⟩ := spinLaplacian_free_domain_action ℓ (Cylinder.frequency n (1/2)) hℓ v
  exact he ▸ (closedRadialLaplacian ℓ 0 hℓ).mem_graph ⟨(v : RadialL2),hv⟩

theorem radialModeHeatFreeGraph_input (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ}
    (ht : 0 < t) (u : RadialL2) :
    (radialModeHeatFreeGraph ℓ hℓ n ht u).val.1 = radialModeHeat ℓ hℓ n t u := rfl
end ArithCoh.Jorgenson.Degeneration.Spin
