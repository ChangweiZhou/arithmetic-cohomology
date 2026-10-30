module
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation
public import RequestProject.Jorgenson.Degeneration.OriginalGraphProjections
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "L₀" => closedRadialLaplacian ℓ 0 hℓ
local notation "L" => closedRadialLaplacian ℓ k hℓ

def radialPotentialGraphMap : (RadialL2 × RadialL2) →L[ℂ] (RadialL2 × RadialL2) :=
  (ContinuousLinearMap.fst ℂ RadialL2 RadialL2).prod
    ((ContinuousLinearMap.snd ℂ RadialL2 RadialL2) +
      ((radialPotentialMultiplier ℓ k hℓ).comp (ContinuousLinearMap.fst ℂ RadialL2 RadialL2)))

theorem radialPotentialGraphMap_mem (g : (L₀).graph) :
    radialPotentialGraphMap ℓ k hℓ g.val ∈ (L).graph := by
  let u : (L₀).domain := ⟨originalGraphInput L₀ g,originalGraphInput_mem_domain L₀ g⟩
  obtain ⟨hu,he⟩ := freeLaplacian_spin_domain_action ℓ k hℓ u
  have h := (L).mem_graph ⟨(u : RadialL2),hu⟩
  rw [he] at h
  have he₀ : L₀ u = originalGraphOutput L₀ g := originalGraph_action L₀ g
  rw [he₀] at h
  exact h
end ArithCoh.Jorgenson.Degeneration.Spin
