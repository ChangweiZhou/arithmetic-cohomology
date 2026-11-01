module
public import RequestProject.Jorgenson.Degeneration.OriginalGraphProjections
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem originalGraph_action_of_input (T : E →ₗ.[ℂ] E) (g : T.graph) (x : E)
    (hx : originalGraphInput T g = x) :
    ∃ h : x ∈ T.domain, T ⟨x,h⟩ = originalGraphOutput T g := by
  subst x
  exact ⟨originalGraphInput_mem_domain T g,originalGraph_action T g⟩
end ArithCoh.Jorgenson.Degeneration
