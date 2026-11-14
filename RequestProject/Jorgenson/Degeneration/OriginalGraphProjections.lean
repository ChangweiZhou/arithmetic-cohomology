module
public import RequestProject.Jorgenson.Degeneration.ClosedOperatorTestGraph
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def originalGraphInput (T : E →ₗ.[ℂ] E) : T.graph →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E E).comp T.graph.subtypeL

def originalGraphOutput (T : E →ₗ.[ℂ] E) : T.graph →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ E E).comp T.graph.subtypeL

@[simp] theorem originalGraphInput_apply (T : E →ₗ.[ℂ] E) (v : T.graph) :
    originalGraphInput T v = v.val.1 := rfl
@[simp] theorem originalGraphOutput_apply (T : E →ₗ.[ℂ] E) (v : T.graph) :
    originalGraphOutput T v = v.val.2 := rfl
theorem originalGraphInput_mem_domain (T : E →ₗ.[ℂ] E) (v : T.graph) :
    originalGraphInput T v ∈ T.domain :=
  LinearPMap.mem_domain_of_mem_graph (f := T) v.property

theorem originalGraph_action (T : E →ₗ.[ℂ] E) (v : T.graph) :
    T ⟨originalGraphInput T v, originalGraphInput_mem_domain T v⟩ = originalGraphOutput T v := by
  apply T.mem_graph_snd_inj (T.mem_graph
    ⟨originalGraphInput T v, originalGraphInput_mem_domain T v⟩) v.property
  rfl
end ArithCoh.Jorgenson.Degeneration

