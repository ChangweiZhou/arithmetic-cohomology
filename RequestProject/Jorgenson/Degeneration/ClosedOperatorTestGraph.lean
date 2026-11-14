module
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def originalOperatorTestGraph (T : E →ₗ.[ℂ] E) (U : V →ₗ[ℂ] E)
    (hU : ∀ v, U v ∈ T.domain) : V →ₗ[ℂ] T.graph :=
  ((U.prod (T.toFun.comp (U.codRestrict T.domain hU))).codRestrict T.graph
    (fun v => T.mem_graph ⟨U v,hU v⟩))

theorem originalOperatorTestGraph_input (T : E →ₗ.[ℂ] E) (U : V →ₗ[ℂ] E)
    (hU : ∀ v, U v ∈ T.domain) (v : V) :
    (originalOperatorTestGraph T U hU v).val.1 = U v := rfl

theorem originalOperatorTestGraph_output (T : E →ₗ.[ℂ] E) (U : V →ₗ[ℂ] E)
    (hU : ∀ v, U v ∈ T.domain) (v : V) :
    (originalOperatorTestGraph T U hU v).val.2 = T ⟨U v,hU v⟩ := rfl

variable [CompleteSpace E]
def originalSelfAdjointGraphComplete (T : E →ₗ.[ℂ] E) (hT : IsSelfAdjoint T) :
    CompleteSpace T.graph := hT.isClosed.completeSpace_coe
end ArithCoh.Jorgenson.Degeneration
