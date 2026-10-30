module
public import RequestProject.Jorgenson.Degeneration.OriginalCompletionExtension
public import Mathlib.Topology.MetricSpace.Completion
@[expose] public noncomputable section
open Set UniformSpace
namespace ArithCoh.Jorgenson.Degeneration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem originalCompletionSubtype_isometry (S : Submodule ℂ E) :
    Isometry (originalCompletionExtension S.subtypeL) := by
  apply Isometry.of_dist_eq
  intro u v
  refine Completion.induction_on₂ u v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x y
  rw [originalCompletionExtension_agrees,originalCompletionExtension_agrees]
  exact (Completion.dist_eq x y).symm

theorem originalCompletionSubtype_exists (S : Submodule ℂ E) {x : E}
    (hx : x ∈ closure (S : Set E)) :
    ∃ u : Completion S, originalCompletionExtension S.subtypeL u = x := by
  have hc := (originalCompletionSubtype_isometry S).isClosedEmbedding.isClosed_range
  have hm : (S : Set E) ⊆ Set.range (originalCompletionExtension S.subtypeL) := by
    intro y hy
    exact ⟨((⟨y,hy⟩ : S) : Completion S),originalCompletionExtension_agrees S.subtypeL ⟨y,hy⟩⟩
  exact closure_minimal hm hc hx
end ArithCoh.Jorgenson.Degeneration
