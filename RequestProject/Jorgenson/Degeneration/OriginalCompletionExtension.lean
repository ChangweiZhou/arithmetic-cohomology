module
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Complex.Basic

public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def originalCompletionExtension (f : E →L[ℂ] F) : UniformSpace.Completion E →L[ℂ] F :=
  f.extend (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E)

theorem originalCompletionExtension_agrees (f : E →L[ℂ] F) (v : E) :
    originalCompletionExtension f (v : UniformSpace.Completion E) = f v := by
  exact ContinuousLinearMap.extend_eq
    (e := (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E)) f
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) v
end ArithCoh.Jorgenson.Degeneration
