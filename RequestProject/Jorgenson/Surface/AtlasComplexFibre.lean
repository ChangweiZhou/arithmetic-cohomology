module

public import RequestProject.Jorgenson.Surface.AtlasPort.Core
public import RequestProject.Archimedean.ComplexFibreLineFrameCoefficients
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff

/-!
# X_σ itself is a line atlas

The data `(C σ hSmooth L)` of the original stack give a `LineAtlas` on the complex points of
X_σ: the frame charts, their analytic transitions, and the algebraic line frame
coefficients. So the ported stack (`Surface/AtlasPort/*`) applies to X_σ with any line `L`,
as well as to the plumbing fibres (`Surface/AtlasPlumbing.lean`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry ArithCoh.Curves

namespace ArithCoh.Archimedean.AtlasPort

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- The line atlas of X_σ with the line `L` (needs `L` locally of rank one for the cover). -/
def complexFibreLineAtlas (hL : ArithCoh.RelativeCanonical.LocallyRankOne L) :
    letI := complexRationalPointTopology C σ
    LineAtlas (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  exact
  { ι := ArithCoh.Archimedean.ComplexFibreLineFrameChartIndex C σ L
    chart := ArithCoh.Archimedean.complexFibreLineFrameChart C σ hSmooth L
    cover := fun p => by
        obtain ⟨i, -, hi⟩ :=
          ArithCoh.Archimedean.complexFibreLineFrameChart_exists_at C σ hSmooth L hL p
        exact ⟨i, hi⟩
    transition_analytic := fun i j =>
      ArithCoh.Archimedean.complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j
    coeff := ArithCoh.Archimedean.complexFibreLineFrameCoefficient C σ hSmooth L
    coeff_zero := ArithCoh.Archimedean.complexFibreLineFrameCoefficient_eq_zero_off_overlap
      C σ hSmooth L
    coeff_analytic := ArithCoh.Archimedean.complexFibreLineFrameCoefficient_analyticOnNhd
      C σ hSmooth L
    coeff_self := ArithCoh.Archimedean.complexFibreLineFrameCoefficient_self C σ hSmooth L
    coeff_comp := ArithCoh.Archimedean.complexFibreLineFrameCoefficient_comp_transport
      C σ hSmooth L
    compact := ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
    t2 := ArithCoh.Archimedean.complexRationalPoint_t2Space C σ }

end ArithCoh.Archimedean.AtlasPort
