module

public import RequestProject.Archimedean.ComplexFibreChartedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Local compactness of the actual complex rational points

The previously constructed charted-space structure has locally compact model
`ℂ`. It therefore supplies local compactness for the explicit topology on the
unchanged `ComplexRationalPoint` carrier, under exactly smooth relative
dimension one of the actual generic-fibre map.

This argument needs neither Hausdorffness nor second countability nor analytic
transition compatibility. Local compactness does not establish compactness of
the whole analytic fibre; that remains a separate obligation.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual complex-fibre point topology is locally compact by its constructed charts. -/
theorem complexRationalPoint_locallyCompactSpace
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexRationalPointTopology C σ
    LocallyCompactSpace (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  exact ChartedSpace.locallyCompactSpace ℂ (ComplexRationalPoint C σ)

end ArithCoh.Archimedean
