module

public import RequestProject.Archimedean.ComplexFibreGlobalTransitions
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# An analytic manifold on the actual complex rational points

The topology and charted-space structure are exactly the previously constructed
ones. Full-overlap analyticity of the fixed chosen global charts establishes
the analytic manifold condition, with regularity order `ω` and model `ℂ` over
`ℂ`. The only geometric hypothesis is smooth relative dimension one of the
actual generic-fibre map.

This endpoint does not assert Hausdorffness, second countability, analytic
compactness, coefficient-line or metric gluing, or global forms and currents.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The fixed chosen atlas on the unchanged actual fibre-point carrier is complex analytic. -/
theorem complexFibre_isManifold
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    IsManifold (modelWithCornersSelf ℂ ℂ) ω (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  letI := complexFibreChartedSpace C σ hSmooth
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℂ ℂ) ω (ComplexRationalPoint C σ)
  intro e e' he he'
  change e ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he
  change e' ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  have h := complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
    using h.contDiffOn_of_completeSpace (n := ω)

end ArithCoh.Archimedean
