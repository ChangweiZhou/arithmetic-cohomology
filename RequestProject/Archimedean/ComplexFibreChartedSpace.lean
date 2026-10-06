module

public import RequestProject.Archimedean.ComplexFibreChosenChart
public import RequestProject.Archimedean.ComplexFibrePointTopology
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# A genuine global chart cover on the actual complex rational points

The topology is the explicit topology already constructed from affine point
spaces, on the unchanged `ComplexRationalPoint` carrier. Each fixed chosen
regular chart is lifted through the actual affine-open point embedding. Its
source, target, inverse, and center are retained literally. The range of these
charts is an atlas covering every genuine point.

The only smoothness hypothesis is smooth relative dimension one of the actual
generic-fibre map. No atlas or manifold is supplied as input. This checkpoint
constructs `ChartedSpace`; full-overlap analytic compatibility, `IsManifold`,
Hausdorffness, second countability, analytic compactness, and Dolbeault/current
constructions remain separate obligations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Lift the once-chosen actual chart through its proved affine-open point embedding. -/
def complexFibreGlobalChartAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    OpenPartialHomeomorph (ComplexRationalPoint C σ) ℂ := by
  letI := complexRationalPointTopology C σ
  let d := complexFibreChosenChart C σ hSmooth p
  exact d.chart.lift_openEmbedding
    (ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ
      d.affineOpen d.isAffineOpen)

/-- The global source is precisely the image of the chosen affine chart source. -/
theorem complexFibreGlobalChartAt_source
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    (complexFibreGlobalChartAt C σ hSmooth p).source =
      ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (complexFibreChosenChart C σ hSmooth p).affineOpen ''
        (complexFibreChosenChart C σ hSmooth p).chart.source := rfl

/-- The lift retains exactly the chosen chart's open complex target. -/
theorem complexFibreGlobalChartAt_target
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    (complexFibreGlobalChartAt C σ hSmooth p).target =
      (complexFibreChosenChart C σ hSmooth p).chart.target := rfl

/-- The inverse is the chosen actual affine inverse followed by the literal point inclusion. -/
theorem complexFibreGlobalChartAt_symm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    ((complexFibreGlobalChartAt C σ hSmooth p).symm : ℂ → ComplexRationalPoint C σ) =
      ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (complexFibreChosenChart C σ hSmooth p).affineOpen ∘
        (complexFibreChosenChart C σ hSmooth p).chart.symm := rfl

/-- The global chart evaluates the original chosen chart on every included affine point. -/
theorem complexFibreGlobalChartAt_apply
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ)
    (q : ComplexFibreAffinePoint C σ (complexFibreChosenChart C σ hSmooth p).affineOpen) :
    letI := complexRationalPointTopology C σ
    complexFibreGlobalChartAt C σ hSmooth p
        (ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (complexFibreChosenChart C σ hSmooth p).affineOpen q) =
      (complexFibreChosenChart C σ hSmooth p).chart q := by
  letI := complexRationalPointTopology C σ
  exact OpenPartialHomeomorph.lift_openEmbedding_apply
    (complexFibreChosenChart C σ hSmooth p).chart
    (ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ
      (complexFibreChosenChart C σ hSmooth p).affineOpen
      (complexFibreChosenChart C σ hSmooth p).isAffineOpen)

/-- The lift retains the actual regular section as its coordinate on the affine point image. -/
theorem complexFibreGlobalChartAt_regularCoordinate
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ)
    (q : ComplexFibreAffinePoint C σ (complexFibreChosenChart C σ hSmooth p).affineOpen) :
    letI := complexRationalPointTopology C σ
    complexFibreGlobalChartAt C σ hSmooth p
        (ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (complexFibreChosenChart C σ hSmooth p).affineOpen q) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q
          (complexFibreChosenChart C σ hSmooth p).coordinate -
        AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
          (complexFibreChosenChart C σ hSmooth p).center
          (complexFibreChosenChart C σ hSmooth p).coordinate := by
  letI := complexRationalPointTopology C σ
  exact (complexFibreGlobalChartAt_apply C σ hSmooth p q).trans
    ((complexFibreChosenChart C σ hSmooth p).regularCoordinate q)

/-- Every genuine point lies in the source of its fixed chosen global chart. -/
theorem complexFibreGlobalChartAt_mem_source
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    p ∈ (complexFibreGlobalChartAt C σ hSmooth p).source := by
  letI := complexRationalPointTopology C σ
  let d := complexFibreChosenChart C σ hSmooth p
  change p ∈ ComplexFibreAffinePoint.toComplexRationalPoint C σ d.affineOpen '' d.chart.source
  exact ⟨d.center, d.mem_source, d.anchor⟩

/-- The chosen global chart sends its genuine center to zero. -/
theorem complexFibreGlobalChartAt_center
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    complexFibreGlobalChartAt C σ hSmooth p p = 0 := by
  letI := complexRationalPointTopology C σ
  let d := complexFibreChosenChart C σ hSmooth p
  have h := complexFibreGlobalChartAt_apply C σ hSmooth p d.center
  rw [d.anchor] at h
  exact h.trans d.map_center

/-- The genuine sources of the fixed chosen charts cover the unchanged global point carrier. -/
theorem complexFibreGlobalChartAt_sources_cover
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexRationalPointTopology C σ
    (⋃ p : ComplexRationalPoint C σ, (complexFibreGlobalChartAt C σ hSmooth p).source) =
      Set.univ := by
  letI := complexRationalPointTopology C σ
  apply Set.eq_univ_of_forall
  intro p
  exact Set.mem_iUnion.mpr ⟨p, complexFibreGlobalChartAt_mem_source C σ hSmooth p⟩

/-- A constructed charted-space structure on the actual complex rational points. -/
def complexFibreChartedSpace
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexRationalPointTopology C σ
    ChartedSpace ℂ (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  exact {
    atlas := Set.range (complexFibreGlobalChartAt C σ hSmooth)
    chartAt := complexFibreGlobalChartAt C σ hSmooth
    mem_chart_source := complexFibreGlobalChartAt_mem_source C σ hSmooth
    chart_mem_atlas := fun p => Set.mem_range_self p }

/-- The atlas contains exactly the fixed chosen global charts. -/
theorem complexFibreChartedSpace_atlas
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    letI := complexRationalPointTopology C σ
    (complexFibreChartedSpace C σ hSmooth).atlas =
      Set.range (complexFibreGlobalChartAt C σ hSmooth) := rfl

/-- The charted-space selection is the same selection used throughout the construction. -/
theorem complexFibreChartedSpace_chartAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    (complexFibreChartedSpace C σ hSmooth).chartAt p =
      complexFibreGlobalChartAt C σ hSmooth p := rfl

end ArithCoh.Archimedean
