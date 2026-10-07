module

public import RequestProject.Archimedean.ComplexFibreRegularChart

/-!
# One constructed regular-chart witness per actual complex-fibre point

The data below retain the affine open, genuine point, actual regular section,
and all properties already proved by the single-point chart construction.
The choice is made once for each point under precisely the generic-fibre
smooth-relative-dimension-one hypothesis. Pairwise comparisons do not choose
new charts. No manifold, atlas, or compatibility property is supplied as input.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Data retained from the actual single-point affine regular-chart construction. -/
structure ComplexFibreRegularChartData (p : ComplexRationalPoint C σ) where
  affineOpen : (complexFibre C σ).Opens
  isAffineOpen : IsAffineOpen affineOpen
  center : ComplexFibreAffinePoint C σ affineOpen
  chart : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ affineOpen) ℂ
  coordinate : Γ(complexFibre C σ, affineOpen)
  anchor : ComplexFibreAffinePoint.toComplexRationalPoint C σ affineOpen center = p
  mem_source : center ∈ chart.source
  map_center : chart center = 0
  regularCoordinate : ∀ r : ComplexFibreAffinePoint C σ affineOpen,
    chart r = AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r coordinate -
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) center coordinate
  analytic_inverse_evaluation : ∀ a : Γ(complexFibre C σ, affineOpen),
    AnalyticOnNhd ℂ
      (fun z => AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) (chart.symm z) a)
      chart.target

/-- The retained data are obtained from the proved actual construction. -/
theorem complexFibreRegularChartData_nonempty
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) : Nonempty (ComplexFibreRegularChartData C σ p) := by
  obtain ⟨U, hU, q, e, s, hp, hq, hz, hcoord, heval⟩ :=
    complexFibre_exists_affineRegularChart C σ hSmooth p
  exact ⟨{
    affineOpen := U
    isAffineOpen := hU
    center := q
    chart := e
    coordinate := s
    anchor := hp
    mem_source := hq
    map_center := hz
    regularCoordinate := hcoord
    analytic_inverse_evaluation := heval }⟩

/-- One fixed constructed chart witness for each genuine complex-fibre point. -/
def complexFibreChosenChart
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) : ComplexFibreRegularChartData C σ p :=
  Classical.choice (complexFibreRegularChartData_nonempty C σ hSmooth p)

end ArithCoh.Archimedean
