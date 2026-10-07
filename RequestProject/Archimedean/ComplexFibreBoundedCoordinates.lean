module

public import RequestProject.Archimedean.AffineGeneratorPoint
public import RequestProject.Archimedean.ComplexFibreChartSections
public import RequestProject.Archimedean.AffineSchemePoint
public import RequestProject.Archimedean.ComplexFibrePointTopology

/-!
# Bounded coordinates on the actual complex fibre's standard affine opens

The coordinates here are precisely the pulled-back projective ratios already
constructed on the actual standard affine opens. Their proved generation over
the existing geometric complex scalar action makes evaluation a closed
embedding into a finite product of copies of the usual complex numbers.
Consequently the points where all these coordinates have norm at most one
form a compact subset, and their actual global image is compact as well.

These standard affine opens are distinct from the smooth one-coordinate
manifold charts. No new smoothness or dimension hypothesis is imposed, and
no finite bounded cover or compactness of the entire analytic fibre is claimed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

/-- The finite coordinates are evaluation of the actual pulled-back ratio
sections at genuine scheme-valued points of the actual standard affine open. -/
def complexFibreCurveCoordinateEvaluation
    (p : AffineSchemePoint (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)) : Fin (C.dimension + 1) → ℂ :=
  fun j => AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
    (complexFibreCurveCoordinateSection C σ i j)

/-- These are exactly the existing actual section evaluations. -/
theorem complexFibreCurveCoordinateEvaluation_apply
    (p : AffineSchemePoint (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)) (j : Fin (C.dimension + 1)) :
    complexFibreCurveCoordinateEvaluation C σ i p j =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
        (complexFibreCurveCoordinateSection C σ i j) := rfl

/-- The coordinate map is the specified generator evaluation composed with
the actual affine point/section-algebra homeomorphism. The scalar action is
the existing one induced by the complex fibre's structure morphism. -/
theorem complexFibreCurveCoordinateEvaluation_eq_coordinateEvaluation :
    letI := affineSectionAlgebra (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i)
    complexFibreCurveCoordinateEvaluation C σ i =
      coordinateEvaluation (complexFibreCurveCoordinateSection C σ i) ∘
        AffineSchemePoint.homeomorphAffineComplexPoint (complexFibreMap C σ)
          (complexFibreCurveChart_isAffineOpen C σ i) := by
  letI := affineSectionAlgebra (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i)
  funext p j
  exact (AffineSchemePoint.toAffineComplexPoint_apply (complexFibreMap C σ)
    (complexFibreCurveChart_isAffineOpen C σ i) p
    (complexFibreCurveCoordinateSection C σ i j)).symm

/-- Evaluation of the proved generating projective ratios gives a closed
embedding of the actual affine point space into finite-dimensional complex
coordinate space. Neither generation nor closed embedding is a hypothesis. -/
theorem complexFibreCurveCoordinateEvaluation_isClosedEmbedding :
    IsClosedEmbedding (complexFibreCurveCoordinateEvaluation C σ i) := by
  letI := affineSectionAlgebra (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i)
  rw [complexFibreCurveCoordinateEvaluation_eq_coordinateEvaluation C σ i]
  exact (coordinateEvaluation_isClosedEmbedding
    (complexFibreCurveCoordinateSection C σ i)
    (complexFibreCurveCoordinateSection_adjoin_top C σ i)).comp
    (AffineSchemePoint.homeomorphAffineComplexPoint (complexFibreMap C σ)
      (complexFibreCurveChart_isAffineOpen C σ i)).isClosedEmbedding

/-- The genuine points of this actual standard affine open whose actual
projective-ratio coordinates all have norm at most one form a compact set. -/
theorem complexFibreCurveBoundedCoordinates_isCompact :
    IsCompact {p : AffineSchemePoint (complexFibreMap C σ)
      (complexFibreCurveChartOpen C σ i) |
      ∀ j, ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
        (complexFibreCurveCoordinateSection C σ i j)‖ ≤ 1} := by
  letI := affineSectionAlgebra (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i)
  let e := AffineSchemePoint.homeomorphAffineComplexPoint (complexFibreMap C σ)
    (complexFibreCurveChart_isAffineOpen C σ i)
  have hc := e.isClosedEmbedding.isCompact_preimage
    (boundedGeneratorCoordinates_isCompact
      (complexFibreCurveCoordinateSection C σ i)
      (complexFibreCurveCoordinateSection_adjoin_top C σ i))
  have he : (e ⁻¹' {x : AffineSectionComplexPoint (complexFibreMap C σ)
        (complexFibreCurveChartOpen C σ i) |
        ∀ j, ‖x (complexFibreCurveCoordinateSection C σ i j)‖ ≤ 1}) =
      {p : AffineSchemePoint (complexFibreMap C σ)
        (complexFibreCurveChartOpen C σ i) |
        ∀ j, ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
          (complexFibreCurveCoordinateSection C σ i j)‖ ≤ 1} := by
    ext p
    change (∀ j, ‖AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ)
      (complexFibreCurveChart_isAffineOpen C σ i) p
      (complexFibreCurveCoordinateSection C σ i j)‖ ≤ 1) ↔ _
    simp only [AffineSchemePoint.toAffineComplexPoint_apply, Set.mem_setOf_eq]
  rw [he] at hc
  exact hc

/-- The actual inclusion carries the bounded affine subset to a compact
subset of the existing complex rational points, with the analytic global
topology explicitly installed. This does not assert that these images cover. -/
theorem complexFibreCurveBoundedCoordinates_image_isCompact :
    letI := complexRationalPointTopology C σ
    IsCompact (ComplexFibreAffinePoint.toComplexRationalPoint C σ
      (complexFibreCurveChartOpen C σ i) ''
      {p : AffineSchemePoint (complexFibreMap C σ)
        (complexFibreCurveChartOpen C σ i) |
        ∀ j, ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
          (complexFibreCurveCoordinateSection C σ i j)‖ ≤ 1}) := by
  letI := complexRationalPointTopology C σ
  exact (complexFibreCurveBoundedCoordinates_isCompact C σ i).image
    (ComplexFibreAffinePoint.continuous_toComplexRationalPoint C σ
      (complexFibreCurveChartOpen C σ i)
      (complexFibreCurveChart_isAffineOpen C σ i))

end ArithCoh.Archimedean
