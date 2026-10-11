module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNDefectClosure
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNConstantKernel
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option autoImplicit false

/-!
# The exact geometric Robin residual IS the Hilbert projection onto
# the original exterior adjoint's negative-one deficiency subspace.

The earlier projected graph inverse solves precisely the closed
range component of each real boundary forcing. This identifies
its residual with a literal continuous orthogonal projection onto
the genuine weak Robin defects of the ORIGINAL geometric DtN.
The operator's zero mode has already been proved absent from
this deficiency space. No extra analytic assumptions are used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

namespace GeometricShiftRange

variable {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The error of the canonical best-approximate Robin solution is
literally the orthogonal projection onto the closed shift range's
orthogonal complement, not just an element thereof. -/
theorem projectedGraphPair_residual_eq_defectProjection
    (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (f : V) :
    f - graphSum G (projectedGraphPair G hClosed hPositive f) =
      ((graphSum G).rangeᗮ).starProjection f := by
  letI : CompleteSpace (graphSum G).range :=
    (graphSum_range_isClosed G hClosed hPositive).completeSpace_coe
  rw [graphSum_projectedGraphPair]
  change f - (graphSum G).range.starProjection f =
    ((graphSum G).rangeᗮ).starProjection f
  exact ((graphSum G).range.starProjection_orthogonal_val f).symm

/-- Quantitative bound on the genuine unsolved Robin forcing. -/
theorem projectedGraphPair_residual_norm_le
    (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (f : V) :
    ‖f - graphSum G (projectedGraphPair G hClosed hPositive f)‖ ≤ ‖f‖ := by
  rw [projectedGraphPair_residual_eq_defectProjection]
  exact ((graphSum G).rangeᗮ).norm_starProjection_apply_le f

end GeometricShiftRange

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricRobinProjectionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricRobinProjectionHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance geometricRobinProjectionBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance geometricRobinProjectionComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The previously CONSTRUCTED projected Robin residual equals
the true Hilbert projection onto original-surface adjoint
negative-one eigenvectors, not an invented residual. -/
theorem complexFibreActualExteriorRealProjectedRobinResidual_eq_defectProjection
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    complexFibreActualExteriorRealProjectedRobinResidual
      C σ hSmooth P A j b hBj f =
      (complexFibreActualExteriorRealRobinDefectSpace
        C σ hSmooth P A j b hBj).starProjection f := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hClosed : IsClosed (T.closure.graph : Set (E × E)) :=
    complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj
  have hPositive : ∀ p : T.closure.graph,
      0 ≤ inner ℝ p.val.1 p.val.2 :=
    complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj
  change f - GeometricShiftRange.graphSum T.closure.graph
    (GeometricShiftRange.projectedGraphPair
      T.closure.graph hClosed hPositive f) =
    ((GeometricShiftRange.graphSum T.closure.graph).rangeᗮ).starProjection f
  exact GeometricShiftRange.projectedGraphPair_residual_eq_defectProjection
    T.closure.graph hClosed hPositive f

/-- The residual has the sharp projection contraction bound for
EVERY original real boundary forcing, with no approximation or
smallness constraint on the true exterior geometry. -/
theorem complexFibreActualExteriorRealProjectedRobinResidual_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    ‖complexFibreActualExteriorRealProjectedRobinResidual
      C σ hSmooth P A j b hBj f‖ ≤ ‖f‖ := by
  rw [complexFibreActualExteriorRealProjectedRobinResidual_eq_defectProjection]
  exact (complexFibreActualExteriorRealRobinDefectSpace
    C σ hSmooth P A j b hBj).norm_starProjection_apply_le f

/-- The missing space can now be expressed WITHOUT a named abstract
density hypothesis: exact Robin solvability is equivalent to the
triviality of its genuine closed adjoint deficiency subspace. -/
theorem complexFibreActualExteriorRealClosedRobin_surjective_iff_defectSpace_bot
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Function.Surjective
      (complexFibreActualExteriorRealDtNClosedShiftGraph
        C σ hSmooth P A j b hBj) ↔
    complexFibreActualExteriorRealRobinDefectSpace
      C σ hSmooth P A j b hBj = ⊥ := by
  let S := complexFibreActualExteriorRealDtNClosedShiftGraph
    C σ hSmooth P A j b hBj
  have hClosed : S.range.topologicalClosure = S.range :=
    complexFibreActualExteriorRealDtNClosedShiftGraph_closed_range
      C σ hSmooth P A j b hBj
  change Function.Surjective S ↔ S.rangeᗮ = ⊥
  rw [← S.range.topologicalClosure_eq_top_iff]
  rw [hClosed]
  exact LinearMap.range_eq_top.symm

/-- Exact geometric obstruction: membership in the closed Robin
defect space is precisely a (-1)-eigenvector equation for the
adjoint of the ORIGINAL densely defined real exterior DtN. -/
theorem complexFibreActualExteriorRealRobinDefectSpace_mem_iff_adjoint_neg_one
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E) :
    y ∈ complexFibreActualExteriorRealRobinDefectSpace
      C σ hSmooth P A j b hBj ↔
    ∃ hy : y ∈ (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).adjoint.domain,
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).adjoint ⟨y, hy⟩ = -y := by
  exact (complexFibreActualExteriorRealRobinDefectSpace_mem_iff
    C σ hSmooth P A j b hBj y).trans
    (complexFibreActualExteriorRealRobinDefect_iff_adjoint_negative_one
      C σ hSmooth P A j b hBj y)

/-- The ENTIRE true closed adjoint defect space lies in the original
real mean-zero sector, from the separately established geometric
constant harmonic exterior and Green/Stokes conservation laws. -/
theorem complexFibreActualExteriorRealRobinDefectSpace_orthogonal_constant
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E)
    (hy : y ∈ complexFibreActualExteriorRealRobinDefectSpace
      C σ hSmooth P A j b hBj) :
    inner ℝ y wentworthConstantRealBoundary = 0 :=
  complexFibreActualExteriorRealRobinDefect_orthogonal_constant
    C σ hSmooth P A j b hBj y
      ((complexFibreActualExteriorRealRobinDefectSpace_mem_iff
        C σ hSmooth P A j b hBj y).mp hy)

/-- For an INDIVIDUAL forcing f, the canonical geometric projected
Robin residual vanishes exactly when f actually lies in the
shifted image of the minimal closed original geometric DtN. -/
theorem complexFibreActualExteriorRealProjectedRobinResidual_eq_zero_iff_range
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    complexFibreActualExteriorRealProjectedRobinResidual
      C σ hSmooth P A j b hBj f = 0 ↔
    f ∈ (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj).range := by
  let S := complexFibreActualExteriorRealDtNClosedShiftGraph
    C σ hSmooth P A j b hBj
  rw [complexFibreActualExteriorRealProjectedRobinResidual_eq_defectProjection]
  change (S.rangeᗮ).starProjection f = 0 ↔ f ∈ S.range
  rw [S.range.starProjection_orthogonal_val]
  constructor
  · intro h
    have heq : f = S.range.starProjection f := sub_eq_zero.mp h
    rw [heq]
    exact S.range.starProjection_apply_mem f
  · intro hf
    rw [(S.range.starProjection_eq_self_iff).mpr hf, sub_self]

end ArithCoh.Archimedean
end
