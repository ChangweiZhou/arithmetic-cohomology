module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNShiftCoercive
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

set_option autoImplicit false

/-!
# The actual geometric real exterior DtN has CLOSED shifted range

The original exterior harmonic geometry supplies a densely defined positive
symmetric real boundary operator. The previous files construct its canonical
minimal closed graph and establish the one-coercive shift on its domain.

This file makes a stronger, genuinely infinite-dimensional operator deduction:
the range of `I + T.closure` is CLOSED. The argument uses the actual graph
(in the product real boundary Hilbert space), positivity of the original
Green pairing, the graph's completeness and Mathlib's closed-range theorem
for an antilipschitz continuous linear map.

Importantly, closed range is NOT full range. We do not assume or claim
a geometric Robin solvability theorem, self-adjointness of the minimal
closed extension, an identified Friedrichs extension, or any determinant.
The final density-of-shifted-range hypothesis remains an explicit gate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

namespace GeometricShiftRange

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- Add the two coordinates of an ACTUAL operator graph. This is a
continuous linear map on the inherited Banach-space topology of a
closed graph; it is not a postulated resolvent. -/
noncomputable def graphSum (G : Submodule ℝ (V × V)) : G →L[ℝ] V :=
  ((ContinuousLinearMap.fst ℝ V V) +
    (ContinuousLinearMap.snd ℝ V V)).comp G.subtypeL

@[simp] theorem graphSum_apply (G : Submodule ℝ (V × V)) (p : G) :
    graphSum G p = p.val.1 + p.val.2 := rfl

/-- Green positivity controls BOTH the input and normal components
of a graph pair by their sum. Thus the *full graph norm* is controlled,
not just the input norm as in the preceding identity-shift estimate. -/
theorem graphSum_lower (G : Submodule ℝ (V × V))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (p : G) : ‖p‖ ≤ ‖graphSum G p‖ := by
  have hSq := norm_add_sq (𝕜 := ℝ) p.val.1 p.val.2
  have hFirstSq : ‖p.val.1‖ ^ 2 ≤ ‖p.val.1 + p.val.2‖ ^ 2 := by
    nlinarith [hPositive p, sq_nonneg ‖p.val.2‖]
  have hSecondSq : ‖p.val.2‖ ^ 2 ≤ ‖p.val.1 + p.val.2‖ ^ 2 := by
    nlinarith [hPositive p, sq_nonneg ‖p.val.1‖]
  have hFirst : ‖p.val.1‖ ≤ ‖p.val.1 + p.val.2‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hFirstSq
  have hSecond : ‖p.val.2‖ ≤ ‖p.val.1 + p.val.2‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSecondSq
  calc
    ‖p‖ = max ‖p.val.1‖ ‖p.val.2‖ := Prod.norm_def p.val
    _ ≤ ‖p.val.1 + p.val.2‖ := max_le hFirst hSecond
    _ = ‖graphSum G p‖ := by rw [graphSum_apply]

/-- Genuine graph-sum is one-antilipschitz in the ORIGINAL PRODUCT
HILBERT norm, by the positive two-coordinate Green pairing. -/
theorem graphSum_antilipschitz (G : Submodule ℝ (V × V))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2) :
    AntilipschitzWith 1 (graphSum G) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using
    graphSum_lower G hPositive (p - q)

/-- A positive, topologically closed real-Hilbert graph has CLOSED
range under its identity shift. No density-of-range assumption occurs. -/
theorem graphSum_closedRange (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2) :
    (graphSum G).range.topologicalClosure = (graphSum G).range := by
  letI : CompleteSpace G := hClosed.completeSpace_coe
  exact ContinuousLinearMap.closed_range_of_antilipschitz
    (graphSum_antilipschitz G hPositive)

/-- Surjectivity is now precisely the outstanding DENSITY gate.
This is a mathematical conditional theorem, not a claim that
geometric Robin solvability has been constructed. -/
theorem graphSum_surjective_of_dense (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (hDense : (graphSum G).range.topologicalClosure = ⊤) :
    Function.Surjective (graphSum G) := by
  letI : CompleteSpace G := hClosed.completeSpace_coe
  exact ((ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz
    (graphSum G)).2 ⟨hDense, ⟨1, graphSum_antilipschitz G hPositive⟩⟩).2

end GeometricShiftRange

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricShiftRangeTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricShiftRangeHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance geometricShiftRangeBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance geometricShiftRangeBoundaryComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The shift map on the GRAPH of the genuine minimal closed geometric
real DtN, retaining exactly the old boundary and original normal. -/
noncomputable def complexFibreActualExteriorRealDtNClosedShiftGraph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph →L[ℝ] E :=
  GeometricShiftRange.graphSum
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph

/-- The ORIGINAL geometric Green-positive closed graph has the
nonnegative REAL inner product needed by the closed-range theorem. -/
theorem complexFibreActualExteriorRealDtNClosedShiftGraph_positive
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph) :
    0 ≤ inner ℝ p.val.1 p.val.2 := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  obtain ⟨v, hv, hTv⟩ := (LinearPMap.mem_graph_iff T.closure).mp p.property
  have hPos : 0 ≤ inner ℝ (v : E) (T.closure v) := by
    change 0 ≤ (inner ℂ (((v : E) : HC))
      (((T.closure v : E) : HC))).re
    exact complexFibreActualExteriorRealDtNRealOperator_closure_nonneg
      C σ hSmooth P A j b hBj v
  rw [hv, hTv] at hPos
  exact hPos

/-- NEW genuine geometric conclusion: the identity-shift image of the
canonical closed REAL exterior DtN is a CLOSED submodule of the
actual probability-Haar real L² boundary space. This closes the
functional-analytic range-completeness step of Wentworth's §3.

It does NOT prove that the image is all boundary data. -/
theorem complexFibreActualExteriorRealDtNClosedShiftGraph_closed_range
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj).range.topologicalClosure =
    (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj).range := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hClosed : IsClosed (T.closure.graph : Set (E × E)) :=
    complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj
  exact GeometricShiftRange.graphSum_closedRange
    T.closure.graph hClosed
    (complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj)

/-- If and ONLY IF a separate original-geometric argument supplies
shifted-range density, the newly CLOSED range immediately upgrades to
surjectivity. No PDE solvability is smuggled into this theorem. -/
theorem complexFibreActualExteriorRealDtNClosedShiftGraph_surjective_of_dense
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hDense : (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj).range.topologicalClosure = ⊤) :
    Function.Surjective
      (complexFibreActualExteriorRealDtNClosedShiftGraph
        C σ hSmooth P A j b hBj) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hClosed : IsClosed (T.closure.graph : Set (E × E)) :=
    complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj
  exact GeometricShiftRange.graphSum_surjective_of_dense
    T.closure.graph hClosed
    (complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj) hDense

end ArithCoh.Archimedean
end
