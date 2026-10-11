module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNProjectedRobin

set_option autoImplicit false

/-!
# Original and closed geometric Robin deficiency are exactly the same

This is the genuinely geometric graph-core comparison needed before
using an elliptic regularity statement on the original exterior DtN.
A weak Robin defect annihilates the original smooth exterior graph
if and only if it annihilates the actual minimal closed graph.

The proof is continuity of the REAL Haar Hilbert inner product in
the graph topology, plus the previously proved closability theorem.
The result does not assume Robin solvability or a Friedrichs extension.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricRobinDefectClosureTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricRobinDefectClosureHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance geometricRobinDefectClosureBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance geometricRobinDefectClosureComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- A real Robin defect tests ZERO against the ORIGINAL geometric
exterior boundary/normal pairs precisely when it tests zero
against every pair in their actual minimal graph closure. -/
theorem complexFibreActualExteriorRealRobinDefect_iff_closed_graph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E) :
    complexFibreActualExteriorRealRobinDefect
      C σ hSmooth P A j b hBj y ↔
    ∀ p : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph,
      inner ℝ y (p.val.1 + p.val.2) = 0 := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hClosable := complexFibreActualExteriorRealDtNRealOperator_isClosable
    C σ hSmooth P A j b hBj
  constructor
  · intro hw p
    let S : Set (E × E) := {q | inner ℝ y (q.1 + q.2) = 0}
    have hClosed : IsClosed S := by
      apply isClosed_eq
      · fun_prop
      · fun_prop
    have hOriginal : (T.graph : Set (E × E)) ⊆ S := by
      intro q hq
      exact hw ⟨q, hq⟩
    have hClosure : closure (T.graph : Set (E × E)) ⊆ S :=
      closure_minimal hOriginal hClosed
    have hp : (p.val : E × E) ∈ closure (T.graph : Set (E × E)) := by
      have hGraph : (p.val : E × E) ∈ T.closure.graph := p.property
      rw [← hClosable.graph_closure_eq_closure_graph] at hGraph
      simpa only [Submodule.topologicalClosure_coe] using hGraph
    exact hClosure hp
  · intro hw p
    have hCore : T.graph ≤ T.closure.graph :=
      LinearPMap.le_graph_of_le (LinearPMap.le_closure T)
    exact hw ⟨p.val, hCore p.property⟩

/-- The smooth geometric weak Robin defect is EXACTLY the
orthogonal complement of the actual closed shift range. -/
theorem complexFibreActualExteriorRealRobinDefect_iff_shiftRange_orthogonal
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E) :
    complexFibreActualExteriorRealRobinDefect
      C σ hSmooth P A j b hBj y ↔
    y ∈ (complexFibreActualExteriorRealDtNClosedShiftGraph
      C σ hSmooth P A j b hBj).rangeᗮ := by
  let S := complexFibreActualExteriorRealDtNClosedShiftGraph
    C σ hSmooth P A j b hBj
  rw [complexFibreActualExteriorRealRobinDefect_iff_closed_graph]
  constructor
  · intro hw
    apply (S.range.mem_orthogonal' y).2
    rintro q ⟨p, rfl⟩
    change inner ℝ y (p.val.1 + p.val.2) = 0
    exact hw p
  · intro hy p
    have hp := (S.range.mem_orthogonal' y).1 hy (S p) ⟨p, rfl⟩
    change inner ℝ y (p.val.1 + p.val.2) = 0 at hp
    exact hp

/-- The exact obstruction space is a CLOSED real Hilbert subspace
of the original physical boundary L², with no extra candidates
introduced by passing to the geometric DtN graph closure. -/
def complexFibreActualExteriorRealRobinDefectSpace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℝ E :=
  (complexFibreActualExteriorRealDtNClosedShiftGraph
    C σ hSmooth P A j b hBj).rangeᗮ

theorem complexFibreActualExteriorRealRobinDefectSpace_mem_iff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E) :
    y ∈ complexFibreActualExteriorRealRobinDefectSpace
      C σ hSmooth P A j b hBj ↔
      complexFibreActualExteriorRealRobinDefect
        C σ hSmooth P A j b hBj y :=
  (complexFibreActualExteriorRealRobinDefect_iff_shiftRange_orthogonal
    C σ hSmooth P A j b hBj y).symm

theorem complexFibreActualExteriorRealRobinDefectSpace_isClosed
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    IsClosed (complexFibreActualExteriorRealRobinDefectSpace
      C σ hSmooth P A j b hBj : Set E) :=
  Submodule.isClosed_orthogonal _

end ArithCoh.Archimedean
end
