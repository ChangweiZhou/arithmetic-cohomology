module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNProjectedCore
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNConstantKernel

set_option autoImplicit false

/-!
# The actual geometric exterior DtN has a quantitative projected Robin solver

For any REAL Haar-L² boundary forcing, the projection of the forcing
onto Ran(I + closedDtN) is solved by an element of the actual minimal
closed exterior DtN graph. The residual is a weak Robin defect,
hence a (-1)-eigenvector of the ORIGINAL adjoint, and lies entirely
in the mean-zero sector. No Fredholm determinant or Robin surjectivity
is claimed.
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

local instance projectedRobinTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance projectedRobinHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance projectedRobinBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance projectedRobinBoundaryComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- A canonical actual GEOMETRIC closed graph pair chosen for any
boundary force, by orthogonal projection onto the closed shifted range. -/
noncomputable def complexFibreActualExteriorRealProjectedRobinGraph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph :=
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  GeometricShiftRange.projectedGraphPair T.closure.graph
    (complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj)
    (complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj) f

/-- The true original-surface Robin residual after solving the
maximally available closed-range part of the boundary forcing. -/
noncomputable def complexFibreActualExteriorRealProjectedRobinResidual
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) : E :=
  f - complexFibreActualExteriorRealDtNClosedShiftGraph
    C σ hSmooth P A j b hBj
      (complexFibreActualExteriorRealProjectedRobinGraph
        C σ hSmooth P A j b hBj f)

/-- Uniform graph-norm stability for the ACTUAL real compact-surface
exterior projected Robin solution, without any smallness of Q. -/
theorem complexFibreActualExteriorRealProjectedRobinGraph_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    ‖complexFibreActualExteriorRealProjectedRobinGraph
      C σ hSmooth P A j b hBj f‖ ≤ ‖f‖ := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  exact GeometricShiftRange.projectedGraphPair_norm_le T.closure.graph
    (complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj)
    (complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj) f

/-- The residual of the genuine projected Robin problem annihilates
every ORIGINAL smooth harmonic exterior boundary/normal pair. -/
theorem complexFibreActualExteriorRealProjectedRobinResidual_defect
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    complexFibreActualExteriorRealRobinDefect
      C σ hSmooth P A j b hBj
      (complexFibreActualExteriorRealProjectedRobinResidual
        C σ hSmooth P A j b hBj f) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hCore : T.graph ≤ T.closure.graph :=
    LinearPMap.le_graph_of_le (LinearPMap.le_closure T)
  intro p
  have h := GeometricShiftRange.projectedGraphPair_residual_orthogonal
    T.closure.graph
    (complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj)
    (complexFibreActualExteriorRealDtNClosedShiftGraph_positive
      C σ hSmooth P A j b hBj)
    f ⟨p.val, hCore p.property⟩
  exact h

/-- Consequently the residual is not an invented error term:
it is an exact -1 eigenvector of the original unbounded geometric
Hilbert adjoint. -/
theorem complexFibreActualExteriorRealProjectedRobinResidual_adjoint
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    ∃ hy : complexFibreActualExteriorRealProjectedRobinResidual
      C σ hSmooth P A j b hBj f ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).adjoint.domain,
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).adjoint
          ⟨complexFibreActualExteriorRealProjectedRobinResidual
            C σ hSmooth P A j b hBj f, hy⟩ =
        -(complexFibreActualExteriorRealProjectedRobinResidual
          C σ hSmooth P A j b hBj f) :=
  (complexFibreActualExteriorRealRobinDefect_iff_adjoint_negative_one
    C σ hSmooth P A j b hBj _).mp
    (complexFibreActualExteriorRealProjectedRobinResidual_defect
      C σ hSmooth P A j b hBj f)

/-- The unsolved part of every projected original Robin problem
is already orthogonal to the actual geometric constant circle mode. -/
theorem complexFibreActualExteriorRealProjectedRobinResidual_meanzero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : E) :
    inner ℝ
      (complexFibreActualExteriorRealProjectedRobinResidual
        C σ hSmooth P A j b hBj f)
      wentworthConstantRealBoundary = 0 :=
  complexFibreActualExteriorRealRobinDefect_orthogonal_constant
    C σ hSmooth P A j b hBj _
      (complexFibreActualExteriorRealProjectedRobinResidual_defect
        C σ hSmooth P A j b hBj f)

end ArithCoh.Archimedean

end
