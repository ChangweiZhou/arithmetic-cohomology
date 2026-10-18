module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNClosable
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNMonotone

set_option autoImplicit false

/-!
# Positivity and dense domain of the genuine CLOSED geometric real DtN

The previous module proved the original real exterior geometric DtN
closable, by genuine Hilbert adjoint inclusion. Its operator graph
closure exists independently as Mathlib's smallest closed extension.

Here the previous ORIGINAL compact-exterior Green inequality is
transported across the graph closure by an elementary CLOSED
quadratic-form inequality on the real boundary graph. The resulting
closed operator is still nonnegative on its domain.

Crucially we do NOT claim this closed operator is self-adjoint:
a closed positive symmetric operator can have proper self-adjoint
extensions. The realization needed by Wentworth still requires an
independent domain/form analysis.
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

local instance geometricClosedDtNTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Every graph value of the ACTUAL smallest closed exterior DtN
has nonnegative ORIGINAL probability-Haar Green pairing. This is a
closed-set limit of the already proved geometric compact-exterior
energy positivity, not a new assumed coercivity estimate. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_nonneg
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.domain) :
    0 ≤ (inner ℂ
      (((v : E) : HC))
      ((((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure v : E) : HC))).re := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  let S : Set (E × E) :=
    {p | 0 ≤ (inner ℂ ((p.1 : E) : HC) ((p.2 : E) : HC)).re}
  have hSClosed : IsClosed S := by
    apply isClosed_le continuous_const
    dsimp [S]
    fun_prop
  have hSCore : (T.graph : Set (E × E)) ⊆ S := by
    intro p hp
    obtain ⟨w, hval, hnormal⟩ :=
      (LinearPMap.mem_graph_iff T).mp hp
    change 0 ≤ (inner ℂ ((p.1 : E) : HC) ((p.2 : E) : HC)).re
    rw [← hval, ← hnormal]
    exact complexFibreActualExteriorRealDtNRealOperator_nonneg
      C σ hSmooth P A j b hBj w
  have hSClosure : closure (T.graph : Set (E × E)) ⊆ S :=
    closure_minimal hSCore hSClosed
  have hClosable := complexFibreActualExteriorRealDtNRealOperator_isClosable
    C σ hSmooth P A j b hBj
  have hMem : (((v : E), T.closure v) : E × E) ∈
      closure (T.graph : Set (E × E)) := by
    have hGraph : (((v : E), T.closure v) : E × E) ∈
        T.closure.graph :=
      LinearPMap.mem_graph T.closure v
    rw [← hClosable.graph_closure_eq_closure_graph] at hGraph
    simpa only [Submodule.topologicalClosure_coe] using hGraph
  exact hSClosure hMem

/-- The genuine smallest graph closure of the original geometric
real DtN remains DENSELY DEFINED in the SAME real Haar Hilbert space:
its original dense geometric harmonic exterior domain is contained
in the closed extension's domain. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_denseDomain
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Dense (((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure).domain : Set E) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hDense : Dense (T.domain : Set E) :=
    complexFibreActualExteriorRealDtNRealOperator_denseDomain
      C σ hSmooth P A j b hBj
  have hIncl : T.domain ≤ T.closure.domain :=
    (LinearPMap.le_closure T).1
  exact hDense.mono hIncl

end ArithCoh.Archimedean
end
