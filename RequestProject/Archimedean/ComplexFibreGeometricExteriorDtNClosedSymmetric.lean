module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNClosedPositive
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Analysis.InnerProductSpace.Subspace

set_option autoImplicit false

/-!
# Symmetry of the genuine CLOSED real geometric exterior DtN

The original geometric exterior DtN partial operator was proved
symmetric by a mixed compact Green identity, and closable by dense
Hilbert adjoint inclusion. A positive original graph has a positive
closure; likewise its BILINEAR Green symmetry persists to the
closure of the same graph.

Rather than assuming symmetry or self-adjointness of the closed
realization, we explicitly prove the graph closure symmetry by
density of the original graph in its own topological closure
and continuity of the genuine real Haar inner product on pairs
of graph elements.

The result is a genuine closed, densely-defined, symmetric,
nonnegative geometric real operator. Self-adjointness and the
distinguished Friedrichs realization are NOT asserted.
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

local instance closedDtNRealTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance closedDtNRealHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance closedDtNRealBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance closedDtNRealBoundaryComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The actual MINIMAL CLOSED original real DtN graph retains the
original bilinear Green symmetry. This is proved by a two-variable
closed-property extension along the DENSE inclusion of the original
geometric relation graph in its canonical graph closure. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_symmetric
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.domain) :
    inner ℝ
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure v : E))
      (w : E) =
    inner ℝ (v : E)
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure w : E)) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  let G : Submodule ℝ (E × E) := T.graph
  let Gcl : Submodule ℝ (E × E) := G.topologicalClosure
  let inc : G → Gcl :=
    Set.inclusion (show (G : Set (E × E)) ⊆ (Gcl : Set (E × E))
      from G.le_topologicalClosure)
  have hDense : DenseRange inc := by
    dsimp only [inc]
    rw [denseRange_inclusion_iff]
    rw [Submodule.topologicalClosure_coe]
    exact subset_rfl
  have hClosed : IsClosed {pq : Gcl × Gcl |
      inner ℝ pq.1.val.2 pq.2.val.1 =
        inner ℝ pq.1.val.1 pq.2.val.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hCore (p q : G) :
      inner ℝ (inc p).val.2 (inc q).val.1 =
        inner ℝ (inc p).val.1 (inc q).val.2 := by
    obtain ⟨x, hx, hTx⟩ :=
      (LinearPMap.mem_graph_iff T).mp p.property
    obtain ⟨y, hy, hTy⟩ :=
      (LinearPMap.mem_graph_iff T).mp q.property
    change inner ℝ p.val.2 q.val.1 =
      inner ℝ p.val.1 q.val.2
    rw [← hTx, ← hy, ← hx, ← hTy]
    exact complexFibreActualExteriorRealDtNRealOperator_formalSelfAdjoint
      C σ hSmooth P A j b hBj x y
  have hEvery (p q : Gcl) :
      inner ℝ p.val.2 q.val.1 =
        inner ℝ p.val.1 q.val.2 :=
    DenseRange.induction_on₂ hDense hClosed hCore p q
  have hc := complexFibreActualExteriorRealDtNRealOperator_isClosable
    C σ hSmooth P A j b hBj
  have hMv : (((v : E), T.closure v) : E × E) ∈ Gcl := by
    have h := LinearPMap.mem_graph T.closure v
    rw [← hc.graph_closure_eq_closure_graph] at h
    exact h
  have hMw : (((w : E), T.closure w) : E × E) ∈ Gcl := by
    have h := LinearPMap.mem_graph T.closure w
    rw [← hc.graph_closure_eq_closure_graph] at h
    exact h
  have hEq := hEvery
    ⟨((v : E), T.closure v), hMv⟩
    ⟨((w : E), T.closure w), hMw⟩
  exact hEq

/-- Formal self-adjointness of the CLOSED real geometric DtN, i.e.
the true Hilbert pairing symmetry on the canonical closed-domain
operator. This is weaker than equality with its full Hilbert adjoint,
whose DOMAIN can still be larger. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_formalSelfAdjoint
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    let T := (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure
    T.IsFormalAdjoint T := by
  dsimp only
  intro v w
  exact complexFibreActualExteriorRealDtNRealOperator_closure_symmetric
    C σ hSmooth P A j b hBj v w

end ArithCoh.Archimedean
end
