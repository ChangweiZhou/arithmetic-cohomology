module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNShiftDefect

set_option autoImplicit false

/-!
# Wentworth §3: genuine zero-mode conservation after closing the exterior DtN

The true compact-exterior Green/Stokes theorem already proves that the
normal of EVERY original smooth exterior harmonic representative has
zero Fourier coefficient at 0. We show that this exact geometric
constraint survives the canonical graph closure and hence survives the
Robin shift. No self-adjointness, extra Sobolev hypothesis, or
Fourier diagonal approximation of the geometric DtN is assumed.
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

local instance geometricDtNClosedMeanTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The actual closed geometric exterior Dirichlet-to-Neumann
operator still has zero total exterior normal flux. The proof
passes the previously proved original Stokes conservation law
through the canonical graph closure, using continuity of the
zero Fourier coefficient on genuine Haar L². -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_normal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.domain) :
    coeff (((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure v : E) : HC) 0 = 0 := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  let S : Set (E × E) :=
    {p | coeff ((p.2 : E) : HC) 0 = 0}
  have hContinuous :
      Continuous (fun p : E × E => coeff ((p.2 : E) : HC) 0) :=
    (continuous_coeff 0).comp
      (continuous_subtype_val.comp continuous_snd)
  have hSClosed : IsClosed S := by
    exact isClosed_eq hContinuous continuous_const
  have hSCore : (T.graph : Set (E × E)) ⊆ S := by
    intro p hp
    obtain ⟨w, hw, hn⟩ := (LinearPMap.mem_graph_iff T).mp hp
    change coeff ((p.2 : E) : HC) 0 = 0
    rw [← hn]
    exact complexFibreActualExteriorRealDtNRealOperator_normal_mean_zero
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

/-- The Robin shift changes no zero Fourier coefficient: its
normal contribution is exactly zero even on the maximal
closed graph, not only on original smooth test functions.
This uses the actual two-sided complex Fourier coefficient,
not a scalar positive-frequency surrogate. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_shift_coeff_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.domain) :
    coeff ((((v : E) +
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure v : E) : HC)) 0 =
      coeff (((v : E) : HC)) 0 := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hz : coeff ((T.closure v : E) : HC) 0 = 0 :=
    complexFibreActualExteriorRealDtNRealOperator_closure_normal_mean_zero
      C σ hSmooth P A j b hBj v
  change coeff ((((v : E) + T.closure v : E) : HC)) 0 =
    coeff ((v : E) : HC) 0
  rw [Submodule.coe_add, coeff_add, hz, add_zero]

end ArithCoh.Archimedean
end
