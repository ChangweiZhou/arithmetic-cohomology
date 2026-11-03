module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNBoundedExtension
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNClosable

set_option autoImplicit false

/-!
# The minimal closed GEOMETRIC DtN graph lies in the maximal Fourier graph

The genuine smooth geometric DtN has already been proved closable.
On its ORIGINAL core the equality T=|D|+Q_geom was established,
and the preceding module extended the ACTUAL Q_geom boundedly to
all real Haar L² data.

The maximal two-sided Fourier |D| has an independently PROVED CLOSED
graph. The inverse image of that graph under the continuous map
(x,y) ↦ (x, y-Q_bdd x) is therefore closed. It contains the
original geometric graph and hence its minimal closed graph.

This gives, for EVERY point in the minimal closed geometric graph,

   x ∈ D(|D|),   y = |D|x + Q_bdd x.

It does NOT prove the reverse graph containment or automatically
turn a closed symmetric restriction into a self-adjoint operator.
The remaining gate is D(|D|) ⊆ D(closure T), a true geometric
graph-core/elliptic realization theorem.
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

local instance geometricBoundedGraphTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricBoundedGraphHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance geometricBoundedGraphRealInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance geometricBoundedGraphRealComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The true minimal closed geometric exterior DtN graph satisfies the
ORIGINAL full signed-Fourier graph equation with the newly CONSTRUCTED
bounded geometric correction. This is the difficult inclusion
D(closure T)⊆D(|D|), not an asserted equality of graph domains. -/
theorem complexFibreActualExteriorDtNClosure_graph_in_fourier_bounded
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : E × E)
    (hp : p ∈ (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.graph) :
    ((p.1 : HC), (p.2 : HC) -
       complexFibreActualExteriorBoundedFourierDefect
         C σ hSmooth P A j a b hab hAj hBj p.1) ∈ absDGraph := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let Q := complexFibreActualExteriorDtNFourierDefect
    C σ hSmooth P A j a hAj
  let B := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  let S : Set (E × E) :=
    {p | ((p.1 : HC), (p.2 : HC) - B p.1) ∈ absDGraph}
  have hLeft : Continuous (fun p : E × E => (p.1 : HC)) :=
    continuous_subtype_val.comp continuous_fst
  have hRight : Continuous (fun p : E × E =>
      (p.2 : HC) - B p.1) :=
    (continuous_subtype_val.comp continuous_snd).sub
      (B.continuous.comp continuous_fst)
  have hClosed : IsClosed S :=
    absDGraph_closed.preimage (hLeft.prodMk hRight)
  have hOriginal : (T.graph : Set (E × E)) ⊆ S := by
    intro z hz
    have hdom : z.1 ∈ T.domain :=
      LinearPMap.mem_domain_of_mem_graph hz
    let v : T.domain := ⟨z.1, hdom⟩
    let d : absDDomain :=
      complexFibreActualExteriorRealDtNCoreToAbsD
        C σ hSmooth P A j a hAj v
    have hT : z.2 = T v :=
      (LinearPMap.image_iff hdom).mpr hz
    have hB : B z.1 = Q v :=
      complexFibreActualExteriorBoundedFourierDefect_ofCore
        C σ hSmooth P A j a b hab hAj hBj v
    have hReconstruct : absD d + Q v = ((T v : E) : HC) :=
      complexFibreActualExteriorDtNFourierDefect_reconstruct
        C σ hSmooth P A j a hAj v
    have hDifference : (z.2 : HC) - B z.1 = absD d := by
      rw [hT]
      change ((T v : E) : HC) - B (v : E) = absD d
      rw [hB, ← hReconstruct]
      abel
    have hFour : (((v : E) : HC), absD d) ∈ absDGraph :=
      (absDGraph_iff _).mpr ⟨d, rfl⟩
    change ((z.1 : HC), (z.2 : HC) - B z.1) ∈ absDGraph
    rw [hDifference]
    exact hFour
  have hClosure : closure (T.graph : Set (E × E)) ⊆ S :=
    closure_minimal hOriginal hClosed
  have hClosable := complexFibreActualExteriorRealDtNRealOperator_isClosable
    C σ hSmooth P A j a hAj
  have hGraph : p ∈ T.graph.topologicalClosure := by
    rw [hClosable.graph_closure_eq_closure_graph]
    exact hp
  have hMem : p ∈ closure (T.graph : Set (E × E)) := by
    simpa only [Submodule.topologicalClosure_coe] using hGraph
  exact hClosure hMem

/-- Every domain element of the MINIMAL closed original geometric
exterior DtN belongs to the TRUE maximal two-sided Fourier H¹ domain.
This is one explicit, nontrivial D(closure T)⊆D(|D|) inclusion. -/
theorem complexFibreActualExteriorDtNClosure_domain_mem_absD
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.domain) :
    (((v : E) : HC)) ∈ absDDomain := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  have hGraph : (((v : E), T.closure v) : E × E) ∈ T.closure.graph :=
    LinearPMap.mem_graph T.closure v
  have hFour := complexFibreActualExteriorDtNClosure_graph_in_fourier_bounded
    C σ hSmooth P A j a b hab hAj hBj
    (((v : E), T.closure v) : E × E) hGraph
  obtain ⟨d, hd⟩ := (absDGraph_iff _).mp hFour
  have hv : (((v : E) : HC)) = d.val :=
    congrArg Prod.fst hd
  rw [hv]
  exact d.property

/-- Quantitative graph identity on the MINIMAL CLOSED original
geometric DtN domain, obtained WITHOUT assuming it equals the
maximal |D| domain. The correction here is the uniquely bounded
extension of the actual original geometry. -/
theorem complexFibreActualExteriorDtNClosure_action_eq_fourier_plus_bounded
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.domain) :
    (((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure v : E) : HC) =
      absD ⟨(((v : E) : HC)),
        complexFibreActualExteriorDtNClosure_domain_mem_absD
          C σ hSmooth P A j a b hab hAj hBj v⟩ +
      complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj (v : E) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let B := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  have hGraph : (((v : E), T.closure v) : E × E) ∈ T.closure.graph :=
    LinearPMap.mem_graph T.closure v
  have hFour := complexFibreActualExteriorDtNClosure_graph_in_fourier_bounded
    C σ hSmooth P A j a b hab hAj hBj
    (((v : E), T.closure v) : E × E) hGraph
  obtain ⟨d, hd⟩ := (absDGraph_iff _).mp hFour
  have hx : (((v : E) : HC)) = d.val := congrArg Prod.fst hd
  have hy : (((T.closure v : E) : HC)) - B (v : E) = absD d :=
    congrArg Prod.snd hd
  have hdEq : d = ⟨(((v : E) : HC)),
      complexFibreActualExteriorDtNClosure_domain_mem_absD
        C σ hSmooth P A j a b hab hAj hBj v⟩ := by
    apply Subtype.ext
    exact hx.symm
  calc
    (((T.closure v : E) : HC)) =
        ((((T.closure v : E) : HC)) - B (v : E)) + B (v : E) :=
      (sub_add_cancel _ _).symm
    _ = absD d + B (v : E) := by rw [hy]
    _ = absD ⟨(((v : E) : HC)),
          complexFibreActualExteriorDtNClosure_domain_mem_absD
            C σ hSmooth P A j a b hab hAj hBj v⟩ +
          B (v : E) := by rw [hdEq]


/-- Graph-norm control of the TRUE maximal Fourier derivative on
the MINIMAL closed original geometric DtN domain. The only zeroth-order
loss is the PREVIOUSLY established 2/(b-a) bound of the ACTUAL Q_geom.
This is not a reverse domain/core theorem. -/
theorem complexFibreActualExteriorDtNClosure_absD_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.domain) :
    ‖absD ⟨(((v : E) : HC)),
      complexFibreActualExteriorDtNClosure_domain_mem_absD
        C σ hSmooth P A j a b hab hAj hBj v⟩‖ ≤
    ‖((((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure v : E) : HC))‖ +
      (2 / (b - a)) * ‖(v : E)‖ := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let B := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  let d : absDDomain := ⟨(((v : E) : HC)),
    complexFibreActualExteriorDtNClosure_domain_mem_absD
      C σ hSmooth P A j a b hab hAj hBj v⟩
  have hAction : (((T.closure v : E) : HC)) =
      absD d + B (v : E) :=
    complexFibreActualExteriorDtNClosure_action_eq_fourier_plus_bounded
      C σ hSmooth P A j a b hab hAj hBj v
  have hRearrange : absD d =
      (((T.closure v : E) : HC)) - B (v : E) := by
    rw [hAction]
    abel
  have hBound : ‖B (v : E)‖ ≤
      (2 / (b - a)) * ‖(v : E)‖ :=
    complexFibreActualExteriorBoundedFourierDefect_norm_le
      C σ hSmooth P A j a b hab hAj hBj (v : E)
  calc
    ‖absD d‖ =
        ‖(((T.closure v : E) : HC)) - B (v : E)‖ :=
      congrArg norm hRearrange
    _ ≤ ‖(((T.closure v : E) : HC))‖ + ‖B (v : E)‖ :=
      norm_sub_le _ _
    _ ≤ ‖(((T.closure v : E) : HC))‖ +
         (2 / (b - a)) * ‖(v : E)‖ :=
      add_le_add_left hBound _

/-- Reverse graph-norm estimate on the same ACTUAL minimal closed domain.
Together with the previous estimate, its graph norm is equivalent to
the restriction of the maximal Fourier H¹ graph norm. Domain equality,
however, still needs a proof that the original smooth geometric core
is dense in the full maximal Fourier graph topology. -/
theorem complexFibreActualExteriorDtNClosure_normal_norm_le_absD
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.domain) :
    ‖((((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure v : E) : HC))‖ ≤
    ‖absD ⟨(((v : E) : HC)),
      complexFibreActualExteriorDtNClosure_domain_mem_absD
        C σ hSmooth P A j a b hab hAj hBj v⟩‖ +
      (2 / (b - a)) * ‖(v : E)‖ := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let B := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  let d : absDDomain := ⟨(((v : E) : HC)),
    complexFibreActualExteriorDtNClosure_domain_mem_absD
      C σ hSmooth P A j a b hab hAj hBj v⟩
  have hAction : (((T.closure v : E) : HC)) =
      absD d + B (v : E) :=
    complexFibreActualExteriorDtNClosure_action_eq_fourier_plus_bounded
      C σ hSmooth P A j a b hab hAj hBj v
  have hBound : ‖B (v : E)‖ ≤
      (2 / (b - a)) * ‖(v : E)‖ :=
    complexFibreActualExteriorBoundedFourierDefect_norm_le
      C σ hSmooth P A j a b hab hAj hBj (v : E)
  calc
    ‖(((T.closure v : E) : HC))‖ = ‖absD d + B (v : E)‖ :=
      congrArg norm hAction
    _ ≤ ‖absD d‖ + ‖B (v : E)‖ := norm_add_le _ _
    _ ≤ ‖absD d‖ + (2 / (b - a)) * ‖(v : E)‖ :=
      add_le_add_left hBound _

end ArithCoh.Archimedean
end
