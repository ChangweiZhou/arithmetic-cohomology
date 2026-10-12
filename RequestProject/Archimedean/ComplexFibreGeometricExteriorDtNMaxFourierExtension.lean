module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNClosedFourierGraph
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealBoundedFourier

set_option autoImplicit false

/-!
# A concrete maximal closed real Fourier-plus-GEOMETRIC DtN graph

The original smooth geometric exterior DtN is a densely defined
positive real operator. Its **minimal** closed graph is already
known to lie in the graph of the maximal signed Fourier |D| plus
the ACTUAL canonically bounded, real-valued geometric correction
Q_geom. The reverse graph containment is the missing H¹ core theorem.

Here we make that comparison operator's full graph into a literal
CLOSED REAL submodule of the genuine real-valued Haar E × E.

  S_max = { (v,n): v∈D(|D|), n=|D|v+Q_geom v }.

This is an actual geometric Fourier extension, because Q_geom was
constructed by extension of the true original smooth harmonic
exterior normal defect, not postulated as an arbitrary bounded Q.

The original minimal geometric DtN closure embeds into S_max;
the new maximal graph is closed by the existing exact closedness
of |D| and continuity of the genuine bounded Q_geom.

This result does NOT assert the missing reverse inclusion, normal
trace regularity for arbitrary H¹ input, or essential selfadjointness
of the original compact-surface unbounded DtN. It must not be used
to identify their determinants until the geometric core is proved.

Source-only candidate, not kernel-checked; no compilation run.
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

local instance geometricMaxFourierTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The REAL-linear map taking an arbitrary REAL boundary
value/normal pair to its signed Fourier-graph comparison pair:
(v,n) ↦ (v,n-Q_geom v).

The bounded Q_geom is obtained from the ORIGINAL compact-exterior
Wronskian estimate, and is independent of the auxiliary outer
radius as a continuous operator. -/
def complexFibreActualExteriorDtNFourierGraphComparison
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (E × E) →ₗ[ℝ] (HC × HC) :=
  ((E.subtype).comp (LinearMap.fst ℝ E E)).prod
    (((E.subtype).comp (LinearMap.snd ℝ E E)) -
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj).toLinearMap.comp
          (LinearMap.fst ℝ E E))

/-- The maximal signed Fourier-plus-original-geometry operator graph.
Its membership is a concrete equation on the true two-sided Fourier
basis, not a separately assumed bounded model. -/
def complexFibreActualExteriorDtNMaxFourierGraph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℝ (E × E) :=
  (absDGraphSubmodule.restrictScalars ℝ).comap
    (complexFibreActualExteriorDtNFourierGraphComparison
      C σ hSmooth P A j a b hab hAj hBj)

/-- Exact characterization of the MAXIMAL Fourier-plus-geometric
comparison graph, with the original real-valued components. -/
theorem complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : E × E) :
    p ∈ complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj ↔
    (((p.1 : E) : HC),
     ((p.2 : E) : HC) -
       complexFibreActualExteriorBoundedFourierDefect
         C σ hSmooth P A j a b hab hAj hBj p.1) ∈
        absDGraph := Iff.rfl

/-- The constructed maximal real Fourier-plus-geometry relation is
CLOSED in the full E×E Hilbert graph topology, using closedness of
the genuine signed |D| and boundedness of Q_geom on all E. -/
theorem complexFibreActualExteriorDtNMaxFourierGraph_isClosed
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    IsClosed (complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj : Set (E × E)) := by
  let B := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  have hLeft : Continuous (fun p : E × E => (p.1 : HC)) :=
    continuous_subtype_val.comp continuous_fst
  have hRight : Continuous (fun p : E × E =>
      (p.2 : HC) - B p.1) :=
    (continuous_subtype_val.comp continuous_snd).sub
      (B.continuous.comp continuous_fst)
  change IsClosed {p : E × E |
    ((p.1 : HC), (p.2 : HC) - B p.1) ∈ absDGraph}
  exact absDGraph_closed.preimage (hLeft.prodMk hRight)

/-- The original MINIMAL closed geometric exterior real DtN graph
is a submodule of the newly constructed actual MAXIMAL Fourier
comparison graph. This is the rigorous already-proved direction
of the H¹ domain comparison, now attached to an explicit closed
geometric maximal extension. -/
theorem complexFibreActualExteriorDtNClosure_le_maxFourierGraph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.graph ≤
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj := by
  intro p hp
  exact (complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
    C σ hSmooth P A j a b hab hAj hBj p).mpr
    (complexFibreActualExteriorDtNClosure_graph_in_fourier_bounded
      C σ hSmooth P A j a b hab hAj hBj p hp)

/-- The only reverse inclusion still missing is the genuine H¹
harmonic-exterior graph-core result. Equating the two graphs is
equivalent to THIS reverse submodule inclusion, not to L² density. -/
theorem complexFibreActualExteriorDtNClosure_eq_maxFourierGraph_of_reverse
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hReverse :
      complexFibreActualExteriorDtNMaxFourierGraph
        C σ hSmooth P A j a b hab hAj hBj ≤
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).closure.graph) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).closure.graph =
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj :=
  le_antisymm
    (complexFibreActualExteriorDtNClosure_le_maxFourierGraph
      C σ hSmooth P A j a b hab hAj hBj)
    hReverse

/-- The maximal Fourier-plus-ACTUAL geometric DtN comparison
graph is INTRINSIC to its original inner boundary. The outer
auxiliary circle was used only for the bounded Wronskian estimate:
different admissible outer radii give exactly the same Q_geom by
the original dense harmonic exterior trace core, hence the same
maximal graph, not just isomorphic abstract spaces. -/
theorem complexFibreActualExteriorDtNMaxFourierGraph_outerRadius_independent
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b₁ b₂ : ℝ) (hab₁ : a < b₁) (hab₂ : a < b₂)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₁j : Metric.closedBall (0 : ℂ) (Real.exp b₁) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hB₂j : Metric.closedBall (0 : ℂ) (Real.exp b₂) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b₁ hab₁ hAj hB₁j =
    complexFibreActualExteriorDtNMaxFourierGraph
      C σ hSmooth P A j a b₂ hab₂ hAj hB₂j := by
  apply Submodule.ext
  intro p
  rw [
    complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b₁ hab₁ hAj hB₁j p,
    complexFibreActualExteriorDtNMaxFourierGraph_mem_iff
      C σ hSmooth P A j a b₂ hab₂ hAj hB₂j p,
    complexFibreActualExteriorBoundedFourierDefect_outerRadius_independent
      C σ hSmooth P A j a b₁ b₂ hab₁ hab₂ hAj hB₁j hB₂j]

end ArithCoh.Archimedean
end
