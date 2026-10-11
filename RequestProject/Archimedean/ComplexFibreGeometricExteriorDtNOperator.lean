module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNSingleValued
public import Mathlib.LinearAlgebra.LinearPMap

set_option autoImplicit false

/-!
# The actual ORIGINAL geometric exterior Dirichlet-to-Neumann PARTIAL OPERATOR

The original globally smooth real harmonic exterior boundary/normal
relation was proved real-linear, positive, to have dense real domain,
and SINGLE-VALUED. We now use Mathlib's graph-to-partial-linear-map
construction to turn this ORIGINAL geometric relation into a genuine
densely-defined-on-the-real-subspace real-linear DtN operator.

The graph equals the original geometric relation EXACTLY. Its domain
consists of boundary values of true original globally smooth harmonic
exteriors. Its normal is the original radius-scaled outward derivative,
with the original compact-exterior Green and zero-mode laws. The
operator is not presumed bounded or defined at every H boundary value,
nor is it identified with Fourier |n|.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricDtNPartialTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The actual ORIGINAL radius-scaled exterior real Dirichlet-to-Neumann
map. Its source and target are the existing complex circle Haar-Hilbert
space regarded as REAL modules; the domain will be proved dense exactly
inside its canonical real-valued closed subspace. The operator is
partially defined and not incorrectly extended to all complex L². -/
def complexFibreActualExteriorRealDtNOperator
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    H →ₗ.[ℝ] H :=
  (complexFibreActualExteriorRealDtNSubmodule
    C σ hSmooth P A j b hBj).toLinearPMap

/-- Crucial identification: the graph of the constructed original
partial real DtN operator is EXACTLY the genuine original exterior
harmonic boundary/normal relation, not just a subset of it. -/
theorem complexFibreActualExteriorRealDtNOperator_graph_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).graph =
    complexFibreActualExteriorRealDtNSubmodule
      C σ hSmooth P A j b hBj := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨v, n⟩ hv hzero
  change v = 0 at hzero
  subst v
  exact complexFibreActualExteriorRealDtNRelation_vertical_zero
    C σ hSmooth P A j b hBj n hv

/-- Exactly characterize the operator domain as the set of boundary
values of true original smooth REAL harmonic exteriors. -/
theorem complexFibreActualExteriorRealDtNOperator_domain_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ((complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).domain : Set H) =
    {v : H | ∃ n : H,
      (v, n) ∈ complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj} := by
  rw [complexFibreActualExteriorRealDtNOperator,
    Submodule.toLinearPMap_domain]
  ext v
  constructor
  · rintro ⟨⟨v₀, n⟩, hp, hv⟩
    change v₀ = v at hv
    exact ⟨n, hv ▸ hp⟩
  · rintro ⟨n, hn⟩
    exact ⟨(v, n), hn, rfl⟩

/-- The operator domain is DENSE in the ORIGINAL closed REAL boundary
subspace, and cannot be asserted dense in the full complex Haar L²
space without the later separate complexification. -/
theorem complexFibreActualExteriorRealDtNOperator_domain_closure
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    closure ((complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).domain : Set H) =
      (realBoundarySubspace : Set H) := by
  rw [complexFibreActualExteriorRealDtNOperator_domain_eq]
  exact complexFibreActualExteriorRealDtNRelation_domain_dense
    C σ hSmooth P A j b hBj

/-- Every original geometric relation pair is the graph of the UNIQUE
normal value of the actual original partial real DtN operator. -/
theorem complexFibreActualExteriorRealDtNOperator_on_pair
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v n : H)
    (hpair : (v, n) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj) :
    ∃ hv : v ∈ (complexFibreActualExteriorRealDtNOperator
        C σ hSmooth P A j b hBj).domain,
      complexFibreActualExteriorRealDtNOperator
        C σ hSmooth P A j b hBj ⟨v, hv⟩ = n := by
  have hgraph : (v, n) ∈
      (complexFibreActualExteriorRealDtNOperator
        C σ hSmooth P A j b hBj).graph := by
    rw [complexFibreActualExteriorRealDtNOperator_graph_eq]
    exact hpair
  obtain ⟨w, hw, hnorm⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
  let hv : v ∈ (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).domain := by
    simpa only [← hw] using w.property
  refine ⟨hv, ?_⟩
  have heq : w = (⟨v, hv⟩ :
      (complexFibreActualExteriorRealDtNOperator
        C σ hSmooth P A j b hBj).domain) := Subtype.ext hw
  rw [← heq]
  exact hnorm

/-- Actual exterior DtN positivity, with no abstract positive-operator
assumption. It is inherited from the original compact-exterior
Green energy of the represented original smooth harmonic scalar. -/
theorem complexFibreActualExteriorRealDtNOperator_nonneg
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).domain) :
    0 ≤ (inner ℂ (v : H)
      (complexFibreActualExteriorRealDtNOperator
        C σ hSmooth P A j b hBj v)).re := by
  have hpair := LinearPMap.mem_graph
    (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj) v
  rw [complexFibreActualExteriorRealDtNOperator_graph_eq] at hpair
  exact complexFibreActualExteriorRealDtNRelation_nonneg
    C σ hSmooth P A j b hBj _ hpair

/-- The genuine geometric exterior normal of EVERY value in the
original partial DtN domain has zero constant Fourier coefficient,
derived from original harmonic flux conservation. -/
theorem complexFibreActualExteriorRealDtNOperator_normal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).domain) :
    coeff (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj v) 0 = 0 := by
  have hpair := LinearPMap.mem_graph
    (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj) v
  rw [complexFibreActualExteriorRealDtNOperator_graph_eq] at hpair
  exact complexFibreActualExteriorRealDtNRelation_normal_mean_zero
    C σ hSmooth P A j b hBj _ hpair

/-- The operator acts between the ACTUAL REAL-valued Haar boundary
subspaces on its geometric domain: both value and normal are real. -/
theorem complexFibreActualExteriorRealDtNOperator_real_components
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj).domain) :
    (v : H) ∈ realBoundarySubspace ∧
      complexFibreActualExteriorRealDtNOperator
        C σ hSmooth P A j b hBj v ∈ realBoundarySubspace := by
  have hpair := LinearPMap.mem_graph
    (complexFibreActualExteriorRealDtNOperator
      C σ hSmooth P A j b hBj) v
  rw [complexFibreActualExteriorRealDtNOperator_graph_eq] at hpair
  exact complexFibreActualExteriorRealDtNRelation_components_real
    C σ hSmooth P A j b hBj _ hpair

end ArithCoh.Archimedean
end
