module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexGraphReverse
public import RequestProject.Archimedean.WentworthCircleAbsDPartialOperator

set_option autoImplicit false

/-!
# Complexified ORIGINAL compact-exterior DtN as an unbounded operator

The real compact-exterior smooth harmonic DtN graph, after its
minimal real closure and canonical complexification, was shown
in preceding source candidates to coincide with the actual
two-sided Fourier |D| graph plus the original bounded geometric
normal correction Q_geom,C.

Here that SAME complexified original closed graph is installed as
a Mathlib complex LinearPMap.  Its domain is proved to be exactly
the maximal signed-Fourier weighted H¹ domain, with no new
elliptic-domain assumption.  Its action is literally
|D| + Q_geom,C.  The graph is densely defined and closed.

This does not identify the physical two-sided jump operator of
Wentworth Proposition 3.5, nor its determinant, and it does not
assert that arbitrary complex smooth harmonic representatives
have already been equated to this graph.  Those are separate
geometric and spectral endpoints.

SOURCE ONLY: no Lean/lake build and no recursive axiom audit.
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
local notation "HC" => WentworthCircle.H

local instance actualComplexPartialTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Remove from a complex boundary pair its ORIGINAL bounded
geometric zeroth-order correction, leaving the signed Fourier
graph pair.  The correction is not independently chosen. -/
def complexFibreActualExteriorComplexDtNFourierGraphComparison
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (HC × HC) →ₗ[ℂ] (HC × HC) :=
  (LinearMap.fst ℂ HC HC).prod
    ((LinearMap.snd ℂ HC HC) -
      (complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj).toLinearMap.comp
        (LinearMap.fst ℂ HC HC))

/-- The new operator's complex submodule is an exact preimage of
the TRUE closed Fourier graph under the geometrically constructed
bounded normal correction. -/
def complexFibreActualExteriorComplexDtNGraphSubmodule
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℂ (HC × HC) :=
  absDGraphSubmodule.comap
    (complexFibreActualExteriorComplexDtNFourierGraphComparison
      C σ hSmooth P A j a b hab hAj hBj)

/-- The complex graph submodule is IDENTICAL as a set to the
real-geometric minimal-closure complexification from the
preceding module, not merely another Fourier model. -/
theorem complexFibreActualExteriorComplexDtNGraph_mem_iff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : HC × HC) :
    z ∈ complexFibreActualExteriorComplexDtNGraphSubmodule
      C σ hSmooth P A j a b hab hAj hBj ↔
    z ∈ complexFibreActualExteriorComplexifiedClosedDtNGraph
      C σ hSmooth P A j a hAj := by
  change
    (z.1, z.2 -
      complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj z.1) ∈ absDGraph ↔ _
  exact (complexFibreActualExteriorComplexifiedClosedDtNGraph_iff
    C σ hSmooth P A j a b hab hAj hBj z).symm

/-- Normal trace uniqueness of the actual complexified closed
geometric graph, inherited from the full Fourier graph plus a
linear bounded correction: there is no vertical kernel. -/
theorem complexFibreActualExteriorComplexDtNGraph_vertical_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (z : HC × HC)
    (hz : z ∈ complexFibreActualExteriorComplexDtNGraphSubmodule
      C σ hSmooth P A j a b hab hAj hBj)
    (hzero : z.1 = 0) : z.2 = 0 := by
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  have hF :
      (z.1, z.2 - Q z.1) ∈ absDGraphSubmodule := hz
  have hOut := absDGraphSubmodule_vertical_zero
    (z.1, z.2 - Q z.1) hF hzero
  rw [hzero, map_zero, sub_zero] at hOut
  exact hOut

/-- A genuine complex LINEAR PARTIAL OPERATOR on physical boundary
Haar L², obtained from the original real compact-exterior
harmonic DtN graph rather than independently assigned spectral
multipliers. -/
def complexFibreActualExteriorComplexDtNPartial
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    HC →ₗ.[ℂ] HC :=
  (complexFibreActualExteriorComplexDtNGraphSubmodule
    C σ hSmooth P A j a b hab hAj hBj).toLinearPMap

/-- Exact graph identification of the original closed and
complexified compact-fibre exterior DtN operator. -/
theorem complexFibreActualExteriorComplexDtNPartial_graph_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj).graph =
    complexFibreActualExteriorComplexDtNGraphSubmodule
      C σ hSmooth P A j a b hab hAj hBj := by
  exact Submodule.toLinearPMap_graph_eq
    (complexFibreActualExteriorComplexDtNGraphSubmodule
      C σ hSmooth P A j a b hab hAj hBj)
    (complexFibreActualExteriorComplexDtNGraph_vertical_zero
      C σ hSmooth P A j a b hab hAj hBj)

/-- The COMPLEX original compact-fibre operator has precisely
the maximal two-sided Fourier H¹ domain. This follows from
the source-level actual real H¹ harmonic core equality, not
from mere L² density. -/
theorem complexFibreActualExteriorComplexDtNPartial_domain_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj).domain = absDDomain := by
  rw [complexFibreActualExteriorComplexDtNPartial,
    Submodule.toLinearPMap_domain]
  ext f
  constructor
  · rintro ⟨z, hz, hfst⟩
    have hFour :
      (z.1, z.2 -
        complexFibreActualExteriorBoundedFourierDefectComplex
          C σ hSmooth P A j a b hab hAj hBj z.1) ∈ absDGraph := hz
    obtain ⟨u, hu⟩ := (absDGraph_iff _).mp hFour
    have hf : f = u.val := hfst.symm.trans (congrArg Prod.fst hu)
    rw [hf]
    exact u.property
  · intro hf
    let Q := complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj
    refine ⟨(f, absD ⟨f, hf⟩ + Q f), ?_, rfl⟩
    change (f, (absD ⟨f, hf⟩ + Q f) - Q f) ∈ absDGraph
    simpa only [add_sub_cancel_right] using
      (absDGraph_iff _).mpr
        ⟨⟨f, hf⟩, rfl⟩

/-- Action on its ENTIRE original complexified geometric
unbounded domain is exactly the original Fourier |D| plus
the uniquely extended original geometric normal correction. -/
theorem complexFibreActualExteriorComplexDtNPartial_apply
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain) :
    complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj
        ⟨f.val, by
          rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
            C σ hSmooth P A j a b hab hAj hBj]
          exact f.property⟩ =
      absD f +
        complexFibreActualExteriorBoundedFourierDefectComplex
          C σ hSmooth P A j a b hab hAj hBj f.val := by
  let Q := complexFibreActualExteriorBoundedFourierDefectComplex
    C σ hSmooth P A j a b hab hAj hBj
  have hp :
      (f.val, absD f + Q f.val) ∈
        (complexFibreActualExteriorComplexDtNPartial
          C σ hSmooth P A j a b hab hAj hBj).graph := by
    rw [complexFibreActualExteriorComplexDtNPartial_graph_eq]
    change (f.val, (absD f + Q f.val) - Q f.val) ∈ absDGraph
    simpa only [add_sub_cancel_right] using
      (absDGraph_iff _).mpr ⟨f, rfl⟩
  have hf :
      f.val ∈
        (complexFibreActualExteriorComplexDtNPartial
          C σ hSmooth P A j a b hab hAj hBj).domain := by
    rw [complexFibreActualExteriorComplexDtNPartial_domain_eq]
    exact f.property
  exact ((LinearPMap.image_iff hf).mpr hp).symm

/-- A closed unbounded complex operator, with the exact ORIGINAL
complexified compact-exterior real DtN graph, not a new formal
selfadjoint extension inserted as an assumption. -/
theorem complexFibreActualExteriorComplexDtNPartial_isClosed
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj).IsClosed := by
  change IsClosed ((complexFibreActualExteriorComplexDtNPartial
    C σ hSmooth P A j a b hab hAj hBj).graph : Set (HC × HC))
  rw [complexFibreActualExteriorComplexDtNPartial_graph_eq]
  have hSets :
      (complexFibreActualExteriorComplexDtNGraphSubmodule
        C σ hSmooth P A j a b hab hAj hBj : Set (HC × HC)) =
      complexFibreActualExteriorComplexifiedClosedDtNGraph
        C σ hSmooth P A j a hAj := by
    ext z
    exact complexFibreActualExteriorComplexDtNGraph_mem_iff
      C σ hSmooth P A j a b hab hAj hBj z
  rw [hSets]
  exact complexFibreActualExteriorComplexifiedClosedDtNGraph_isClosed
    C σ hSmooth P A j a b hab hAj hBj

/-- Dense complex source domain from the original TWO-SIDED
signed Fourier modes, not from real-only boundary samples. -/
theorem complexFibreActualExteriorComplexDtNPartial_denseDomain
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Dense ((complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj).domain : Set HC) := by
  rw [complexFibreActualExteriorComplexDtNPartial_domain_eq]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    absDDomain_dense

end ArithCoh.Archimedean
end
