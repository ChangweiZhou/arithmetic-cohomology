module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexPartialOperator
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealOperator
public import RequestProject.Archimedean.WentworthHaarRealOperatorComplexificationReality

set_option autoImplicit false

/-!
# ORIGINAL smooth harmonic exterior witnesses enter the complex DtN graph

A complex harmonic scalar has a real and an imaginary component.
Before claiming an arbitrary complex harmonic source coincides
with the complexification of the original real DtN closure, we
first prove a precise source-preserving statement:

Given TWO genuine original smooth compact-exterior harmonic
boundary/normal pairs from the SAME original geometric DtN relation
(on the same surface and circle), their linear complex combination
is a pair in the canonical complexified closed geometric DtN graph.

This bridges actual original harmonic-representative witnesses to
the complex operator without postulating a complex solution or
renaming a Fourier model as a normal trace.  The converse, and
identification with the physical two-sided plumbing jump, remain
separate tasks.

Source-only candidate; no Lean/lake compilation or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

local notation "HC" => WentworthCircle.H
local notation "E" => realBoundarySubspace

/-- The original real/imag Haar components of a complex linear
combination of TWO original real-valued Haar boundary traces. -/
theorem haarRealPartToE_real_add_I_real (u v : E) :
    haarRealPartToE ((u : HC) + Complex.I • (v : HC)) = u := by
  rw [map_add, haarRealPartToE_fixed, haarRealPartToE_I,
      haarImagPartToE_real_zero]
  simp

theorem haarImagPartToE_real_add_I_real (u v : E) :
    haarImagPartToE ((u : HC) + Complex.I • (v : HC)) = v := by
  rw [map_add, haarImagPartToE_real_zero,
      haarImagPartToE_I, haarRealPartToE_fixed]
  simp

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance complexDtNWitnessTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Real and imaginary parts, each supplied by an ORIGINAL smooth
harmonic exterior representative, give a complex boundary/normal
pair in the SAME original geometric closed complex DtN graph.

The two hypotheses are membership in the ORIGINAL smooth
geometric relation (not in the target closed graph or in a
detached Fourier model). -/
theorem complexFibreActualExteriorOriginalSmoothComplexPair_mem_graph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (vr vi nr ni : E)
    (hR : (((vr : E) : HC), ((nr : E) : HC)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j a hAj)
    (hI : (((vi : E) : HC), ((ni : E) : HC)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j a hAj) :
    ((vr : HC) + Complex.I • (vi : HC),
     (nr : HC) + Complex.I • (ni : HC)) ∈
    (complexFibreActualExteriorComplexDtNPartial
      C σ hSmooth P A j a b hab hAj hBj).graph := by
  let R := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  have hRealOriginal : (vr, nr) ∈ R.graph := by
    rw [complexFibreActualExteriorRealDtNRealOperator_graph]
    exact hR
  have hImagOriginal : (vi, ni) ∈ R.graph := by
    rw [complexFibreActualExteriorRealDtNRealOperator_graph]
    exact hI
  have hEmbed : R.graph ≤ R.closure.graph :=
    LinearPMap.le_graph_of_le (LinearPMap.le_closure R)
  have hReal : (vr, nr) ∈ R.closure.graph := hEmbed hRealOriginal
  have hImag : (vi, ni) ∈ R.closure.graph := hEmbed hImagOriginal
  have hGeom :
      ((vr : HC) + Complex.I • (vi : HC),
       (nr : HC) + Complex.I • (ni : HC)) ∈
      complexFibreActualExteriorComplexifiedClosedDtNGraph
        C σ hSmooth P A j a hAj := by
    change
      (haarRealPartToE ((vr : HC) + Complex.I • (vi : HC)),
       haarRealPartToE ((nr : HC) + Complex.I • (ni : HC))) ∈
          R.closure.graph ∧
      (haarImagPartToE ((vr : HC) + Complex.I • (vi : HC)),
       haarImagPartToE ((nr : HC) + Complex.I • (ni : HC))) ∈
          R.closure.graph
    rw [haarRealPartToE_real_add_I_real vr vi,
      haarRealPartToE_real_add_I_real nr ni,
      haarImagPartToE_real_add_I_real vr vi,
      haarImagPartToE_real_add_I_real nr ni]
    exact ⟨hReal, hImag⟩
  rw [complexFibreActualExteriorComplexDtNPartial_graph_eq]
  exact (complexFibreActualExteriorComplexDtNGraph_mem_iff
    C σ hSmooth P A j a b hab hAj hBj _).mpr hGeom

/-- The SAME original pair of real harmonic representatives
determines a uniquely defined complex normal through the
constructed complex unbounded DtN partial operator; no new
complex normal value is postulated. -/
theorem complexFibreActualExteriorOriginalSmoothComplexPair_normal
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (vr vi nr ni : E)
    (hR : (((vr : E) : HC), ((nr : E) : HC)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j a hAj)
    (hI : (((vi : E) : HC), ((ni : E) : HC)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j a hAj) :
    ∃ hx :
        ((vr : HC) + Complex.I • (vi : HC)) ∈
          (complexFibreActualExteriorComplexDtNPartial
            C σ hSmooth P A j a b hab hAj hBj).domain,
      complexFibreActualExteriorComplexDtNPartial
        C σ hSmooth P A j a b hab hAj hBj
        ⟨(vr : HC) + Complex.I • (vi : HC), hx⟩ =
          (nr : HC) + Complex.I • (ni : HC) := by
  let T := complexFibreActualExteriorComplexDtNPartial
    C σ hSmooth P A j a b hab hAj hBj
  have hg :=
    complexFibreActualExteriorOriginalSmoothComplexPair_mem_graph
      C σ hSmooth P A j a b hab hAj hBj vr vi nr ni hR hI
  have hd :
      ((vr : HC) + Complex.I • (vi : HC)) ∈ T.domain :=
    LinearPMap.mem_domain_of_mem_graph hg
  exact ⟨hd, ((LinearPMap.image_iff hd).mpr hg).symm⟩

end ArithCoh.Archimedean
end
