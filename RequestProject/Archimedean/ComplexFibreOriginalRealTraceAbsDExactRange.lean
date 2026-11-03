module

public import RequestProject.Archimedean.ComplexFibreOriginalRealTraceAbsDGraphCore

set_option autoImplicit false

/-!
# Remove the finite-span qualification from the original real Fourier H¹ core

The preceding proof embeds the true finite real Fourier |D| graph into
the real span of pairs of ORIGINAL smooth scalar boundary traces. This
module shows that the span is not an artificial enlargement: the pair
construction is real-linear, so its range itself is a real submodule.

Consequently each real Fourier polynomial graph pair is produced by
ONE original globally smooth scalar, not merely a formal linear
combination of unrelated test pairs. The unspanned actual range is
graph-dense in the full real maximal |D| graph in the product Haar norm.

These are still SCALAR tests. A globally smooth prescribed scalar need
not be harmonic on the compact punctured exterior. Thus this theorem
does not claim the exterior harmonic DtN graph core.

Source-only candidate. No Lean compiler or axiom audit was run.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance originalScalarExactGraphRangeTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The genuine scalar circle trace and the actual |D| of that trace
form a REAL-linear map on the original smooth scalar carrier.
The second coordinate is the Fourier derivative, not the exterior
geometric outward normal. -/
def complexFibreOriginalRealTraceAbsDGraphLinear
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ] (HC × HC) where
  toFun f :=
    (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f,
     absD ⟨complexFibreSmoothScalarRealCircleTraceAt
       C σ hSmooth j b hBj f,
       complexFibreOriginalSmoothRealTrace_mem_absDDomain
         C σ hSmooth j b hBj f⟩)
  map_add' f g := by
    let T := complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj
    have hInput : T (f + g) = T f + T g := map_add T f g
    have hSub : (⟨T (f + g),
        complexFibreOriginalSmoothRealTrace_mem_absDDomain
          C σ hSmooth j b hBj (f + g)⟩ : absDDomain) =
        (⟨T f,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj f⟩ : absDDomain) +
        ⟨T g,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj g⟩ := Subtype.ext hInput
    apply Prod.ext
    · exact hInput
    · change absD ⟨T (f + g),
        complexFibreOriginalSmoothRealTrace_mem_absDDomain
          C σ hSmooth j b hBj (f + g)⟩ =
        absD ⟨T f,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj f⟩ +
        absD ⟨T g,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj g⟩
      rw [hSub, absD_add]
  map_smul' r f := by
    let T := complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj
    have hInput : T (r • f) = r • T f := map_smul T r f
    have hSub : (⟨T (r • f),
        complexFibreOriginalSmoothRealTrace_mem_absDDomain
          C σ hSmooth j b hBj (r • f)⟩ : absDDomain) =
        (r : ℂ) • ⟨T f,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj f⟩ := by
      apply Subtype.ext
      simpa only [Complex.real_smul] using hInput
    apply Prod.ext
    · exact hInput
    · change absD ⟨T (r • f),
        complexFibreOriginalSmoothRealTrace_mem_absDDomain
          C σ hSmooth j b hBj (r • f)⟩ =
        r • absD ⟨T f,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj f⟩
      rw [hSub, absD_smul]
      rw [Complex.real_smul]

/-- All finite real-linear combinations of original scalar graph pairs
already come from ONE original smooth scalar. There is no need to
replace the original range by a formal real span. -/
theorem complexFibreOriginalRealTraceAbsDGraphSpan_eq_range
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreOriginalSmoothRealTraceAbsDGraphSpan
      C σ hSmooth j b hBj =
      (complexFibreOriginalRealTraceAbsDGraphLinear
        C σ hSmooth j b hBj).range := by
  change Submodule.span ℝ (Set.range
      (complexFibreOriginalRealTraceAbsDGraphLinear
        C σ hSmooth j b hBj)) =
    (complexFibreOriginalRealTraceAbsDGraphLinear
      C σ hSmooth j b hBj).range
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => hx)
  · intro x hx
    exact Submodule.subset_span hx

/-- Every finite real Fourier graph polynomial has a SINGLE genuine
original globally smooth scalar witness with that exact value and
|D| image. No harmonicity claim is made about its exterior. -/
theorem realFourierGraphSpan_originalSmoothScalar_witness
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : HC × HC) (hp : p ∈ realFourierGraphSpan) :
    ∃ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
      p = (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f,
        absD ⟨complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj f,
          complexFibreOriginalSmoothRealTrace_mem_absDDomain
            C σ hSmooth j b hBj f⟩) := by
  have hMem :
      p ∈ (complexFibreOriginalRealTraceAbsDGraphLinear
        C σ hSmooth j b hBj).range := by
    rw [← complexFibreOriginalRealTraceAbsDGraphSpan_eq_range
      C σ hSmooth j b hBj]
    exact (realFourierGraphSpan_le_originalRealScalarGraphSpan
      C σ hSmooth j b hBj) hp
  obtain ⟨f, hf⟩ := hMem
  refine ⟨f, ?_⟩
  exact hf.symm

/-- Actual, unspanned, REAL smooth scalar H¹ graph-range density:
every real point of the maximal signed Fourier |D| graph can be
approximated jointly in boundary value and Fourier normal by
actual SINGLE original scalar fields. -/
theorem complexFibreOriginalSmoothRealScalar_absD_actualRange_graph_dense
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain)
    (hf : f.val ∈ realBoundarySubspace) :
    (f.val, absD f) ∈
      closure (complexFibreOriginalSmoothRealTraceAbsDGraphSet
        C σ hSmooth j b hBj) := by
  have hDense :=
    complexFibreOriginalSmoothRealScalar_absD_graph_dense
      C σ hSmooth j b hBj f hf
  rw [complexFibreOriginalRealTraceAbsDGraphSpan_eq_range
    C σ hSmooth j b hBj] at hDense
  change (f.val, absD f) ∈ closure
    (complexFibreOriginalSmoothRealTraceAbsDGraphSet
      C σ hSmooth j b hBj)
  exact hDense

end ArithCoh.Archimedean
end
