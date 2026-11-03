module

public import RequestProject.Archimedean.WentworthRealProjectionSpanCore
public import RequestProject.Archimedean.ComplexFibreOriginalRealTraceFourierSpanCore

set_option autoImplicit false

/-!
# Density of the ACTUAL original smooth REAL geometric circle traces

The earlier theorem only showed that the COMPLEX linear span of
real original scalar traces was dense in complex Haar H. That theorem
does NOT imply density of those real traces as a real vector space.

The present argument:
1. constructs the actual closed REAL subspace RealH=fix(P), where P
   is the genuine bounded pointwise real-part projection on Haar H;
2. proves the original smooth real trace map is REAL-linear and its
   entire range consists of fixed points of P;
3. shows P applied to the dense complex span of that range lands
   INSIDE its real span (proved independently by simultaneous
   real/imaginary projection induction);
4. uses continuity of P and complex Fourier completeness to prove
   density of the original real range in RealH, and closedness of
   RealH for the reverse inclusion.

No complexification is silently identified with the real trace range.
This is the missing REAL boundary-test density result for Wentworth §3.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance originalRealTraceDensityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The REAL linear range of the original geometrically constructed
smooth real circle trace is a submodule of the TRUE complex Haar H
regarded as a real vector space. -/
def complexFibreOriginalSmoothRealCircleTraceRange
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℝ H :=
  (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj).range

/-- The COMPLEX span of the original REAL trace range is dense
by the previously proved two-sided Fourier basis construction. -/
private theorem originalRealTraces_complexSpan_closure_eq_univ
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    closure (Submodule.span ℂ (Set.range
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj)) : Set H) = (Set.univ : Set H) := by
  rw [← Submodule.topologicalClosure_coe]
  rw [complexFibreOriginalRealTrace_complexSpan_dense
    C σ hSmooth j b hBj]
  rfl

/-- REAL density, with no appeal to closure of the complex span as if
it were the real span. Every point in the genuine real Haar
subspace lies in the topological closure of the actual REAL linear
range of original globally smooth real circle traces. -/
theorem complexFibreOriginalSmoothRealTrace_dense_in_RealH
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    RealH ≤
      (complexFibreOriginalSmoothRealCircleTraceRange
        C σ hSmooth j b hBj).topologicalClosure := by
  let T := complexFibreSmoothScalarRealCircleTraceAt
    C σ hSmooth j b hBj
  let R : Submodule ℝ H := T.range
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range T)
  have hFix (x : H) (hx : x ∈ Set.range T) :
      realProjection x = x := by
    rcases hx with ⟨f, rfl⟩
    exact (mem_RealH_iff _).mp
      (originalSmoothRealTrace_mem_RealH
        C σ hSmooth j b hBj f)
  have hRealSpan :
      Submodule.span ℝ (Set.range T) = R := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun x hx => hx)
    · intro x hx
      exact Submodule.subset_span hx
  have hImages :
      (S : Set H) ⊆ realProjection ⁻¹' closure (R : Set H) := by
    intro x hx
    change realProjection x ∈ closure (R : Set H)
    have hP := realProjection_complexSpan_subset_realSpan
      (Set.range T) hFix x hx
    rw [hRealSpan] at hP
    exact subset_closure hP
  have hClosed :
      IsClosed (realProjection ⁻¹' closure (R : Set H)) :=
    isClosed_closure.preimage realProjection.continuous
  have hClosure :
      closure (S : Set H) ⊆
        realProjection ⁻¹' closure (R : Set H) :=
    closure_minimal hImages hClosed
  intro y hy
  have hlim : y ∈ closure (S : Set H) := by
    change y ∈ closure (Submodule.span ℂ (Set.range T) : Set H)
    rw [originalRealTraces_complexSpan_closure_eq_univ
      C σ hSmooth j b hBj]
    trivial
  have hPy := (mem_RealH_iff y).mp hy
  have hmem := hClosure hlim
  change realProjection y ∈ closure (R : Set H) at hmem
  rw [hPy] at hmem
  change y ∈
    (complexFibreOriginalSmoothRealCircleTraceRange
      C σ hSmooth j b hBj).topologicalClosure
  simpa only [complexFibreOriginalSmoothRealCircleTraceRange,
    Submodule.topologicalClosure_coe] using hmem

/-- The real range CLOSURE is EXACTLY the genuine real-valued Haar
subspace. This is the correct, strictly REAL density theorem for
the original geometric boundary tests of Wentworth §3. -/
theorem complexFibreOriginalSmoothRealTrace_closure_eq_RealH
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreOriginalSmoothRealCircleTraceRange
      C σ hSmooth j b hBj).topologicalClosure = RealH := by
  apply le_antisymm
  · intro y hy
    have hRange :
        (complexFibreOriginalSmoothRealCircleTraceRange
          C σ hSmooth j b hBj : Set H) ⊆ (RealH : Set H) := by
      rintro x ⟨f, rfl⟩
      exact originalSmoothRealTrace_mem_RealH
        C σ hSmooth j b hBj f
    have hClosed :=
      closure_minimal hRange isClosed_RealH
    apply hClosed
    simpa only [Submodule.topologicalClosure_coe] using hy
  · exact complexFibreOriginalSmoothRealTrace_dense_in_RealH
      C σ hSmooth j b hBj

end ArithCoh.Archimedean
end
