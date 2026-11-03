module

public import RequestProject.Archimedean.ComplexFibreRealFourierSmoothScalarCore
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

/-!
# Fourier completeness of the complex span of TRUE original real traces

The original globally smooth scalar chart-data producer realizes
both REAL Fourier components of every signed mode in the genuine
probability-Haar boundary Hilbert space. Mathlib's actual Fourier
Hilbert basis has dense complex-linear span. As every complex Fourier
mode is the sum of an original real cosine-type trace and I times an
original real sine-type trace, the complex-linear span of the
ORIGINAL surface real-trace range is dense in the full complex H.

WARNING: this is density of the COMPLEX-LINEAR SPAN of the real trace
range, not density of the real trace range itself. Complex scalar
multiplication does not preserve the real-valued boundary condition.
The remaining required theorem concerns the REAL subspace of H,
not this complexification. This distinction prevents smuggling
real-range density through complex span.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realSmoothTraceFourierDensityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Both genuine real Fourier component Haar-L² traces lie in the
COMPLEX span of the actual original smooth real-trace range. -/
theorem complexFibreOriginalRealTrace_modePart_mem_complexSpan
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    modePartH L n ∈
      Submodule.span ℂ (Set.range
        (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj)) := by
  apply Submodule.subset_span
  exact ⟨complexFibreRealFourierSmoothScalar C σ hSmooth j b hBj L n,
    complexFibreRealFourierSmoothScalar_realCircleTrace_eq
      C σ hSmooth j b hBj L n⟩

/-- Every actual two-sided complex Fourier mode is in the complex
span of ACTUAL original globally smooth real traces; its two
real-valued components are produced independently by the original
global chart-test construction. -/
theorem complexFibreOriginalRealTrace_mode_mem_complexSpan
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    mode n ∈
      Submodule.span ℂ (Set.range
        (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj)) := by
  rw [← modePartH_re_add_im n]
  exact (Submodule.span ℂ (Set.range
    (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj))).add_mem
      (complexFibreOriginalRealTrace_modePart_mem_complexSpan
        C σ hSmooth j b hBj Complex.reCLM n)
      ((Submodule.span ℂ (Set.range
        (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj))).smul_mem
          Complex.I
          (complexFibreOriginalRealTrace_modePart_mem_complexSpan
            C σ hSmooth j b hBj Complex.imCLM n))

/-- The COMPLEX linear span of the actual original real geometric
circle trace range is dense in the full complex probability-Haar
L² boundary space. This is proved from Mathlib's genuine Fourier
HilbertBasis.dense_span, not a supplied Fourier completeness axiom. -/
theorem complexFibreOriginalRealTrace_complexSpan_dense
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (Submodule.span ℂ (Set.range
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range
    (complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj))
  have hSpan :
      Submodule.span ℂ (Set.range (mode : ℤ → H)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro v ⟨n, rfl⟩
    exact complexFibreOriginalRealTrace_mode_mem_complexSpan
      C σ hSmooth j b hBj n
  have hDense : (Submodule.span ℂ (Set.range (mode : ℤ → H))).topologicalClosure =
      ⊤ := by
    simpa only [mode] using (fourierBasis.dense_span)
  have hMono := Submodule.topologicalClosure_mono hSpan
  change S.topologicalClosure = ⊤
  exact top_unique (hDense ▸ hMono)

end ArithCoh.Archimedean
end
