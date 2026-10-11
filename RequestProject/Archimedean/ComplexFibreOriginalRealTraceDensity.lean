module

public import RequestProject.Archimedean.WentworthCircleRealProjection
public import RequestProject.Archimedean.ComplexFibreRealFourierSmoothScalar

set_option autoImplicit false

/-!
# Full REAL boundary trace density for ORIGINAL global smooth scalars

The actual original globally smooth scalar real trace map is
real-linear into the genuine Haar complex-L² space. Each real and
imaginary Fourier mode is in its actual image, through the proved
original compact chart-test construction.

The REAL projection of a complex Fourier term
  P(c • mode n) = Re(c) • Re(mode n) - Im(c) • Im(mode n)
is therefore itself in the ORIGINAL REAL-LINEAR trace range.
Apply the bounded REAL projector P to the genuine Fourier
Hilbert-basis series for arbitrary f:H. Each projected partial
sum is a finite REAL combination of original smooth scalar
traces. It follows that the entire real-valued boundary L²
subspace (range P) lies in the norm closure of the ORIGINAL
geometric real trace range.

No false inference from complex-span density to real-range
density is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realSmoothRangeDensityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The REAL projection of every complex coefficient times one
genuine Fourier basis mode belongs to the actual real-linear
range of ORIGINAL globally smooth geometric scalar traces. -/
theorem realPartH_fourierTerm_mem_originalSmoothRealTraceRange
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (c : ℂ) (n : ℤ) :
    realPartH (c • mode n) ∈
      LinearMap.range
        (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj) := by
  let fr := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj Complex.reCLM n
  let fi := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj Complex.imCLM n
  refine ⟨c.re • fr - c.im • fi, ?_⟩
  rw [map_sub, map_smul, map_smul,
    complexFibreRealFourierSmoothScalar_realCircleTrace_eq
      C σ hSmooth j b hBj Complex.reCLM n,
    complexFibreRealFourierSmoothScalar_realCircleTrace_eq
      C σ hSmooth j b hBj Complex.imCLM n]
  exact (realPartH_smul_mode c n).symm

/-- The real Haar-L² subspace of the actual circle is contained in
the norm closure of the ORIGINAL globally smooth REAL boundary
trace range. This is genuine REAL density, not density of a
complexification or an assumed boundary-data space. -/
theorem realBoundarySubspace_subset_closure_originalSmoothRealTrace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (realBoundarySubspace : Set H) ⊆
      closure (Set.range
        (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj)) := by
  intro v hv
  obtain ⟨f, rfl⟩ := hv
  have hSeries : HasSum
      (fun n : ℤ => realPartH (coeff f n • mode n))
      (realPartH f) := by
    simpa only [coeff, transform, mode] using
      ((fourierBasis.hasSum_repr f).mapL realPartH)
  apply mem_closure_of_tendsto hSeries
  filter_upwards [] with s
  apply subset_closure
  change (∑ n ∈ s, realPartH (coeff f n • mode n)) ∈
    LinearMap.range
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj)
  refine sum_mem ?_
  intro n hn
  exact realPartH_fourierTerm_mem_originalSmoothRealTraceRange
    C σ hSmooth j b hBj (coeff f n) n

end ArithCoh.Archimedean
end
