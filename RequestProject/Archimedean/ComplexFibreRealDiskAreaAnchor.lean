module

public import RequestProject.Archimedean.ComplexFibreAreaWeightLower
public import RequestProject.Archimedean.ComplexFibreScalarAreaL2

set_option autoImplicit false

/-!
# Unweighted real disk L² mass from the original global area integral

The bound is derived from the exact compact-chart change of variables for
the actual original area measure and the positive *constructed* lower
bound of its chart weight. Neither an abstract Sobolev embedding nor an
assumed comparison between coordinate area and canonical area is used.

The input is an original globally smooth complex scalar; no completed
graph trace is claimed at this stage.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realDiskAreaAnchorTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance realDiskAreaAnchorMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance realDiskAreaAnchorBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- Squared real part of an actual original smooth scalar is a genuine
continuous nonnegative real function on the compact complex fibre. -/
theorem complexFibreSmoothScalar_re_sq_continuous
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Continuous (fun p : ComplexRationalPoint C σ => (f.val p).re ^ 2) :=
  ((Complex.continuous_re.comp
    (complexFibreSmoothScalar_continuous C σ hSmooth f)).pow 2)

/-- The original compact-chart integration theorem specialized to the
LITERAL squared real scalar. The two integrals are over the original
geometric inverse-chart disk and actual complex-plane area, respectively. -/
theorem complexFibreSmoothScalar_realSq_compactChart_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∫ p in
        (complexFibreLineFrameChart C σ hSmooth O j).symm '' B,
          (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth O P A)) =
      ∫ z in B, A.weight j z *
        (f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z)).re ^ 2 := by
  have hf : Continuous (fun p : ComplexRationalPoint C σ =>
      (((f.val p).re ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (complexFibreSmoothScalar_re_sq_continuous C σ hSmooth f)
  have h := complexFibreGlobalAreaMeasure_compact_chart_integral
    C σ hSmooth O P A
      (fun p : ComplexRationalPoint C σ => (((f.val p).re ^ 2 : ℝ) : ℂ))
      hf j B hB hBj
  have hr := congrArg Complex.re h
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re] using hr

/-- The real squared scalar is globally integrable for the ACTUAL
constructed Borel area measure; this uses finite area and compactness. -/
theorem complexFibreSmoothScalar_realSq_global_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun p : ComplexRationalPoint C σ => (f.val p).re ^ 2) (complexFibreGlobalAreaMeasure C σ hSmooth O P A) := by
  have hc : Continuous (fun p : ComplexRationalPoint C σ =>
      (((f.val p).re ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (complexFibreSmoothScalar_re_sq_continuous C σ hSmooth f)
  have h := complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A
    (fun p : ComplexRationalPoint C σ =>
      (((f.val p).re ^ 2 : ℝ) : ℂ)) hc
  simpa only [Complex.ofReal_re] using h.re

/-- A strictly positive constant, PRODUCED from the original area density,
converts unweighted Euclidean disk real mass to the original full global
scalar area integral. No measure-comparison assumption is supplied. -/
theorem complexFibreSmoothScalar_realSq_closedDisk_area_anchor
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ c : ℝ, 0 < c ∧
      c * (∫ z in Metric.closedBall (0 : ℂ) (Real.exp b),
        (f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z)).re ^ 2) ≤
        ∫ p, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth O P A) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let B := Metric.closedBall (0 : ℂ) (Real.exp b)
  obtain ⟨c, hc, hweight⟩ :=
    complexFibreSmoothAreaDensity_closedDisk_pos_lower
      C σ hSmooth A j b hBj
  have hφ : ContinuousOn φ.symm B := φ.symm.continuousOn.mono hBj
  have hscalar : ContinuousOn
      (fun z : ℂ => (f.val (φ.symm z)).re) B :=
    (Complex.continuous_re.comp
      (complexFibreSmoothScalar_continuous C σ hSmooth f)).comp_continuousOn hφ
  have hS : IntegrableOn
      (fun z : ℂ => (f.val (φ.symm z)).re ^ 2) B :=
    (hscalar.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hA : ContinuousOn (A.weight j) B :=
    (A.smooth j).continuousOn.mono hBj
  have hAS : IntegrableOn (fun z : ℂ =>
      A.weight j z * (f.val (φ.symm z)).re ^ 2) B :=
    (hA.mul (hscalar.pow 2)).integrableOn_compact (isCompact_closedBall _ _)
  have hlocal :
      c * (∫ z in B, (f.val (φ.symm z)).re ^ 2) ≤
        ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (hS.const_mul c) hAS (isCompact_closedBall _ _).measurableSet
      (fun z hz => mul_le_mul_of_nonneg_right
        (hweight z hz) (sq_nonneg _))
  have hglobal :
      (∫ p in φ.symm '' B, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth O P A)) ≤
        ∫ p, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth O P A) := by
    have hInt := complexFibreSmoothScalar_realSq_global_integrable
      C σ hSmooth P A f
    exact setIntegral_le_integral (s := φ.symm '' B) hInt
      (Filter.Eventually.of_forall (fun p => sq_nonneg ((f.val p).re)))
  refine ⟨c, hc, ?_⟩
  calc
    c * (∫ z in B, (f.val (φ.symm z)).re ^ 2) ≤
        ∫ z in B, A.weight j z * (f.val (φ.symm z)).re ^ 2 := hlocal
    _ = ∫ p in φ.symm '' B, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
      (complexFibreSmoothScalar_realSq_compactChart_integral
        C σ hSmooth P A f j B (isCompact_closedBall _ _) hBj).symm
    _ ≤ ∫ p, (f.val p).re ^ 2 ∂(complexFibreGlobalAreaMeasure C σ hSmooth O P A) := hglobal

end ArithCoh.Archimedean
end
