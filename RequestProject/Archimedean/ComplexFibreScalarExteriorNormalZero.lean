module

public import RequestProject.Archimedean.WentworthDiskNormalZeroMode
public import RequestProject.Archimedean.ComplexFibreScalarExteriorLaplacianIntegral
public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals

set_option autoImplicit false

/-! The genuine compact exterior normal has zero Fourier mean. The argument
uses the original constant-one global Green test, actual compact coordinate
area localization, and the literal disk divergence identity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarExteriorNormalZeroTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
include P

/-- The actual Cartesian extension has zero disk Laplacian integral because
the original scalar is harmonic on the complementary compact cap. -/
theorem complexFibreSmoothScalar_exterior_cartesian_laplacian_integral_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    (∫ p in roundDisk b, laplace (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) p) = 0 := by
  have h := complexFibreSmoothScalar_exterior_laplacian_integral_zero C σ hSmooth P A f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj hzero
  rw [integral_complex_closedDisk] at h
  have he : (∫ p in roundDisk b,
      localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center)
        (complexCoordinate p)) =
      ∫ p in roundDisk b,
        (laplace (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) p : ℂ) := by
    apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
    intro p hp
    have hpB : complexCoordinate p ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
      simpa only [roundDisk_eq_complex_preimage, mem_preimage] using hp
    exact complexFibreScalarRealChartExtension_laplacian C σ hSmooth f hf j
      (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj p hpB
  rw [he, integral_complex_ofReal] at h
  exact Complex.ofReal_eq_zero.mp h

/-- The actual radius-scaled exterior normal trace has zero constant Fourier
coefficient. This is a geometric conservation theorem, not supplied zero-mode
compatibility for an abstract operator. -/
theorem complexFibreSmoothScalar_exterior_normal_mean_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    coeff ((Real.exp b : ℂ) •
      (-roundDiskNormalTrace (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
        (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b)) 0 = 0 := by
  have h := roundDiskNormalTrace_mean_zero_of_integral_laplace_zero
    (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b
    (complexFibreSmoothScalar_exterior_cartesian_laplacian_integral_zero
      C σ hSmooth P A f hf j b hBj hzero)
  have hn (v : H) (n : ℤ) : coeff (-v) n = -coeff v n := by simp [coeff]
  simp only [coeff_smul, hn, h, neg_zero, mul_zero]

end ArithCoh.Archimedean
end
