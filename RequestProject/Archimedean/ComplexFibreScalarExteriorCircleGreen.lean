module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorGreenFlux
public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen

set_option autoImplicit false

/-! The actual compact-cap Green identity in Wentworth's probability-Haar
circle L² space, retaining the radius, arclength and exterior normal sign. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarExteriorCircleTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance scalarExteriorCircleMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance scalarExteriorCircleBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Four times actual exterior dbar energy is the arclength-normalized
pairing of the genuine boundary value and genuine exterior outward normal. -/
theorem complexFibreSmoothScalar_exterior_circle_green
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
    let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
    (2 * Real.pi * Real.exp b) *
      (inner ℂ (roundDiskTrace u hu b) (-roundDiskNormalTrace u hu b)).re =
      4 * (∫ p in ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
        Metric.closedBall (0 : ℂ) (Real.exp b))ᶜ,
        (complexFibreScalarFormEnergyDensity C σ hSmooth A
          (complexFibreGlobalScalarDbar C σ hSmooth f)).val p
        ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A).re := by
  dsimp only
  rw [complexFibreSmoothScalar_exterior_green_flux C σ hSmooth P A f hf j b hBj hzero,
    inner_neg_right, Complex.neg_re, mul_neg, roundDiskNormalTrace_pairing]
  norm_num [Complex.mul_re]
  <;> ring

include P

/-- The radius-scaled actual exterior normal has nonnegative circle pairing,
derived from original compact-cap geometry. -/
theorem complexFibreSmoothScalar_exterior_circle_nonneg
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
    let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
    0 ≤ (inner ℂ (roundDiskTrace u hu b)
      ((Real.exp b : ℂ) • (-roundDiskNormalTrace u hu b))).re := by
  dsimp only
  have hn := complexFibreSmoothScalar_exterior_normalFlux_nonpos C σ hSmooth P A f hf j b hBj hzero
  have hp := roundDiskNormalTrace_pairing
    (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b
  rw [inner_smul_right, inner_neg_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re]
  have hc : 0 < 2 * Real.pi * Real.exp b := by positivity
  have hx := nonpos_of_mul_nonpos_right (hp.trans_le hn) hc
  exact mul_nonneg (Real.exp_pos b).le (neg_nonneg.mpr hx)

end ArithCoh.Archimedean
end
