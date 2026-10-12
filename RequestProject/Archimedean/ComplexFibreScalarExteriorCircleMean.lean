module

public import RequestProject.Archimedean.WentworthDiskMeanConservation
public import RequestProject.Archimedean.ComplexFibreScalarExteriorNormalZero
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic

set_option autoImplicit false

/-! The actual compact exterior preserves the constant Fourier mode between
two geometric circles, with normal zero mode derived from the original
constant-one Green test. This is the smooth geometric step of Lemma 3.4. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarExteriorCircleMeanTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
include P A

/-- Genuine smooth compact-cap continuation preserves its zero Fourier
coefficient. No normal-mean condition is supplied as a premise. -/
theorem complexFibreSmoothScalar_exterior_circle_coeff_zero_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
    let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
    coeff (roundDiskTrace u hu b) 0 = coeff (roundDiskTrace u hu a) 0 := by
  have hout : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0 := by
    intro p hp
    apply hzero p
    rintro ⟨z, hz, he⟩
    exact hp ⟨z, Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr hab)
      (Metric.ball_subset_closedBall hz), he⟩
  exact roundDiskTrace_coeff_zero_eq_of_harmonic_annulus _
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) a b hab
    (complexFibreSmoothScalar_exterior_logCollar_harmonic C σ hSmooth A f hf j a b hab hBj hzero)
    (complexFibreSmoothScalar_exterior_cartesian_laplacian_integral_zero
      C σ hSmooth P A f hf j b hBj hout)

end ArithCoh.Archimedean
end
