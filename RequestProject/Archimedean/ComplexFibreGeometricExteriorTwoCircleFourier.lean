module

public import RequestProject.Archimedean.WentworthTwoCircleFourierCoefficient
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorTwoCircleValues
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic

set_option autoImplicit false

/-!
# True signed complex Haar Fourier two-circle bound on the compact surface

Both endpoints are ORIGINAL real harmonic exterior circle values.
The smooth Cartesian field is the compact surface's ORIGINAL chart
extension, and the harmonic PDE input is the earlier geometric
coordinate Laplacian theorem. The resulting norm estimate on
EVERY NONZERO signed frequency depends only on two geometric
boundary VALUES; it removes the outer normal completely.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricTwoCircleFourierTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- ORIGINAL compact-fibre harmonic exterior: the signed complex
Haar coefficient of its inner Robin remainder is controlled by
boundary-value coefficients on two original physical circles.
There is no assumption on any normal at the outer circle. -/
theorem complexFibreRealHarmonicExterior_twoCircleFourier_coeff_bound
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (n : ℤ) (hn : n ≠ 0) :
    let u₀ := complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
    let u := logPullback u₀
    let hu := contDiff_logPullback (complexFibreScalarRealDiskField_smooth
      C σ hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)
    let hp := logPullback_periodic u₀
    ‖coeff (collarRobinRemainder u hu hp a) n‖ ≤
      (‖coeff (boundaryTrace u hu hp a) n‖ +
       ‖coeff (boundaryTrace u hu hp b) n‖) / (b - a) := by
  dsimp only
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let u₀ := complexFibreScalarRealDiskField C σ hSmooth f₀ j b hBj
  let u := logPullback u₀
  have hf := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a f₀).mp f.property
  have hu₀ : ContDiff ℝ 2 u₀ :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f₀ j b hBj
  have hu : ContDiff ℝ 2 u := contDiff_logPullback hu₀
  have hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
      (2 * Real.pi) := logPullback_periodic u₀
  have hharm : ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi),
      laplace u p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A f₀ hf.1 j a b hab.le hBj hf.2
  exact collarRobinRemainder_coeff_norm_le_twoBoundaryValues
    u hu hper a b hab hharm n hn

end ArithCoh.Archimedean
end
