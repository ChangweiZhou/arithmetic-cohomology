module

public import RequestProject.Archimedean.WentworthTwoCircleRobinAlgebra
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorGrowingFourierTransport
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierTransport

set_option autoImplicit false

/-!
# Original compact-surface harmonic exterior: eliminate the outer normal

The two geometrically constructed REAL Fourier Wronskians, one growing
and one decaying, together express the original inner Robin remainder
in terms of the value traces at two physical geometric circles.
Unlike the previous norm estimate, the RHS contains NO outer
normal derivative, and therefore can use the existing original
exterior L² value contraction after the pointwise sinh estimate.
-/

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
local instance geometricTwoCircleRobinTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- This is the original geometric smooth harmonic exterior,
not an abstract coefficient ODE: its cosine/sine tested Robin
remainder is reconstructed exactly from REAL boundary values
at the inner and outer circles. -/
theorem complexFibreRealHarmonicExterior_twoCircleRobin_mul_sinh
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    let u := logPullback (complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)
    Real.sinh (frequency n * (b - a)) *
      decayingModeRobinComponent u L n a =
      frequency n *
        (Real.exp (-(frequency n * (b - a))) *
          harmonicModeValueComponent u L n a -
          harmonicModeValueComponent u L n b) := by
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
      C σ hSmooth A f₀ hf.1 j a b hab hBj hf.2
  exact decayingModeRobinComponent_twoCircle_mul_sinh
    u hu hper a b hab hharm L n

/-- The original compact Riemann surface has an exact, frequency-
UNIFORM smoothing estimate on every positive-width harmonic collar.
For signed nonzero n, the inner Robin Fourier TEST is controlled by
its two original boundary VALUE tests; no outer normal is used. -/
theorem complexFibreRealHarmonicExterior_twoCircleRobin_abs_le_twoValues
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (hn : n ≠ 0) :
    let u := logPullback (complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)
    |decayingModeRobinComponent u L n a| ≤
      (|harmonicModeValueComponent u L n a| +
        |harmonicModeValueComponent u L n b|) / (b - a) := by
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
  exact decayingModeRobinComponent_abs_le_twoValues
    u hu hper a b hab hharm L n hn

end ArithCoh.Archimedean
end
