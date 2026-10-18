module

public import RequestProject.Archimedean.WentworthGrowingFourierTransport
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic
public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace

set_option autoImplicit false

/-!
# Second independent Fourier transport on the original compact complex fibre

The original genuine smooth real harmonic exterior, not a coefficient
ODE model, is restricted to an actual geometric coordinate collar.
The previously proved chart Laplacian identity makes it harmonic in
the literal periodic logarithmic strip. The growing test's Wronskian
then transports -∂t+|D| in every real cosine/sine Fourier direction.
Together with the old -∂t-|D| transport, this provides both linearly
independent solutions needed to eliminate the outer normal derivative.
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
local instance geometricGrowingFourierTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- ACTUAL growing signed-mode Fourier transport for an ORIGINAL
smooth real harmonic exterior on the compact complex fibre. -/
theorem complexFibreRealHarmonicExterior_growingFourierRobin_transport
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    let u := logPullback (complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)
    growingModeRobinComponent u L n a =
      Real.exp (frequency n * (b - a)) *
        growingModeRobinComponent u L n b := by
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
  exact growingModeRobinComponent_transport
    u hu hper a b hab hharm L n

end ArithCoh.Archimedean
end
