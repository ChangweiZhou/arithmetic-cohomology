module

public import RequestProject.Archimedean.WentworthDecayingFourierTransport
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic
public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace

set_option autoImplicit false

/-! Specialize the true decaying two-sided Fourier Robin transport to
the original smooth REAL harmonic exterior on the compact complex fibre. -/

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
local instance geometricFourierTransportTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

theorem complexFibreRealHarmonicExterior_fourierRobin_transport
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    let u := logPullback (complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)
    decayingModeRobinComponent u L n a =
      Real.exp (frequency n * (a - b)) *
        decayingModeRobinComponent u L n b := by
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
  have hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi),
      laplace u p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A f₀ hf.1 j a b hab hBj hf.2
  exact decayingModeRobinComponent_transport
    u hu hper a b hab hharm L n

theorem complexFibreRealHarmonicExterior_fourierRobin_abs_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    let u := logPullback (complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)
    |decayingModeRobinComponent u L n a| ≤
      |decayingModeRobinComponent u L n b| := by
  dsimp only
  have ht := complexFibreRealHarmonicExterior_fourierRobin_transport
    C σ hSmooth P A j a b hab hBj f L n
  have he : Real.exp (frequency n * (a - b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (frequency_nonneg n)
        (sub_nonpos.mpr hab))
  calc
    _ = Real.exp (frequency n * (a - b)) *
          |decayingModeRobinComponent
            (logPullback (complexFibreScalarRealDiskField C σ hSmooth
              (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj))
            L n b| := by
      rw [ht, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = _ := one_mul _

end ArithCoh.Archimedean
end
