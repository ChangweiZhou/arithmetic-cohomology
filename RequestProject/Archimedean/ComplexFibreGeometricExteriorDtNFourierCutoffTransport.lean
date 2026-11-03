module

public import RequestProject.Archimedean.ComplexFibreSmoothNormalTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierTransport

set_option autoImplicit false

/-!
# The actual real Fourier Robin test does not depend on chart cutoff

This joins the ORIGINAL normal-germ cutoff lemma with the previous
harmonic-Wronskian Fourier transport. Consequently the transported
inner datum can be evaluated with the true INNER geometric chart
cutoff, not an artificially fixed outer extension.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricFourierCutoffTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The literal real cosine or sine Robin integral uses both the
boundary VALUE and the longitudinal NORMAL derivative. Both are
unchanged at the true inner circle when the outer compact chart
cutoff is modified. Hence the integral is exactly cutoff independent,
not merely asymptotically so. -/
theorem complexFibreScalarRealDiskField_fourierRobin_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    decayingModeRobinComponent
      (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)) L n a =
    decayingModeRobinComponent
      (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)) L n a := by
  let u := logPullback (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)
  let v := logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
  have hgerm (θ : ℝ) : u =ᶠ[𝓝 (a, θ)] v :=
    complexFibreScalarRealDiskField_logPullback_germ_cutoff_eq
      C σ hSmooth f hf j a b hab hAj hBj θ
  have hval (θ : ℝ) : u (a, θ) = v (a, θ) :=
    (hgerm θ).eq_of_nhds
  have hdx (θ : ℝ) : dx u (a, θ) = dx v (a, θ) := by
    unfold dx
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A (1, 0))
      ((hgerm θ).fderiv_eq (𝕜 := ℝ))
  have hIval :
      (∫ θ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) * (-(frequency n) * u (a, θ))) =
      (∫ θ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) * (-(frequency n) * v (a, θ))) := by
    apply intervalIntegral.integral_congr
    intro θ _
    rw [hval θ]
  have hInormal :
      (∫ θ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) * dx u (a, θ)) =
      (∫ θ in 0..(2 * Real.pi),
        L (fourier n (θ : Angle)) * dx v (a, θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    rw [hdx θ]
  change decayingModeRobinComponent u L n a =
    decayingModeRobinComponent v L n a
  unfold decayingModeRobinComponent
  rw [hIval, hInormal]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- True original-geometry Fourier Robin transport between distinct
physical circles, each with its own actual cutoff. The earlier
transport theorem used the OUTER cutoff at both circles; the normal
cutoff theorem now upgrades it to the intrinsic inner value. -/
theorem complexFibreRealHarmonicExterior_fourierRobin_intrinsic_transport
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j a)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    decayingModeRobinComponent
      (logPullback (complexFibreScalarRealDiskField C σ hSmooth
        (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j a hAj)) L n a =
    Real.exp (frequency n * (a - b)) *
      decayingModeRobinComponent
        (logPullback (complexFibreScalarRealDiskField C σ hSmooth
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)) L n b := by
  have hf := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth)).mp f.property
  calc
    _ = decayingModeRobinComponent
          (logPullback (complexFibreScalarRealDiskField C σ hSmooth
            (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj)) L n a :=
        complexFibreScalarRealDiskField_fourierRobin_cutoff_eq
          C σ hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
          hf.1 j a b hab hAj hBj L n
    _ = _ := complexFibreRealHarmonicExterior_fourierRobin_transport
      C σ hSmooth P A j a b hab hBj f L n

end ArithCoh.Archimedean
end
