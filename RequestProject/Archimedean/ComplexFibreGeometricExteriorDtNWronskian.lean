module

public import RequestProject.Archimedean.WentworthHarmonicCollarWronskian
public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic
public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace

set_option autoImplicit false

/-!
# Genuine compact-fibre exterior harmonic Wronskian
Two original globally smooth real harmonic exteriors inherit the
conserved Wronskian through actual coordinate/cutoff Laplacian locality.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricExteriorWronskianTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

theorem complexFibreRealHarmonicExterior_mixedWronskian_const
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f g : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a) :
    let u := complexFibreScalarRealDiskField C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
    let v := complexFibreScalarRealDiskField C σ hSmooth
      (g : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b -
      mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) b =
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) a -
      mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) a := by
  dsimp only
  let u := complexFibreScalarRealDiskField C σ hSmooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
  let v := complexFibreScalarRealDiskField C σ hSmooth
    (g : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
  have hf := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a (f : complexFibreSmoothScalarSubmodule C σ hSmooth)).mp
      f.property
  have hg := (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j a (g : complexFibreSmoothScalarSubmodule C σ hSmooth)).mp
      g.property
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
  have hv : ContDiff ℝ 2 v :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth
      (g : complexFibreSmoothScalarSubmodule C σ hSmooth) j b hBj
  have huH : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi),
      laplace (logPullback u) p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
      hf.1 j a b hab hBj hf.2
  have hvH : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi),
      laplace (logPullback v) p = 0 :=
    complexFibreSmoothScalar_exterior_logCollar_harmonic
      C σ hSmooth A (g : complexFibreSmoothScalarSubmodule C σ hSmooth)
      hg.1 j a b hab hBj hg.2
  exact periodic_harmonic_mixedWronskian_const
    (logPullback u) (logPullback v)
    (contDiff_logPullback hu) (contDiff_logPullback hv)
    (2 * Real.pi) (by positivity)
    (logPullback_periodic u) (logPullback_periodic v)
    a b 0 hab (by simpa only [zero_add] using huH)
    (by simpa only [zero_add] using hvH)

end ArithCoh.Archimedean
end
