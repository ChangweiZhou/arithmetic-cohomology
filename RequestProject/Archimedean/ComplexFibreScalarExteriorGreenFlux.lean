module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorGreenBulk
public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals

set_option autoImplicit false

/-! The genuine compact-cap Green identity and exterior normal sign. The input
is an original globally smooth real scalar harmonic on the actual exterior.
No boundary flux sign, Green identity, or operator positivity is supplied. -/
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
local instance scalarExteriorFluxTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance scalarExteriorFluxMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance scalarExteriorFluxBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Original exterior dbar energy is minus one quarter of the actual disk
outward boundary flux. Thus the opposite normal orientation is derived. -/
theorem complexFibreSmoothScalar_exterior_green_flux
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    (∫ p in ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b))ᶜ,
      (complexFibreScalarFormEnergyDensity C σ hSmooth A
        (complexFibreGlobalScalarDbar C σ hSmooth f)).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      -(1 / 4 : ℂ) * (normalFlux
        (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj))
          (2 * Real.pi) b : ℂ) := by
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  have hu : ContDiff ℝ 2 u := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hE : Continuous (energy u) :=
    ((contDiff_dx hu).continuous.pow 2).add ((contDiff_dy hu).continuous.pow 2)
  have hL : Continuous (laplace u) := by
    exact (((contDiff_dx hu).continuous_fderiv (by norm_num)).clm_apply continuous_const).add
      (((contDiff_dy hu).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hEI : IntegrableOn (energy u) (roundDisk b) :=
    hE.continuousOn.integrableOn_compact (isCompact_roundDisk b)
  have hLI : IntegrableOn (fun p => u p * laplace u p) (roundDisk b) :=
    (hu.continuous.mul hL).continuousOn.integrableOn_compact (isCompact_roundDisk b)
  have hflux : (∫ p in roundDisk b, energy u p) +
      (∫ p in roundDisk b, u p * laplace u p) =
        normalFlux (logPullback u) (2 * Real.pi) b := by
    rw [← integral_add hEI hLI]
    exact roundDisk_green hu b
  rw [complexFibreSmoothScalar_exterior_green_bulk C σ hSmooth P A f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj hzero,
    complexFibreScalarRealDisk_bulk_integral C σ hSmooth f hf j b hBj,
    complexFibreScalarRealDisk_energy_integral C σ hSmooth f hf j b hBj]
  change -(1 / 4 : ℂ) * ((∫ p in roundDisk b, u p * laplace u p : ℝ) : ℂ) -
    (((∫ p in roundDisk b, energy u p) / 4 : ℝ) : ℂ) =
      -(1 / 4 : ℂ) * (normalFlux (logPullback u) (2 * Real.pi) b : ℂ)
  rw [← hflux]
  push_cast
  ring

include P

/-- The sign needed by Wentworth's compact exterior argument follows from
actual global nonnegative energy and the proved cap Green equality. -/
theorem complexFibreSmoothScalar_exterior_normalFlux_nonpos
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    normalFlux (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj))
      (2 * Real.pi) b ≤ 0 := by
  have hn := complexFibreScalarFormEnergyDensity_exterior_nonneg C σ hSmooth P A
    (complexFibreGlobalScalarDbar C σ hSmooth f) j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj
  rw [← complexFibreScalarFormEnergyDensity_exterior_integral C σ hSmooth P A _ j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj,
    complexFibreSmoothScalar_exterior_green_flux C σ hSmooth P A f hf j b hBj hzero] at hn
  norm_num [Complex.mul_re] at hn
  linarith

end ArithCoh.Archimedean
end
