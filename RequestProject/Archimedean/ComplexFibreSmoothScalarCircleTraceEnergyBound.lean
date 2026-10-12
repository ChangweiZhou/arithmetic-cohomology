module

public import RequestProject.Archimedean.WentworthLogPolarAnnulusTraceEnergy
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealDiskEnergyBound
public import RequestProject.Archimedean.ComplexFibreScalarCircleTraceLinear

set_option autoImplicit false

/-!
# Original smooth circle-trace estimate from the actual global dbar energy

The source is the original globally smooth scalar on the compact complex
fibre. Real projection is the already constructed genuine smooth map.
The boundary values are the existing real circle-trace linear maps, and
the right-hand side is the existing global smooth Dolbeault energy.

This closes the *smooth* normalization-and-area-comparison substep of
Wentworth's collar trace estimate. It does not extend traces to arbitrary
completed graph elements and does not prove trace-range density.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance scalarCircleEnergyBoundTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


/-- The Euclidean annulus is contained in its outer closed round disk,
using the literal Cartesian radial norm; no open-chart condition needed. -/
theorem roundAnnulus_subset_roundDisk (a b : ℝ) :
    roundAnnulus a b ⊆ roundDisk b := by
  intro z hz
  exact hz.2

/-- For any actual original C² Cartesian disk field, the annular real
Dirichlet energy is no greater than the enclosing round disk energy. -/
theorem smooth_roundAnnulus_energy_le_roundDisk
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (a b : ℝ) :
    (∫ z in roundAnnulus a b, energy u z) ≤
      ∫ z in roundDisk b, energy u z := by
  have hint : IntegrableOn (energy u) (roundDisk b) :=
    (continuous_energy hu).continuousOn.integrableOn_compact
      (isCompact_roundDisk b)
  exact setIntegral_mono_set hint
    (ae_of_all _ (fun z => energy_nonneg u z))
    (ae_of_all _ (fun z hz => roundAnnulus_subset_roundDisk a b hz))

/-- The real part of an original smooth complex scalar has a radial
circle-trace difference bounded by four times its original global
Dolbeault energy. The circle L² measure is dθ/(2π), and a,b are
logarithmic radii. This is a concrete geometric producer, not a
supplied abstract H¹ trace or DtN operator. -/
theorem complexFibreSmoothScalar_realPart_circleTrace_difference_energy_le
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a b : ℝ)
    (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ‖complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b
        (complexFibreSmoothScalarRealPart C σ hSmooth f) -
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
        (complexFibreSmoothScalarRealPart C σ hSmooth f)‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((b - a) *
          (4 * complexFibreScalarDbarEnergy C σ hSmooth P f)) := by
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  have hAnnulus := roundDiskTrace_sub_norm_sq_le_annulusEnergy u hu a b hab
  have hMono := smooth_roundAnnulus_energy_le_roundDisk u hu a b
  have hDisk := complexFibreSmoothScalar_realPart_roundDisk_energy_le
    C σ hSmooth P A f j b hBj
  have hBound :
      (∫ z in roundAnnulus a b, energy u z) ≤
        4 * complexFibreScalarDbarEnergy C σ hSmooth P f :=
    hMono.trans hDisk
  have hRight :
      (2 * Real.pi)⁻¹ * ((b - a) *
        (∫ z in roundAnnulus a b, energy u z)) ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (4 * complexFibreScalarDbarEnergy C σ hSmooth P f)) := by
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hBound (sub_nonneg.mpr hab.le)
  change ‖roundDiskTrace u hu b - roundDiskTrace u hu a‖ ^ 2 ≤ _
  exact hAnnulus.trans hRight

end ArithCoh.Archimedean
end
