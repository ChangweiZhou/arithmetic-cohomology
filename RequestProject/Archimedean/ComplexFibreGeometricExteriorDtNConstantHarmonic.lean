module

public import RequestProject.Archimedean.ComplexFibreScalarHolomorphicConstants
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealLaplacian
public import RequestProject.Archimedean.ComplexFibreRealHarmonicExteriorSpace
public import RequestProject.Archimedean.WentworthDiskNormalZeroMode

set_option autoImplicit false

/-!
# The genuine constant harmonic exterior and its actual circle trace

This proves two facts about the original compact complex-fibre geometry,
not an abstract Fourier boundary model. The globally smooth constant
scalar is annihilated by the original chart-defined positive Laplacian,
and its genuine probability-Haar circle trace is Fourier mode zero.
The latter is derived from the original compact-chart disk-field
restriction, not from an assumed DtN action on constants.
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
local instance geometricConstantTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Original smooth constants are genuinely harmonic for the
original smooth positive scalar Laplacian, by the literal
coordinate Hessian formula in every original frame chart. -/
theorem complexFibreSmoothScalarConstant_laplacian_zero
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) (c : ℂ) :
    complexFibreSmoothScalarLaplacian C σ hSmooth A
      (complexFibreSmoothScalarConstant C σ hSmooth c) = 0 := by
  apply complexFibreSmoothScalar_ext_in_frame_charts C σ hSmooth
  intro i z hz
  have h := complexFibreSmoothScalarLaplacian_in_chart
    C σ hSmooth A (complexFibreSmoothScalarConstant C σ hSmooth c) i z hz
  have hc : localEuclideanLaplacian (fun _ : ℂ => c) z = 0 := by
    simp [localEuclideanLaplacian]
  change complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarLaplacian C σ hSmooth A
        (complexFibreSmoothScalarConstant C σ hSmooth c)).val i.center z =
        -(4 * (A.weight i z : ℂ))⁻¹ *
          localEuclideanLaplacian (fun _ : ℂ => c) z at h
  change complexFibreScalarInChart C σ hSmooth
      (complexFibreSmoothScalarLaplacian C σ hSmooth A
        (complexFibreSmoothScalarConstant C σ hSmooth c)).val i.center z = 0
  simpa only [hc, mul_zero] using h

/-- The genuine original constant-one scalar belongs to the actual
REAL smooth harmonic exterior space at every inner cutoff. -/
theorem complexFibreSmoothScalarConstant_one_mem_harmonicExterior
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O) (r : ℝ) :
    complexFibreSmoothScalarRealPart C σ hSmooth
      (complexFibreSmoothScalarConstant C σ hSmooth (1 : ℂ)) ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r := by
  let f := complexFibreSmoothScalarConstant C σ hSmooth (1 : ℂ)
  have hf : ∀ p, (f.val p).im = 0 := by
    intro p
    change (1 : ℂ).im = 0
    norm_num
  rw [complexFibreSmoothScalarRealPart_eq_self C σ hSmooth f hf]
  refine (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j r f).2 ⟨hf, ?_⟩
  intro p hp
  rw [complexFibreSmoothScalarConstant_laplacian_zero
    C σ hSmooth A (1 : ℂ)]
  rfl

/-- The actual original radius-b geometric Haar-L² real trace of the
global constant-one scalar equals the physical Fourier zero mode.
This is not an abstract assignment of constant boundary data. -/
theorem complexFibreSmoothScalarConstant_one_realCircleTrace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj
      (complexFibreSmoothScalarConstant C σ hSmooth (1 : ℂ)) = mode 0 := by
  let f := complexFibreSmoothScalarConstant C σ hSmooth (1 : ℂ)
  have hf : ∀ p, (f.val p).im = 0 := by
    intro p
    change (1 : ℂ).im = 0
    norm_num
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hval (θ : ℝ) :
      logPullback u (b, θ) =
        logPullback (fun _ : Plane => (1 : ℝ)) (b, θ) := by
    have hc := complexFibreScalarRealDiskField_circle_value
      C σ hSmooth f hf j b b le_rfl hBj θ
    change logPullback u (b, θ) = (1 : ℝ) at hc
    exact hc
  calc
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f =
        roundDiskTrace u hu b :=
      complexFibreRealSmoothTrace_eq_roundDisk
        C σ hSmooth f hf j b hBj
    _ = roundDiskTrace (fun _ : Plane => (1 : ℝ)) contDiff_const b :=
      roundDiskTrace_congr_circle_values
        u (fun _ : Plane => (1 : ℝ)) hu contDiff_const b hval
    _ = mode 0 := roundDiskTrace_one_eq_mode_zero b

end ArithCoh.Archimedean
end
