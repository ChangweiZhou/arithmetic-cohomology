module

public import RequestProject.Archimedean.ComplexFibreScalarCompactChartExtension
public import RequestProject.Archimedean.WentworthComplexDiskIntegral
public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen
public import RequestProject.Archimedean.WentworthCollarL2Estimate

/-! Exact original real chart/disk fields and literal probability-Haar circle mass. -/
set_option autoImplicit false

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realDiskPointwiseTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The real part of the constructed compact coordinate extension. -/
def complexFibreScalarRealChartExtension
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) : ℂ → ℝ :=
  Complex.reCLM ∘ complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj

theorem complexFibreScalarRealChartExtension_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ContDiff ℝ ∞ (complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj) :=
  Complex.reCLM.contDiff.comp
    (complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj).contDiff

/-- The real-valued premise is on the original geometric scalar itself. -/
theorem complexFibreScalarRealChartExtension_germ
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (fun z => (complexFibreScalarRealChartExtension C σ hSmooth f j B hB hBj z : ℂ))
      =ᶠ[𝓝ˢ B] complexFibreScalarInChart C σ hSmooth f.val j.center := by
  filter_upwards [complexFibreScalarCompactChartExtension_germ C σ hSmooth f j B hB hBj]
    with z hz
  change ((complexFibreScalarCompactChartExtension C σ hSmooth f j B hB hBj z).re : ℂ) = _
  rw [hz]
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, complexFibreScalarInChart, Function.comp_apply, hf]

/-- The actual Cartesian field is constructed from the original scalar,
original chart and a proved compact cutoff; it is not supplied as boundary data. -/
def complexFibreScalarRealDiskField
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) : Plane → ℝ :=
  complexFibreScalarRealChartExtension C σ hSmooth f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj ∘ complexCoordinate

theorem complexFibreScalarRealDiskField_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ContDiff ℝ 2 (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) :=
  (contDiff_infty.mp (complexFibreScalarRealChartExtension_smooth C σ hSmooth f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj) 2).comp_continuousLinearMap

/-- The actual angular squared mass, evaluated on the original curve. -/
def complexFibreScalarCircleMass (f : ComplexRationalPoint C σ → ℂ)
    (j : ComplexFibreLineFrameChartIndex C σ O) (t : ℝ) : ℝ :=
  ∫ θ in 0..(2 * Real.pi),
    (f ((complexFibreLineFrameChart C σ hSmooth O j).symm
      (complexCoordinate (logPolar (t, θ))))).re ^ 2

/-- Literal values on every inner circle agree with the original scalar. -/
theorem complexFibreScalarRealDiskField_circle_value
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b t : ℝ) (ht : t ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) (θ : ℝ) :
    logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) (t, θ) =
      (f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm
        (complexCoordinate (logPolar (t, θ))))).re := by
  have hr : ‖complexCoordinate (logPolar (t, θ))‖ = Real.exp t := by
    rw [norm_complexCoordinate, roundRadius, logPolar_radius_sq, two_mul, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hz : complexCoordinate (logPolar (t, θ)) ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hr] using Real.exp_le_exp.mpr ht
  have he := (complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj).self_of_nhdsSet hz
  simpa only [Complex.ofReal_re] using congrArg Complex.re he

/-- Exact probability-Haar normalization of the original geometric mass. -/
theorem complexFibreScalarRealDiskTrace_norm_sq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (b t : ℝ) (ht : t ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖roundDiskTrace (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) t‖ ^ 2 =
      (2 * Real.pi)⁻¹ * complexFibreScalarCircleMass C σ hSmooth f.val j t := by
  rw [roundDiskTrace, boundaryTrace_norm_sq]
  congr 1
  unfold boundaryMass complexFibreScalarCircleMass
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [complexFibreScalarRealDiskField_circle_value C σ hSmooth f hf j b t ht hBj θ]
  ring

end ArithCoh.Archimedean
end
