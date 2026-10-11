module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarEstimate

set_option autoImplicit false

/-! Literal angular mass of an original geometric scalar and its exact
probability-Haar relation to the constructed circle L² trace. -/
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
local instance scalarCircleMassTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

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

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
include P A

/-- Actual angular mass contracts on the original geometric circles. -/
theorem complexFibreSmoothScalar_exterior_circleMass_outer_le_inner
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    complexFibreScalarCircleMass C σ hSmooth f.val j b ≤
      complexFibreScalarCircleMass C σ hSmooth f.val j a := by
  have hn := complexFibreSmoothScalar_exterior_circle_norm_outer_le_inner
    C σ hSmooth P A f hf j a b hab hBj hzero
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hsq : ‖roundDiskTrace u hu b‖ ^ 2 ≤ ‖roundDiskTrace u hu a‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  rw [complexFibreScalarRealDiskTrace_norm_sq C σ hSmooth f hf j b b le_rfl hBj,
    complexFibreScalarRealDiskTrace_norm_sq C σ hSmooth f hf j b a hab hBj] at hsq
  exact le_of_mul_le_mul_left hsq (by positivity : 0 < (2 * Real.pi)⁻¹)

end ArithCoh.Archimedean
end
