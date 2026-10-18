module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarEstimate
public import RequestProject.Archimedean.ComplexFibreScalarRealDiskPointwise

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
