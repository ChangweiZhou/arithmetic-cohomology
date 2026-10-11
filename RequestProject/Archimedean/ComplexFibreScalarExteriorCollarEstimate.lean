module

public import RequestProject.Archimedean.ComplexFibreScalarExteriorCollarHarmonic
public import RequestProject.Archimedean.ComplexFibreScalarExteriorGreenFlux
public import RequestProject.Archimedean.WentworthCollarL2Estimate
public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen

set_option autoImplicit false

/-! Wentworth's collar mass estimate with the exterior sign derived from
actual compact-cap Green geometry rather than assumed as boundary data. -/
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
local instance scalarExteriorCollarEstimateTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
include P A

/-- Actual harmonic continuation on a compact exterior contracts the circle
L² norm from the inner radius exp(a) to the outer radius exp(b). Both traces
are genuine restrictions of the same constructed field, in dtheta/(2*pi).
The original global scalar is harmonic off the inner open coordinate disk;
there is no assumed exterior operator, Green sign or normal compatibility. -/
theorem complexFibreSmoothScalar_exterior_circle_norm_outer_le_inner
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
    let hu := complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
    ‖roundDiskTrace u hu b‖ ≤ ‖roundDiskTrace u hu a‖ := by
  have hout : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.closedBall (0 : ℂ) (Real.exp b) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0 := by
    intro p hp
    apply hzero p
    rintro ⟨z, hz, he⟩
    exact hp ⟨z, Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr hab)
      (Metric.ball_subset_closedBall hz), he⟩
  exact boundaryTrace_norm_outer_le_inner _
    (contDiff_logPullback (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj))
    (logPullback_periodic _) a b hab
    (complexFibreSmoothScalar_exterior_logCollar_harmonic C σ hSmooth A f hf j a b hab hBj hzero)
    (complexFibreSmoothScalar_exterior_normalFlux_nonpos C σ hSmooth P A f hf j b hBj hout)

end ArithCoh.Archimedean
end
