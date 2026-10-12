module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarCircleTraceEnergyBound

set_option autoImplicit false

/-!
# Strong continuity of the original smooth circle trace from below

The actual real trace of any original smooth scalar is controlled by the
exact O(sqrt(b-a)) bound proved from the global Dolbeault energy.
This is an assertion in the genuine probability-Haar circle Hilbert
space, not merely pointwise continuity of the underlying smooth field.

Full Sobolev trace density for completed global graph minimizers
requires an independent graph-closure/trace locality step.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance scalarCircleTraceContinuityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A literal zero inner *geometric* circle trace yields an anchored
outer trace bound in the correct complex probability-Haar L² norm.
No arbitrary completed minimizer or supplied boundary operator is used. -/
theorem complexFibreSmoothScalar_realPart_outerTrace_sq_le_of_inner_zero
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a b : ℝ)
    (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (hzero : complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
      (complexFibreSmoothScalarRealPart C σ hSmooth f) = 0) :
    ‖complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b
      (complexFibreSmoothScalarRealPart C σ hSmooth f)‖ ^ 2 ≤
        (2 * Real.pi)⁻¹ * ((b - a) *
          (4 * complexFibreScalarDbarEnergy C σ hSmooth P f)) := by
  simpa only [hzero, sub_zero] using
    complexFibreSmoothScalar_realPart_circleTrace_difference_energy_le
      C σ hSmooth P A f j a b hab hBj

/-- Strong Haar-L² convergence of the actual original real circle traces
towards the target circle, from smaller concentric radii. The analytic
control is the previously proved global Dolbeault energy estimate. -/
theorem complexFibreSmoothScalar_realPart_circleTrace_tendsto_outer
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    Tendsto
      (fun a : ℝ => complexFibreScalarCircleTraceLinearMap
        C σ hSmooth j b hBj a
          (complexFibreSmoothScalarRealPart C σ hSmooth f))
      (𝓝[<] b)
      (𝓝 (complexFibreScalarCircleTraceLinearMap
        C σ hSmooth j b hBj b
          (complexFibreSmoothScalarRealPart C σ hSmooth f))) := by
  let x : ℝ → WentworthCircle.H := fun a =>
    complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
      (complexFibreSmoothScalarRealPart C σ hSmooth f)
  let y : WentworthCircle.H :=
    complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b
      (complexFibreSmoothScalarRealPart C σ hSmooth f)
  let B : ℝ → ℝ := fun a =>
    (2 * Real.pi)⁻¹ * ((b - a) *
      (4 * complexFibreScalarDbarEnergy C σ hSmooth P f))
  have hBcont : Continuous B := by
    dsimp only [B]
    fun_prop
  have hBzero : Tendsto B (𝓝[<] b) (𝓝 0) := by
    have ht := hBcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa only [B, sub_self, zero_mul, mul_zero] using ht
  have hBound : ∀ᶠ a : ℝ in 𝓝[<] b,
      ‖x a - y‖ ^ 2 ≤ B a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h := complexFibreSmoothScalar_realPart_circleTrace_difference_energy_le
      C σ hSmooth P A f j a b ha hBj
    simpa only [x, y, B, norm_sub_rev] using h
  have hSq : Tendsto (fun a : ℝ => ‖x a - y‖ ^ 2)
      (𝓝[<] b) (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall (fun a => sq_nonneg ‖x a - y‖))
      hBound hBzero
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun a : ℝ => Real.sqrt (‖x a - y‖ ^ 2))
    (𝓝[<] b) (𝓝 (Real.sqrt 0)) at hRoot
  have hNorm : Tendsto (fun a : ℝ => ‖x a - y‖)
      (𝓝[<] b) (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
  change Tendsto x (𝓝[<] b) (𝓝 y)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm

end ArithCoh.Archimedean
end
