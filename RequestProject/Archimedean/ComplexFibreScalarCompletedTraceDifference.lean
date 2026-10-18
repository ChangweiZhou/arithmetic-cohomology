module

public import RequestProject.Archimedean.ComplexFibreSmoothRealTraceDifference
public import Mathlib.Analysis.Normed.Operator.Extend

set_option autoImplicit false

/-!
# Completed genuine two-radius circle trace differences

The original real-linear smooth trace-difference map is bounded by the
actual scalar Dolbeault graph norm and the original smooth graph is dense.
Extension by norm therefore supplies a unique continuous REAL-linear
operator on the genuine completed scalar graph, not a model Hilbert space.

Only differences of traces are constructed here. An individual trace at
one fixed circle still needs the local L² anchor; the extension does not
silently assert all-boundary solvability or boundary-trace density.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance completedRealTraceDifferenceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "S" => complexFibreScalarClosedGraph C σ hSmooth P A
local instance completedScalarGraphNormedSpace : NormedSpace ℂ S :=
  Submodule.normedSpace S

/-- The closed scalar graph inherits completeness from its original
Hilbert-product carrier and the proved closedness of the scalar graph. -/
local instance completedScalarGraphCompleteSpace : CompleteSpace S :=
  (complexFibreScalarClosedGraph_isClosed C σ hSmooth P A).completeSpace_coe

/-- The actual original smooth scalar graph, viewed as a real-linear dense
map. The same graph map is complex-linear before scalar restriction. -/
def complexFibreScalarSmoothRealGraphCore :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ] S :=
  (complexFibreScalarSmoothGraphCore C σ hSmooth P A).restrictScalars ℝ

theorem complexFibreScalarSmoothRealGraphCore_denseRange :
    DenseRange (complexFibreScalarSmoothRealGraphCore C σ hSmooth P A) :=
  complexFibreScalarSmoothGraphCore_denseRange C σ hSmooth P A

/-- Canonical bounded REAL-linear extension of the difference between
the genuine two original geometric circle traces to every point of
the completed scalar Dolbeault graph. This is not a supplied DtN map. -/
def complexFibreScalarCompletedRealCircleTraceDifference
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (a : ℝ) : S →L[ℝ] WentworthCircle.H :=
  (complexFibreSmoothScalarRealCircleTraceDifference
    C σ hSmooth j b hBj a).extendOfNorm
      (complexFibreScalarSmoothRealGraphCore C σ hSmooth P A)

/-- Agreement on every genuine original smooth scalar. The extension is
forced by the dense actual smooth graph and the previously proved
sharp bound for the true two-circle trace difference. -/
theorem complexFibreScalarCompletedRealCircleTraceDifference_ofSmooth
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarCompletedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a
        (complexFibreScalarSmoothGraphCore C σ hSmooth P A f) =
      complexFibreSmoothScalarRealCircleTraceDifference
        C σ hSmooth j b hBj a f := by
  exact LinearMap.extendOfNorm_eq
    (complexFibreScalarSmoothRealGraphCore_denseRange C σ hSmooth P A)
    ⟨complexFibreRealCircleTraceDifferenceConstant a b,
      complexFibreSmoothScalarRealCircleTraceDifference_norm_le_graph
        C σ hSmooth P A j a b hab hBj⟩ f

/-- The exact graph-norm trace-difference bound persists for every
completed input, with the same O(sqrt(b-a)) constant. -/
theorem complexFibreScalarCompletedRealCircleTraceDifference_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : S) :
    ‖complexFibreScalarCompletedRealCircleTraceDifference
       C σ hSmooth P A j b hBj a g‖ ≤
        complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖ := by
  exact LinearMap.norm_extendOfNorm_apply_le
    (complexFibreScalarSmoothRealGraphCore_denseRange C σ hSmooth P A)
    (complexFibreRealCircleTraceDifferenceConstant a b)
    (complexFibreSmoothScalarRealCircleTraceDifference_norm_le_graph
      C σ hSmooth P A j a b hab hBj) g

/-- The two-radius trace-difference operator has vanishing norm as
the inner radius approaches the outer radius. This gives strong
radial continuity for *every* actual completed scalar graph element,
without yet choosing a single-circle boundary trace. -/
theorem complexFibreScalarCompletedRealCircleTraceDifference_tendsto_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : S) :
    Tendsto (fun a : ℝ =>
      complexFibreScalarCompletedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g) (𝓝[<] b) (𝓝 0) := by
  have hC : Continuous (fun a : ℝ =>
      complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖) := by
    unfold complexFibreRealCircleTraceDifferenceConstant
    fun_prop
  have hCt : Tendsto
      (fun a : ℝ => complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖)
      (𝓝[<] b) (𝓝 0) := by
    have ht := hC.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa only [complexFibreRealCircleTraceDifferenceConstant,
      sub_self, zero_mul, mul_zero, Real.sqrt_zero] using ht
  have hBound : ∀ᶠ a : ℝ in 𝓝[<] b,
      ‖complexFibreScalarCompletedRealCircleTraceDifference
          C σ hSmooth P A j b hBj a g‖ ≤
        complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact complexFibreScalarCompletedRealCircleTraceDifference_norm_le
      C σ hSmooth P A j a b ha hBj g
  have hZero : Tendsto
      (fun a : ℝ => ‖complexFibreScalarCompletedRealCircleTraceDifference
          C σ hSmooth P A j b hBj a g‖)
      (𝓝[<] b) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun a => norm_nonneg _))
      hBound hCt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using hZero

end ArithCoh.Archimedean
end
