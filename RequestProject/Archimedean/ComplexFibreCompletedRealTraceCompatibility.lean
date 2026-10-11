module

public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreIntegratedRealSingleTrace

set_option autoImplicit false

/-!
# Compatibility of genuine completed individual traces and two-radius differences

The single-circle trace T_t was independently constructed by a radial
L² anchor and dense graph extension. The difference D_{a,b} had earlier
been independently constructed by the smooth energy difference bound.
Their equality cannot be stipulated: it follows from literal original
smooth circle values, cutoff independence, and density of the same
original smooth scalar graph. Thus the completed original geometric
trace is radially Hölder-continuous, including constants.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance completedRealTraceCompatibilityTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "S" => complexFibreScalarClosedGraph C σ hSmooth P A
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance realTraceCompatibilityScalarNormed : NormedSpace ℂ S :=
  Submodule.normedSpace S
local instance realTraceCompatibilityUnitNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Two independently constructed original completed REAL scalar circle
traces differ by EXACTLY the earlier completed real trace-difference
operator. This is proved on the dense original smooth graph and extended
by continuity, not imposed as an operator-field compatibility axiom. -/
theorem complexFibreScalarCompletedRealCircleTrace_sub_eq_difference
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : S) :
    complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j b hBj g -
      complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j a
        ((Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj) g =
      complexFibreScalarCompletedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g := by
  let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr hab.le)).trans hBj
  let T₁ := complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j b hBj
  let T₀ := complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j a hAj
  let D := complexFibreScalarCompletedRealCircleTraceDifference
      C σ hSmooth P A j b hBj a
  have hClosed : IsClosed {x : S | T₁ x - T₀ x = D x} :=
    isClosed_eq (T₁.continuous.sub T₀.continuous) D.continuous
  have hSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
      T₁ (complexFibreScalarSmoothGraphCore C σ hSmooth P A f) -
        T₀ (complexFibreScalarSmoothGraphCore C σ hSmooth P A f) =
      D (complexFibreScalarSmoothGraphCore C σ hSmooth P A f) := by
    dsimp only [T₁, T₀, D]
    rw [complexFibreScalarCompletedRealCircleTraceAt_ofSmooth,
      complexFibreScalarCompletedRealCircleTraceAt_ofSmooth,
      complexFibreScalarCompletedRealCircleTraceDifference_ofSmooth
        C σ hSmooth P A j a b hab hBj f]
    change complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f -
        complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j a hAj f =
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b
        (complexFibreSmoothScalarRealPart C σ hSmooth f) -
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
        (complexFibreSmoothScalarRealPart C σ hSmooth f)
    rw [complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
      C σ hSmooth f j a b hab.le hAj hBj]
    rfl
  change T₁ g - T₀ g = D g
  exact (complexFibreScalarSmoothRealGraphCore_denseRange
    C σ hSmooth P A).induction_on (p := fun x : S => T₁ x - T₀ x = D x)
      g hClosed hSmooth

/-- The individual completed REAL circle traces satisfy the exact
O(sqrt(b-a)) graph-norm modulus, now proved as a CONSEQUENCE of
the independently constructed trace-difference operator. -/
theorem complexFibreScalarCompletedRealCircleTrace_sub_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : S) :
    ‖complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j b hBj g -
      complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j a
        ((Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj) g‖ ≤
      complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖ := by
  rw [complexFibreScalarCompletedRealCircleTrace_sub_eq_difference
      C σ hSmooth P A j a b hab hBj g]
  exact complexFibreScalarCompletedRealCircleTraceDifference_norm_le
    C σ hSmooth P A j a b hab hBj g

/-- The same literal single-circle trace/difference identity on the
ORIGINAL integrated unit-line Hilbert graph used by the Dirichlet
minimizers, with the same positive chart and real-circle normalizations. -/
theorem complexFibreIntegratedRealCircleTrace_sub_eq_difference
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) :
    complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j b hBj g -
      complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j a
        ((Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj) g =
      complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g := by
  have h := complexFibreScalarCompletedRealCircleTrace_sub_eq_difference
    C σ hSmooth P A j a b hab hBj
    (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)
  simpa only [complexFibreIntegratedRealCircleTraceAt,
    complexFibreIntegratedRealCircleTraceDifference,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.restrictScalars_apply] using h

/-- Uniform physical radial trace variation in the ORIGINAL integrated
Hilbert graph, without assuming an external trace theorem. -/
theorem complexFibreIntegratedRealCircleTrace_sub_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) :
    ‖complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j b hBj g -
      complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j a
        ((Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr hab.le)).trans hBj) g‖ ≤
      complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖ := by
  rw [complexFibreIntegratedRealCircleTrace_sub_eq_difference
    C σ hSmooth P A j a b hab hBj g]
  exact complexFibreIntegratedRealCircleTraceDifference_norm_le
    C σ hSmooth P A j a b hab hBj g

end ArithCoh.Archimedean
end
