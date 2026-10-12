module

public import RequestProject.Archimedean.ComplexFibreSmoothRealSingleTraceAnchor
public import RequestProject.Archimedean.ComplexFibreScalarCompletedTraceDifference
public import Mathlib.Analysis.Normed.Operator.Extend

set_option autoImplicit false

/-!
# Constructed individual real circle trace on the ACTUAL scalar closed graph

Unlike the earlier extension of two-radius differences, this is an actual
single-boundary trace. The new uniformly bounded smooth trace is extended
along the DENSE LITERAL original scalar graph into the independently
constructed completed scalar Hilbert graph. No circular use of a supplied
trace, DtN map, or boundary-value existence theorem occurs.

The source is REAL-linear, not complex-linear, because it takes Re.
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
local instance scalarCompletedRealSingleTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance singleScalarGraphNormedSpace
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) : NormedSpace ℂ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.normedSpace (𝕜 := ℂ) (complexFibreScalarClosedGraph C σ hSmooth P A)

local instance singleScalarGraphRealModule
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    Module ℝ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.module' (S := ℝ) (complexFibreScalarClosedGraph C σ hSmooth P A)

local instance singleScalarGraphRealSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    SMul ℝ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  (singleScalarGraphRealModule C σ hSmooth P A).toSMul

local instance singleScalarGraphRealTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    IsScalarTower ℝ ℂ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.isScalarTower (S := ℝ) (complexFibreScalarClosedGraph C σ hSmooth P A)

local instance singleScalarGraphRealNormedSpace
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    NormedSpace ℝ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.normedSpace (𝕜 := ℝ)
    ((complexFibreScalarClosedGraph C σ hSmooth P A).restrictScalars ℝ)

local instance singleScalarSmoothRealTower :
    IsScalarTower ℝ ℂ (complexFibreSmoothScalarSubmodule C σ hSmooth) :=
  Submodule.isScalarTower (S := ℝ) (complexFibreSmoothScalarSubmodule C σ hSmooth)

local instance singleScalarGraphCompatibleSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    LinearMap.CompatibleSMul (complexFibreSmoothScalarSubmodule C σ hSmooth)
      (complexFibreScalarClosedGraph C σ hSmooth P A) ℝ ℂ :=
  LinearMap.IsScalarTower.compatibleSMul
    (M := complexFibreSmoothScalarSubmodule C σ hSmooth)
    (M₂ := complexFibreScalarClosedGraph C σ hSmooth P A)
    (R := ℝ) (S := ℂ)

/-- The closed scalar graph inherits completeness from its original
Hilbert-product carrier and the proved closedness of the scalar graph. -/
local instance singleScalarGraphCompleteSpace
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) : CompleteSpace (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  (complexFibreScalarClosedGraph_isClosed C σ hSmooth P A).completeSpace_coe


/-- Canonical *actual* real Haar-L² single-circle trace, constructed as
the unique bounded extension of the original smooth boundary restriction.
The extension is on the original scalar closed Dolbeault graph. -/
def complexFibreScalarCompletedRealCircleTraceAt
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreScalarClosedGraph C σ hSmooth P A) →L[ℝ] WentworthCircle.H :=
  (complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj).extendOfNorm
    (complexFibreScalarSmoothRealGraphCore C σ hSmooth P A)

/-- The completed single-circle trace agrees EXACTLY with the geometric
circle values of every original smooth scalar. This rules out introducing
a new abstract trace unrelated to the original boundary problem. -/
theorem complexFibreScalarCompletedRealCircleTraceAt_ofSmooth
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j b hBj
      (complexFibreScalarSmoothGraphCore C σ hSmooth P A f) =
        complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f := by
  let a := b - 2
  let c := b - 1
  have hac : a < c := by dsimp [a, c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨M, _, hBound⟩ :=
    exists_complexFibreSmoothScalarRealCircleTraceAt_graph_bound
      C σ hSmooth P A j a c b hac hcb hBj
  exact LinearMap.extendOfNorm_eq
    (f := complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj)
    (e := complexFibreScalarSmoothRealGraphCore C σ hSmooth P A)
    (complexFibreScalarSmoothRealGraphCore_denseRange C σ hSmooth P A)
      ⟨M, (by
        intro x
        simpa only [complexFibreScalarSmoothRealGraphCore, LinearMap.restrictScalars_apply] using hBound x)⟩ f

/-- Genuine graph-boundedness of the completed single-circle trace:
the constant is constructed from the original geometric area-weight
minimum and the original smooth mass/energy estimates, independent of g. -/
theorem exists_complexFibreScalarCompletedRealCircleTraceAt_norm_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : (complexFibreScalarClosedGraph C σ hSmooth P A),
      ‖complexFibreScalarCompletedRealCircleTraceAt
        C σ hSmooth P A j b hBj g‖ ≤ M * ‖g‖ := by
  let a := b - 2
  let c := b - 1
  have hac : a < c := by dsimp [a, c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨M, hM, hBound⟩ :=
    exists_complexFibreSmoothScalarRealCircleTraceAt_graph_bound
      C σ hSmooth P A j a c b hac hcb hBj
  exact ⟨M, hM, fun g =>
    LinearMap.norm_extendOfNorm_apply_le
    (f := complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj)
    (e := complexFibreScalarSmoothRealGraphCore C σ hSmooth P A)
      (complexFibreScalarSmoothRealGraphCore_denseRange C σ hSmooth P A)
      M (by
        intro x
        simpa only [complexFibreScalarSmoothRealGraphCore, LinearMap.restrictScalars_apply] using hBound x) g⟩

/-- The original smooth scalar data determine the completed real circle
trace uniquely among bounded real-linear maps from the same graph. -/
theorem complexFibreScalarCompletedRealCircleTraceAt_unique
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (T : (complexFibreScalarClosedGraph C σ hSmooth P A) →L[ℝ] WentworthCircle.H)
    (hT : ∀ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
      T (complexFibreScalarSmoothGraphCore C σ hSmooth P A f) =
        complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f) :
    complexFibreScalarCompletedRealCircleTraceAt C σ hSmooth P A j b hBj = T := by
  let a := b - 2
  let c := b - 1
  have hac : a < c := by dsimp [a, c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨M, _, hBound⟩ :=
    exists_complexFibreSmoothScalarRealCircleTraceAt_graph_bound
      C σ hSmooth P A j a c b hac hcb hBj
  apply LinearMap.extendOfNorm_unique
    (f := complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj)
    (e := complexFibreScalarSmoothRealGraphCore C σ hSmooth P A)
    (complexFibreScalarSmoothRealGraphCore_denseRange C σ hSmooth P A)
    M (by
        intro x
        simpa only [complexFibreScalarSmoothRealGraphCore, LinearMap.restrictScalars_apply] using hBound x) T
  apply LinearMap.ext
  intro f
  simpa only [LinearMap.comp_apply, complexFibreScalarSmoothRealGraphCore,
    LinearMap.restrictScalars_apply] using hT f

end ArithCoh.Archimedean
end
