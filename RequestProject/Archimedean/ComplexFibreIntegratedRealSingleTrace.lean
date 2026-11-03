module

public import RequestProject.Archimedean.ComplexFibreScalarCompletedRealSingleTrace
public import RequestProject.Archimedean.ComplexFibreIntegratedRealTraceDifference

set_option autoImplicit false

/-!
# Individual original geometric real circle trace on the integrated graph

The actual scalar closed graph and the original unit-line integrated graph
were constructed independently and compared by a proved isometry.
Transporting the newly constructed single-circle real trace across that
isometry gives a bounded operator on the SAME Hilbert graph used by the
original disk-constrained Dirichlet minimizers.

The source is not an operator model and not an assumed trace. Its values
on smooth scalars are literally the original geometric circle values.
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
local instance integratedRealSingleTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance integratedRealSingleTraceNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Actual bounded individual real geometric circle trace on the same
completed integrated graph as the original Dirichlet Euler minimizer.
No boundary trace or DtN operator is supplied as an argument. -/
def complexFibreIntegratedRealCircleTraceAt
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    G →L[ℝ] WentworthCircle.H :=
  (complexFibreScalarCompletedRealCircleTraceAt
    C σ hSmooth P A j b hBj).comp
    (complexFibreUnitGraphToScalarGraph C σ hSmooth P A).restrictScalars ℝ

/-- This completed circle trace agrees with the original real geometric
trace on the actual global smooth scalar core, using the previously
proved scalar/unit graph-coordinate comparison. -/
theorem complexFibreIntegratedRealCircleTraceAt_ofSmooth
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f := by
  change complexFibreScalarCompletedRealCircleTraceAt
    C σ hSmooth P A j b hBj
      (complexFibreUnitGraphToScalarGraph C σ hSmooth P A
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)) = _
  rw [complexFibreUnitGraphToScalarGraph_ofSmooth]
  exact complexFibreScalarCompletedRealCircleTraceAt_ofSmooth
    C σ hSmooth P A j b hBj f

/-- A single geometry-dependent constant bounds the ACTUAL completed
unit-line graph's original real circle trace, including constants and
the true zero Fourier mode. -/
theorem exists_complexFibreIntegratedRealCircleTraceAt_norm_bound
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : G,
      ‖complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g‖ ≤ M * ‖g‖ := by
  obtain ⟨M, hM, hBound⟩ :=
    exists_complexFibreScalarCompletedRealCircleTraceAt_norm_bound
      C σ hSmooth P A j b hBj
  refine ⟨M, hM, ?_⟩
  intro g
  have h := hBound (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)
  simpa only [complexFibreIntegratedRealCircleTraceAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.restrictScalars_apply,
    complexFibreUnitGraphToScalarGraph_norm] using h

end ArithCoh.Archimedean
end
