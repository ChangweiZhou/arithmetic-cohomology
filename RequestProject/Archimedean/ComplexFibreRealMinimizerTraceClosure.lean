module

public import RequestProject.Archimedean.ComplexFibreDirichletRealTraceConvergence

set_option autoImplicit false

/-!
# Actual minimizer traces are dense in the original completed trace range

The target is not yet asserted to be all real Haar L²: this theorem
proves that each completed original geometric real trace T_b(f) belongs
to the closure of traces T_b(g) of genuine constrained Euler minimizers
as the original inner disk approaches b.

The construction is the original minimizer projection and original
completed real circle trace. Only the remaining geometric
cutoff-realization trace locality and the separate density of smooth
boundary tests are needed to upgrade this closure statement to the
real harmonic exterior trace-density theorem of Wentworth §3.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realMinimizerTraceClosureTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance realMinimizerTraceClosureNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Any actual completed real boundary trace belongs to the closure
of the outer traces of ORIGINAL disk-constrained energy minimizers
with fixed prescribed completed input. The minimizers are determined
by the original Euler equation, not by a supplied continuation field. -/
theorem complexFibreIntegratedRealTrace_mem_closure_minimizer_traces
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj f ∈
      closure {h : WentworthCircle.H |
        ∃ a : ℝ, a < b ∧ ∃ g : G,
          complexFibreScalarDiskRestriction C σ hSmooth P A j a g =
            complexFibreScalarDiskRestriction C σ hSmooth P A j a f ∧
          (∀ w : complexFibreScalarDirichletVariations
              C σ hSmooth P A j a,
            inner ℂ
              (complexFibreIntegratedGlobalGraphDerivative
                C σ hSmooth O P A H g)
              (complexFibreIntegratedGlobalGraphDerivative
                C σ hSmooth O P A H (w : G)) = 0) ∧
          h = complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j b hBj g} := by
  let g : ℝ → G :=
    complexFibreDirichletRealTraceApproximationChoice
      C σ hSmooth P A j b hBj f
  have hLim :=
    complexFibreDirichletRealTraceApproximationChoice_tendsto
      C σ hSmooth P A j b hBj f
  apply mem_closure_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨hR, hEuler, _⟩ :=
    complexFibreDirichletRealTraceApproximationChoice_spec
      C σ hSmooth P A j b hBj f a ha
  refine ⟨a, ha, g a, hR, hEuler, rfl⟩

end ArithCoh.Archimedean
end
