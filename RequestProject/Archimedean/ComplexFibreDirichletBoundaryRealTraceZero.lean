module

public import RequestProject.Archimedean.ComplexFibreDirichletInnerRealTraceZero
public import RequestProject.Archimedean.ComplexFibreCompletedRealTraceCompatibility

set_option autoImplicit false

/-!
# Vanishing of the original completed REAL trace at the prescribed disk boundary

The original Dirichlet variation vanishes in scalar-area L² on the OPEN
coordinate disk. Previous geometric work proves its actual real Haar-L²
trace is zero on every strictly smaller circle. The independently
constructed completed circle traces are O(sqrt(a-b)) continuous as
b approaches a. Therefore the trace also vanishes on the actual
outer boundary of the OPEN prescribed disk.

No measure-zero result for a boundary circle, no density of smooth
disk-vanishing variations, and no external trace theorem is assumed.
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
local instance boundaryRealTraceZeroTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance boundaryRealTraceZeroGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The actual completed real circle trace on the boundary of the
original OPEN prescribed Dirichlet disk annihilates its genuine
disk-vanishing variation submodule, provided the closed disk is
contained in the already specified original chart target. -/
theorem complexFibreScalarDirichletVariation_boundaryRealTrace_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hg : g ∈ complexFibreScalarDirichletVariations
      C σ hSmooth P A j a) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j a hAj g = 0 := by
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j a hAj
  let rate : ℝ → ℝ := fun b =>
    complexFibreRealCircleTraceDifferenceConstant b a * ‖g‖
  have hRate : Tendsto rate (𝓝[<] a) (𝓝 0) := by
    have hc : Continuous rate := by
      dsimp [rate, complexFibreRealCircleTraceDifferenceConstant]
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a)
    simpa [rate, complexFibreRealCircleTraceDifferenceConstant] using ht
  have hBound : ∀ᶠ b : ℝ in 𝓝[<] a, ‖T g‖ ≤ rate b := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hba : b < a := hb
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hba.le)).trans hAj
    have hz := complexFibreScalarDirichletVariation_innerRealTrace_zero
      C σ hSmooth P A j a b hba hBj g hg
    have hd := complexFibreIntegratedRealCircleTrace_sub_norm_le
      C σ hSmooth P A j b a hba hAj g
    change ‖T g -
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g‖ ≤ rate b at hd
    rw [hz, sub_zero] at hd
    exact hd
  have hn : ‖T g‖ ≤ 0 := ge_of_tendsto hRate hBound
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

end ArithCoh.Archimedean
end
