module

public import RequestProject.Archimedean.ComplexFibrePartitionHeatDiskMultipliers
public import Mathlib.Topology.MetricSpace.Thickening

/-! A genuine source cutoff for each refined partition test. Its support
lies where the original target cutoff is one and strictly inside the inner
disk. The chosen local cutoff is therefore one on a uniform neighborhood
of the entire auxiliary support. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionHeatSourceCutoffPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P
local notation "χ" => complexFibrePartitionTargetCutoff C σ hSmooth L P

theorem exists_complexFibrePartitionHeatSourceCutoff
    (i : P.frames) {c : ℂ} {r : ℝ}
    (hchart : ball c r ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ))
    (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℝ))
    (hψ : ∀ z ∈ closedBall c r, ψ z = 1) :
    ∃ β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℝ),
      (∀ z : ℂ, ‖β z‖ ≤ 1) ∧
      (∀ᶠ z in 𝓝ˢ (tsupport (η : ℂ → ℂ)), β z = 1) ∧
      tsupport (β : ℂ → ℝ) ⊆ ball c r ∧
      (∀ z ∈ tsupport (β : ℂ → ℝ), χ i z = 1) ∧
      ∃ d > 0, ∀ y ∈ tsupport (β : ℂ → ℝ), ∀ z ∈ ball y d, ψ z = 1 := by
  have hρcompact : tsupport (ρ i : ℂ → ℂ) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
    change tsupport (fun z : ℂ => (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ)) ⊆ _
    exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
      (complexFibrePartitionChartWeight C σ hSmooth L P i)).trans
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)
  have hinterior : complexFibrePartitionChartCompact C σ hSmooth L P i ⊆
      interior {z : ℂ | χ i z = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr
      (complexFibrePartitionTargetCutoff_eq_one_nhds C σ hSmooth L P i)
  let U : Opens ℂ := ⟨ball c r ∩ interior {z : ℂ | χ i z = 1},
    isOpen_ball.inter isOpen_interior⟩
  have hηU : tsupport (η : ℂ → ℂ) ⊆ U :=
    fun z hz => ⟨η.tsupport_subset hz,hinterior (hρcompact (hη hz))⟩
  let b := chartCompactTargetCutoff U (tsupport (η : ℂ → ℂ)) η.hasCompactSupport hηU
  let β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℝ) := {
    toFun := b
    contDiff' := b.contDiff
    hasCompactSupport' := b.hasCompactSupport
    tsupport_subset' := fun z hz => hchart (b.tsupport_subset hz).1 }
  have hb : tsupport (β : ℂ → ℝ) ⊆ ball c r := fun z hz => (b.tsupport_subset hz).1
  obtain ⟨d,hd,hdsub⟩ := β.hasCompactSupport.exists_thickening_subset_open isOpen_ball hb
  refine ⟨β,chartCompactTargetCutoff_norm_le U _ η.hasCompactSupport hηU,
    chartCompactTargetCutoff_eq_one_nhds U _ η.hasCompactSupport hηU,hb,?_,d,hd,?_⟩
  · intro z hz
    exact (interior_subset : interior {w : ℂ | χ i w = 1} ⊆ {w : ℂ | χ i w = 1})
      (b.tsupport_subset hz).2
  · intro y hy z hz
    exact hψ z (ball_subset_closedBall (hdsub (ball_subset_thickening hy d hz)))

end ArithCoh.Archimedean
