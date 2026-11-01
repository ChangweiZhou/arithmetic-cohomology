module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionHeatDiskMultipliers
public import Mathlib.Topology.MetricSpace.Thickening

/-! A genuine source cutoff for each refined partition test. Its support
lies where the original target cutoff is one and strictly inside the inner
disk. The chosen local cutoff is therefore one on a uniform neighborhood
of the entire auxiliary support. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Metric Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

local notation "ρ" => complexFibrePartitionComplexWeightTest 𝔛 P
local notation "χ" => complexFibrePartitionTargetCutoff 𝔛 P

theorem exists_complexFibrePartitionHeatSourceCutoff
    (i : P.frames) {c : ℂ} {r : ℝ}
    (hchart : ball c r ⊆ complexFibreLineFrameTarget 𝔛 i.val)
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ))
    (ψ : 𝓓(complexFibreLineFrameTarget 𝔛 i.val,ℝ))
    (hψ : ∀ z ∈ closedBall c r, ψ z = 1) :
    ∃ β : 𝓓(complexFibreLineFrameTarget 𝔛 i.val,ℝ),
      (∀ z : ℂ, ‖β z‖ ≤ 1) ∧
      (∀ᶠ z in 𝓝ˢ (tsupport (η : ℂ → ℂ)), β z = 1) ∧
      tsupport (β : ℂ → ℝ) ⊆ ball c r ∧
      (∀ z ∈ tsupport (β : ℂ → ℝ), χ i z = 1) ∧
      ∃ d > 0, ∀ y ∈ tsupport (β : ℂ → ℝ), ∀ z ∈ ball y d, ψ z = 1 := by
  have hρcompact : tsupport (ρ i : ℂ → ℂ) ⊆
      complexFibrePartitionChartCompact 𝔛 P i := by
    change tsupport (fun z : ℂ => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ)) ⊆ _
    exact (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
      (complexFibrePartitionChartWeight 𝔛 P i)).trans
      (complexFibrePartitionChartWeight_tsupport 𝔛 P i)
  have hinterior : complexFibrePartitionChartCompact 𝔛 P i ⊆
      interior {z : ℂ | χ i z = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr
      (complexFibrePartitionTargetCutoff_eq_one_nhds 𝔛 P i)
  let U : Opens ℂ := ⟨ball c r ∩ interior {z : ℂ | χ i z = 1},
    isOpen_ball.inter isOpen_interior⟩
  have hηU : tsupport (η : ℂ → ℂ) ⊆ U :=
    fun z hz => ⟨η.tsupport_subset hz,hinterior (hρcompact (hη hz))⟩
  let b := chartCompactTargetCutoff U (tsupport (η : ℂ → ℂ)) η.hasCompactSupport hηU
  let β : 𝓓(complexFibreLineFrameTarget 𝔛 i.val,ℝ) := {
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

end ArithCoh.Archimedean.AtlasPort