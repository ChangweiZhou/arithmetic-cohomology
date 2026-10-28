module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineMetricLocalBounds

/-!
# Compact coordinate supports from the curve's actual finite partition

Each subordinate weight is pulled back through its own frame chart and
extended by zero. Its closed coordinate support lies in the compact image of
the original closed support. Thus it is genuinely smooth on the whole plane,
including the chart boundary, and has compact support inside the actual target.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibrePartitionChartCompact
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) : Set ℂ :=
  (complexFibreLineFrameChart 𝔛 i.val) '' tsupport (P.weight i)

theorem complexFibrePartitionChartCompact_isCompact
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    IsCompact (complexFibrePartitionChartCompact 𝔛 P i) := by
  letI := (complexRationalPoint_compactSpace 𝔛)
  exact (isClosed_tsupport (P.weight i)).isCompact.image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 i.val).continuousOn.mono (P.support i))

theorem complexFibrePartitionChartCompact_subset
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    complexFibrePartitionChartCompact 𝔛 P i ⊆
      (complexFibreLineFrameChart 𝔛 i.val).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (complexFibreLineFrameChart 𝔛 i.val).map_source (P.support i hp)

def complexFibrePartitionChartWeight
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (complexFibreLineFrameChart 𝔛 i.val).target then
    P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) else 0

theorem complexFibrePartitionChartWeight_apply
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibrePartitionChartWeight 𝔛 P i z =
      P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) := by
  classical
  exact if_pos hz

theorem complexFibrePartitionChartWeight_tsupport
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    tsupport (complexFibrePartitionChartWeight 𝔛 P i) ⊆
      complexFibrePartitionChartCompact 𝔛 P i := by
  classical
  apply closure_minimal _ (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isClosed
  intro z hz
  have hne := Function.mem_support.mp hz
  by_cases ht : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibrePartitionChartWeight_apply 𝔛 P i ht] at hne
    exact ⟨(complexFibreLineFrameChart 𝔛 i.val).symm z,
      subset_tsupport _ (Function.mem_support.mpr hne),
      (complexFibreLineFrameChart 𝔛 i.val).right_inv ht⟩
  · exact (hne (if_neg ht)).elim

theorem complexFibrePartitionChartWeight_contDiff
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    ContDiff ℝ ∞ (complexFibrePartitionChartWeight 𝔛 P i) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport (complexFibrePartitionChartWeight 𝔛 P i)
  · have ht := complexFibrePartitionChartCompact_subset 𝔛 P i
      (complexFibrePartitionChartWeight_tsupport 𝔛 P i hz)
    have hs := (P.smooth i i.val).contDiffAt
      ((complexFibreLineFrameChart 𝔛 i.val).open_target.mem_nhds ht)
    apply hs.congr_of_eventuallyEq
    have hmem : ∀ᶠ y in 𝓝 z,
        y ∈ (complexFibreLineFrameChart 𝔛 i.val).target :=
      (complexFibreLineFrameChart 𝔛 i.val).open_target.mem_nhds ht
    exact hmem.mono
      (fun y hy => complexFibrePartitionChartWeight_apply 𝔛 P i hy)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

theorem complexFibrePartitionChartWeight_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    HasCompactSupport (complexFibrePartitionChartWeight 𝔛 P i) :=
  (complexFibrePartitionChartCompact_isCompact 𝔛 P i).of_isClosed_subset
    (isClosed_tsupport _) (complexFibrePartitionChartWeight_tsupport 𝔛 P i)

theorem complexFibrePartitionChartWeight_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibrePartitionChartWeight 𝔛 P i z := by
  classical
  dsimp only [complexFibrePartitionChartWeight]
  split_ifs
  · exact P.nonneg i _
  · exact le_refl _

end ArithCoh.Archimedean.AtlasPort