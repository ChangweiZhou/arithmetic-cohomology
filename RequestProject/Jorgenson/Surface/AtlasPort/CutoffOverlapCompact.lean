module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionTargetCutoff
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian

/-! The genuine receiving compact set for a column supported in the source
chart cutoff. Its definition uses the original partition and chart maps. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibreCutoffOverlapCompact (i j : P.frames) : Set ℂ :=
  (complexFibreLineFrameChart 𝔛 i.val) ''
    (tsupport (P.weight i) ∩
      (complexFibreLineFrameChart 𝔛 j.val).symm ''
        tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))

theorem complexFibreCutoffOverlapCompact_isCompact (i j : P.frames) :
    IsCompact (complexFibreCutoffOverlapCompact 𝔛 P i j) := by
  have hj := (complexFibrePartitionTargetCutoff 𝔛 P j).hasCompactSupport.image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 j.val).symm.continuousOn.mono
      (complexFibrePartitionTargetCutoff 𝔛 P j).tsupport_subset)
  exact (hj.inter_left (isClosed_tsupport (P.weight i))).image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 i.val).continuousOn.mono
      (fun _ hp => P.support i hp.1))

theorem complexFibreCutoffOverlapCompact_subset_partition (i j : P.frames) :
    complexFibreCutoffOverlapCompact 𝔛 P i j ⊆
      complexFibrePartitionChartCompact 𝔛 P i := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.1, rfl⟩

theorem complexFibreCutoffOverlapCompact_subset_overlap (i j : P.frames) :
    complexFibreCutoffOverlapCompact 𝔛 P i j ⊆
      ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(complexFibreLineFrameChart 𝔛 i.val).map_source
    (P.support i hp.1), ?_⟩
  change (complexFibreLineFrameChart 𝔛 i.val).symm
    ((complexFibreLineFrameChart 𝔛 i.val) p) ∈
      (complexFibreLineFrameChart 𝔛 j.val).source
  rw [(complexFibreLineFrameChart 𝔛 i.val).left_inv (P.support i hp.1)]
  obtain ⟨y, hy, hyp⟩ := hp.2
  rw [← hyp]
  exact (complexFibreLineFrameChart 𝔛 j.val).map_target
    ((complexFibrePartitionTargetCutoff 𝔛 P j).tsupport_subset hy)

theorem complexFibreCutoffOverlapCompact_transition_image (i j : P.frames) :
    ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)) ''
      complexFibreCutoffOverlapCompact 𝔛 P i j ⊆
        tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change (complexFibreLineFrameChart 𝔛 j.val)
    ((complexFibreLineFrameChart 𝔛 i.val).symm
      ((complexFibreLineFrameChart 𝔛 i.val) p)) ∈ _
  rw [(complexFibreLineFrameChart 𝔛 i.val).left_inv (P.support i hp.1)]
  obtain ⟨y, hy, hyp⟩ := hp.2
  rw [← hyp, (complexFibreLineFrameChart 𝔛 j.val).right_inv
    ((complexFibrePartitionTargetCutoff 𝔛 P j).tsupport_subset hy)]
  exact hy

theorem mem_complexFibreCutoffOverlapCompact (i j : P.frames) {x : ℂ}
    (hx : x ∈ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)).source)
    (hw : P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) ≠ 0)
    (hψ : ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)) x ∈
        tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    x ∈ complexFibreCutoffOverlapCompact 𝔛 P i j := by
  refine ⟨(complexFibreLineFrameChart 𝔛 i.val).symm x,
    ⟨subset_tsupport _ (Function.mem_support.mpr hw), ?_⟩,
    (complexFibreLineFrameChart 𝔛 i.val).right_inv hx.1⟩
  refine ⟨((complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)) x, hψ, ?_⟩
  change (complexFibreLineFrameChart 𝔛 j.val).symm
    ((complexFibreLineFrameChart 𝔛 j.val)
      ((complexFibreLineFrameChart 𝔛 i.val).symm x)) = _
  exact (complexFibreLineFrameChart 𝔛 j.val).left_inv hx.2

end ArithCoh.Archimedean.AtlasPort