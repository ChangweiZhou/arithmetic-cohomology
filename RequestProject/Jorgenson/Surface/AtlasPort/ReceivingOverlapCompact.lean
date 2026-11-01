module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivingChartTest
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian

/-! The genuine compact overlap for an arbitrary larger receiving cutoff.
It uses the original partition and chart maps, and will bound the actual
receiving lift on all plane L2 inputs. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibreReceivingOverlapCompact (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) : Set ℂ :=
  (complexFibreLineFrameChart 𝔛 i.val) ''
    (tsupport (P.weight i) ∩
      (complexFibreLineFrameChart 𝔛 j.val).symm ''
        tsupport ζ)

theorem complexFibreReceivingOverlapCompact_isCompact (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    IsCompact (complexFibreReceivingOverlapCompact 𝔛 P i j ζ) := by
  have hj := ζ.hasCompactSupport.image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 j.val).symm.continuousOn.mono
      ζ.tsupport_subset)
  exact (hj.inter_left (isClosed_tsupport (P.weight i))).image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 i.val).continuousOn.mono
      (fun _ hp => P.support i hp.1))

theorem complexFibreReceivingOverlapCompact_subset_partition (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    complexFibreReceivingOverlapCompact 𝔛 P i j ζ ⊆
      complexFibrePartitionChartCompact 𝔛 P i := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.1, rfl⟩

theorem complexFibreReceivingOverlapCompact_subset_overlap (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    complexFibreReceivingOverlapCompact 𝔛 P i j ζ ⊆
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
    (ζ.tsupport_subset hy)

theorem complexFibreReceivingOverlapCompact_transition_image (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)) ''
      complexFibreReceivingOverlapCompact 𝔛 P i j ζ ⊆
        tsupport ζ := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change (complexFibreLineFrameChart 𝔛 j.val)
    ((complexFibreLineFrameChart 𝔛 i.val).symm
      ((complexFibreLineFrameChart 𝔛 i.val) p)) ∈ _
  rw [(complexFibreLineFrameChart 𝔛 i.val).left_inv (P.support i hp.1)]
  obtain ⟨y, hy, hyp⟩ := hp.2
  rw [← hyp, (complexFibreLineFrameChart 𝔛 j.val).right_inv
    (ζ.tsupport_subset hy)]
  exact hy

theorem mem_complexFibreReceivingOverlapCompact (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) {x : ℂ}
    (hx : x ∈ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)).source)
    (hw : P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) ≠ 0)
    (hψ : ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)) x ∈
        tsupport ζ) :
    x ∈ complexFibreReceivingOverlapCompact 𝔛 P i j ζ := by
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