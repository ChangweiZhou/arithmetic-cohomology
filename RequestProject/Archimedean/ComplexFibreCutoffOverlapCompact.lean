module

public import RequestProject.Archimedean.ComplexFibrePartitionTargetCutoff
public import RequestProject.Archimedean.ComplexFibreChartJacobian

/-! The genuine receiving compact set for a column supported in the source
chart cutoff. Its definition uses the original partition and chart maps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffOverlapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

def complexFibreCutoffOverlapCompact (i j : P.frames) : Set ℂ :=
  (complexFibreLineFrameChart C σ hSmooth L i.val) ''
    (tsupport (P.weight i) ∩
      (complexFibreLineFrameChart C σ hSmooth L j.val).symm ''
        tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))

theorem complexFibreCutoffOverlapCompact_isCompact (i j : P.frames) :
    IsCompact (complexFibreCutoffOverlapCompact C σ hSmooth L P i j) := by
  have hj := (complexFibrePartitionTargetCutoff C σ hSmooth L P j).hasCompactSupport.image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth L j.val).symm.continuousOn.mono
      (complexFibrePartitionTargetCutoff C σ hSmooth L P j).tsupport_subset)
  exact (hj.inter_left (isClosed_tsupport (P.weight i))).image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth L i.val).continuousOn.mono
      (fun _ hp => P.support i hp.1))

theorem complexFibreCutoffOverlapCompact_subset_partition (i j : P.frames) :
    complexFibreCutoffOverlapCompact C σ hSmooth L P i j ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.1, rfl⟩

theorem complexFibreCutoffOverlapCompact_subset_overlap (i j : P.frames) :
    complexFibreCutoffOverlapCompact C σ hSmooth L P i j ⊆
      ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)).source := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(complexFibreLineFrameChart C σ hSmooth L i.val).map_source
    (P.support i hp.1), ?_⟩
  change (complexFibreLineFrameChart C σ hSmooth L i.val).symm
    ((complexFibreLineFrameChart C σ hSmooth L i.val) p) ∈
      (complexFibreLineFrameChart C σ hSmooth L j.val).source
  rw [(complexFibreLineFrameChart C σ hSmooth L i.val).left_inv (P.support i hp.1)]
  obtain ⟨y, hy, hyp⟩ := hp.2
  rw [← hyp]
  exact (complexFibreLineFrameChart C σ hSmooth L j.val).map_target
    ((complexFibrePartitionTargetCutoff C σ hSmooth L P j).tsupport_subset hy)

theorem complexFibreCutoffOverlapCompact_transition_image (i j : P.frames) :
    ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)) ''
      complexFibreCutoffOverlapCompact C σ hSmooth L P i j ⊆
        tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change (complexFibreLineFrameChart C σ hSmooth L j.val)
    ((complexFibreLineFrameChart C σ hSmooth L i.val).symm
      ((complexFibreLineFrameChart C σ hSmooth L i.val) p)) ∈ _
  rw [(complexFibreLineFrameChart C σ hSmooth L i.val).left_inv (P.support i hp.1)]
  obtain ⟨y, hy, hyp⟩ := hp.2
  rw [← hyp, (complexFibreLineFrameChart C σ hSmooth L j.val).right_inv
    ((complexFibrePartitionTargetCutoff C σ hSmooth L P j).tsupport_subset hy)]
  exact hy

theorem mem_complexFibreCutoffOverlapCompact (i j : P.frames) {x : ℂ}
    (hx : x ∈ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source)
    (hw : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) ≠ 0)
    (hψ : ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)) x ∈
        tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    x ∈ complexFibreCutoffOverlapCompact C σ hSmooth L P i j := by
  refine ⟨(complexFibreLineFrameChart C σ hSmooth L i.val).symm x,
    ⟨subset_tsupport _ (Function.mem_support.mpr hw), ?_⟩,
    (complexFibreLineFrameChart C σ hSmooth L i.val).right_inv hx.1⟩
  refine ⟨((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)) x, hψ, ?_⟩
  change (complexFibreLineFrameChart C σ hSmooth L j.val).symm
    ((complexFibreLineFrameChart C σ hSmooth L j.val)
      ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x)) = _
  exact (complexFibreLineFrameChart C σ hSmooth L j.val).left_inv hx.2

end ArithCoh.Archimedean
