module

public import RequestProject.Archimedean.ComplexFibreReceivingChartTest
public import RequestProject.Archimedean.ComplexFibreChartJacobian

/-! The genuine compact overlap for an arbitrary larger receiving cutoff.
It uses the original partition and chart maps, and will bound the actual
receiving lift on all plane L2 inputs. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivingOverlapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

def complexFibreReceivingOverlapCompact (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) : Set ℂ :=
  (complexFibreLineFrameChart C σ hSmooth L i.val) ''
    (tsupport (P.weight i) ∩
      (complexFibreLineFrameChart C σ hSmooth L j.val).symm ''
        tsupport ζ)

theorem complexFibreReceivingOverlapCompact_isCompact (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    IsCompact (complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ) := by
  have hj := ζ.hasCompactSupport.image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth L j.val).symm.continuousOn.mono
      ζ.tsupport_subset)
  exact (hj.inter_left (isClosed_tsupport (P.weight i))).image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth L i.val).continuousOn.mono
      (fun _ hp => P.support i hp.1))

theorem complexFibreReceivingOverlapCompact_subset_partition (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.1, rfl⟩

theorem complexFibreReceivingOverlapCompact_subset_overlap (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ ⊆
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
    (ζ.tsupport_subset hy)

theorem complexFibreReceivingOverlapCompact_transition_image (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)) ''
      complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ ⊆
        tsupport ζ := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change (complexFibreLineFrameChart C σ hSmooth L j.val)
    ((complexFibreLineFrameChart C σ hSmooth L i.val).symm
      ((complexFibreLineFrameChart C σ hSmooth L i.val) p)) ∈ _
  rw [(complexFibreLineFrameChart C σ hSmooth L i.val).left_inv (P.support i hp.1)]
  obtain ⟨y, hy, hyp⟩ := hp.2
  rw [← hyp, (complexFibreLineFrameChart C σ hSmooth L j.val).right_inv
    (ζ.tsupport_subset hy)]
  exact hy

theorem mem_complexFibreReceivingOverlapCompact (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) {x : ℂ}
    (hx : x ∈ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source)
    (hw : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) ≠ 0)
    (hψ : ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)) x ∈
        tsupport ζ) :
    x ∈ complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ := by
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
