module

public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionChartSupport

/-! Actual receiving cutoffs chosen from the original finite partition's
compact coordinate supports. No cutoff is supplied as an extra hypothesis. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibrePartitionTargetCutoff (i : P.frames) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℝ) :=
  chartCompactTargetCutoff (complexFibreLineFrameTarget 𝔛 i.val)
    (complexFibrePartitionChartCompact 𝔛 P i)
    (complexFibrePartitionChartCompact_isCompact 𝔛 P i)
    (complexFibrePartitionChartCompact_subset 𝔛 P i)

theorem complexFibrePartitionTargetCutoff_mem_Icc (i : P.frames) (x : ℂ) :
    complexFibrePartitionTargetCutoff 𝔛 P i x ∈ Icc (0 : ℝ) 1 :=
  chartCompactTargetCutoff_mem_Icc _ _ _ _ x

theorem complexFibrePartitionTargetCutoff_norm_le (i : P.frames) (x : ℂ) :
    ‖complexFibrePartitionTargetCutoff 𝔛 P i x‖ ≤ 1 :=
  chartCompactTargetCutoff_norm_le _ _ _ _ x

theorem complexFibrePartitionTargetCutoff_eq_one_nhds (i : P.frames) :
    ∀ᶠ x in 𝓝ˢ (complexFibrePartitionChartCompact 𝔛 P i),
      complexFibrePartitionTargetCutoff 𝔛 P i x = 1 :=
  chartCompactTargetCutoff_eq_one_nhds _ _ _ _

theorem complexFibrePartitionTargetCutoff_eq_one (i : P.frames) {x : ℂ}
    (hx : x ∈ complexFibrePartitionChartCompact 𝔛 P i) :
    complexFibrePartitionTargetCutoff 𝔛 P i x = 1 :=
  chartCompactTargetCutoff_eq_one _ _ _ _ hx

def complexFibrePartitionLargerTargetCutoff (i : P.frames) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℝ) :=
  chartCompactTargetCutoff (complexFibreLineFrameTarget 𝔛 i.val)
    (tsupport (complexFibrePartitionTargetCutoff 𝔛 P i))
    (complexFibrePartitionTargetCutoff 𝔛 P i).hasCompactSupport
    (complexFibrePartitionTargetCutoff 𝔛 P i).tsupport_subset

theorem complexFibrePartitionLargerTargetCutoff_eq_one_nhds (i : P.frames) :
    ∀ᶠ x in 𝓝ˢ (tsupport (complexFibrePartitionTargetCutoff 𝔛 P i)),
      complexFibrePartitionLargerTargetCutoff 𝔛 P i x = 1 :=
  chartCompactTargetCutoff_eq_one_nhds _ _ _ _

theorem complexFibrePartitionLargerTargetCutoff_eq_one (i : P.frames) {x : ℂ}
    (hx : x ∈ tsupport (complexFibrePartitionTargetCutoff 𝔛 P i)) :
    complexFibrePartitionLargerTargetCutoff 𝔛 P i x = 1 :=
  chartCompactTargetCutoff_eq_one _ _ _ _ hx

end ArithCoh.Archimedean.AtlasPort