module

public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ComplexFibrePartitionChartSupport

/-! Actual receiving cutoffs chosen from the original finite partition's
compact coordinate supports. No cutoff is supplied as an extra hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionTargetCutoffPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

def complexFibrePartitionTargetCutoff (i : P.frames) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℝ) :=
  chartCompactTargetCutoff (complexFibreLineFrameTarget C σ hSmooth L i.val)
    (complexFibrePartitionChartCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i)
    (complexFibrePartitionChartCompact_subset C σ hSmooth L P i)

theorem complexFibrePartitionTargetCutoff_mem_Icc (i : P.frames) (x : ℂ) :
    complexFibrePartitionTargetCutoff C σ hSmooth L P i x ∈ Icc (0 : ℝ) 1 :=
  chartCompactTargetCutoff_mem_Icc _ _ _ _ x

theorem complexFibrePartitionTargetCutoff_norm_le (i : P.frames) (x : ℂ) :
    ‖complexFibrePartitionTargetCutoff C σ hSmooth L P i x‖ ≤ 1 :=
  chartCompactTargetCutoff_norm_le _ _ _ _ x

theorem complexFibrePartitionTargetCutoff_eq_one_nhds (i : P.frames) :
    ∀ᶠ x in 𝓝ˢ (complexFibrePartitionChartCompact C σ hSmooth L P i),
      complexFibrePartitionTargetCutoff C σ hSmooth L P i x = 1 :=
  chartCompactTargetCutoff_eq_one_nhds _ _ _ _

theorem complexFibrePartitionTargetCutoff_eq_one (i : P.frames) {x : ℂ}
    (hx : x ∈ complexFibrePartitionChartCompact C σ hSmooth L P i) :
    complexFibrePartitionTargetCutoff C σ hSmooth L P i x = 1 :=
  chartCompactTargetCutoff_eq_one _ _ _ _ hx

def complexFibrePartitionLargerTargetCutoff (i : P.frames) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val, ℝ) :=
  chartCompactTargetCutoff (complexFibreLineFrameTarget C σ hSmooth L i.val)
    (tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i))
    (complexFibrePartitionTargetCutoff C σ hSmooth L P i).hasCompactSupport
    (complexFibrePartitionTargetCutoff C σ hSmooth L P i).tsupport_subset

theorem complexFibrePartitionLargerTargetCutoff_eq_one_nhds (i : P.frames) :
    ∀ᶠ x in 𝓝ˢ (tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i)),
      complexFibrePartitionLargerTargetCutoff C σ hSmooth L P i x = 1 :=
  chartCompactTargetCutoff_eq_one_nhds _ _ _ _

theorem complexFibrePartitionLargerTargetCutoff_eq_one (i : P.frames) {x : ℂ}
    (hx : x ∈ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i)) :
    complexFibrePartitionLargerTargetCutoff C σ hSmooth L P i x = 1 :=
  chartCompactTargetCutoff_eq_one _ _ _ _ hx

end ArithCoh.Archimedean
