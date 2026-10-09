module

public import RequestProject.Archimedean.ComplexFibreLineMetricLocalBounds

/-!
# Compact coordinate supports from the curve's actual finite partition

Each subordinate weight is pulled back through its own frame chart and
extended by zero. Its closed coordinate support lies in the compact image of
the original closed support. Thus it is genuinely smooth on the whole plane,
including the chart boundary, and has compact support inside the actual target.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionChartSupportPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibrePartitionChartCompact
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) : Set ℂ :=
  (complexFibreLineFrameChart C σ hSmooth L i.val) '' tsupport (P.weight i)

theorem complexFibrePartitionChartCompact_isCompact
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    IsCompact (complexFibrePartitionChartCompact C σ hSmooth L P i) := by
  letI := complexRationalPoint_compactSpace C σ
  exact (isClosed_tsupport (P.weight i)).isCompact.image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth L i.val).continuousOn.mono (P.support i))

theorem complexFibrePartitionChartCompact_subset
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    complexFibrePartitionChartCompact C σ hSmooth L P i ⊆
      (complexFibreLineFrameChart C σ hSmooth L i.val).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (complexFibreLineFrameChart C σ hSmooth L i.val).map_source (P.support i hp)

def complexFibrePartitionChartWeight
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target then
    P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) else 0

theorem complexFibrePartitionChartWeight_apply
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibrePartitionChartWeight C σ hSmooth L P i z =
      P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) := by
  classical
  exact if_pos hz

theorem complexFibrePartitionChartWeight_tsupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    tsupport (complexFibrePartitionChartWeight C σ hSmooth L P i) ⊆
      complexFibrePartitionChartCompact C σ hSmooth L P i := by
  classical
  apply closure_minimal _ (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).isClosed
  intro z hz
  have hne := Function.mem_support.mp hz
  by_cases ht : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i ht] at hne
    exact ⟨(complexFibreLineFrameChart C σ hSmooth L i.val).symm z,
      subset_tsupport _ (Function.mem_support.mpr hne),
      (complexFibreLineFrameChart C σ hSmooth L i.val).right_inv ht⟩
  · exact (hne (if_neg ht)).elim

theorem complexFibrePartitionChartWeight_contDiff
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    ContDiff ℝ ∞ (complexFibrePartitionChartWeight C σ hSmooth L P i) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport (complexFibrePartitionChartWeight C σ hSmooth L P i)
  · have ht := complexFibrePartitionChartCompact_subset C σ hSmooth L P i
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i hz)
    have hs := (P.smooth i i.val).contDiffAt
      ((complexFibreLineFrameChart C σ hSmooth L i.val).open_target.mem_nhds ht)
    apply hs.congr_of_eventuallyEq
    have hmem : ∀ᶠ y in 𝓝 z,
        y ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target :=
      (complexFibreLineFrameChart C σ hSmooth L i.val).open_target.mem_nhds ht
    exact hmem.mono
      (fun y hy => complexFibrePartitionChartWeight_apply C σ hSmooth L P i hy)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)

theorem complexFibrePartitionChartWeight_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    HasCompactSupport (complexFibrePartitionChartWeight C σ hSmooth L P i) :=
  (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).of_isClosed_subset
    (isClosed_tsupport _) (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i)

theorem complexFibrePartitionChartWeight_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibrePartitionChartWeight C σ hSmooth L P i z := by
  classical
  dsimp only [complexFibrePartitionChartWeight]
  split_ifs
  · exact P.nonneg i _
  · exact le_refl _

end ArithCoh.Archimedean
