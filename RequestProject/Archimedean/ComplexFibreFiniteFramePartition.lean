module

public import RequestProject.Archimedean.ComplexFibreSmoothPartitions
public import RequestProject.Archimedean.ComplexFibreSupportedLineExtension

/-!
# A finite smooth partition on actual line-frame charts

Compactness extracts finitely many of the already constructed line-frame
charts. The partition is then obtained from the actual real smooth manifold.
Neither a cover nor scalar weights are extra geometric hypotheses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteFramePartitionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Proved compactness makes the actual line-frame chart cover finite. -/
theorem complexFibre_exists_finite_frame_cover (hL : LocallyRankOne L) :
    ∃ s : Finset (ComplexFibreLineFrameChartIndex C σ L),
      ∀ p : ComplexRationalPoint C σ, ∃ i ∈ s,
        p ∈ (complexFibreLineFrameChart C σ hSmooth L i).source := by
  classical
  letI := complexRationalPoint_compactSpace C σ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ComplexFibreLineFrameChartIndex C σ L =>
      (complexFibreLineFrameChart C σ hSmooth L i).source)
    (fun i => (complexFibreLineFrameChart C σ hSmooth L i).open_source)
    (by rw [complexFibreLineFrameChart_sources_cover C σ hSmooth L hL])
  refine ⟨s, fun p => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ p))
  obtain ⟨his, hp⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, his, hp⟩

/-- A partition on finitely many genuine frames, stated using only its useful
scalar properties. Every field is constructed by the existence theorem below. -/
structure ComplexFibreFiniteFramePartition where
  frames : Finset (ComplexFibreLineFrameChartIndex C σ L)
  cover : ∀ p : ComplexRationalPoint C σ, ∃ i ∈ frames,
    p ∈ (complexFibreLineFrameChart C σ hSmooth L i).source
  weight : frames → ComplexRationalPoint C σ → ℝ
  smooth : ∀ i, ComplexFibreFrameSmoothWeight C σ hSmooth L (weight i)
  nonneg : ∀ i p, 0 ≤ weight i p
  sum_one : ∀ p, ∑ i, weight i p = 1
  support : ∀ i, tsupport (weight i) ⊆
    (complexFibreLineFrameChart C σ hSmooth L i.val).source

/-- The finite partition is constructed from rank one, compactness, and the
proved real smooth structure, with topological support inside each frame chart. -/
theorem complexFibre_exists_finite_frame_partition (hL : LocallyRankOne L) :
    Nonempty (ComplexFibreFiniteFramePartition C σ hSmooth L) := by
  classical
  obtain ⟨s, hs⟩ := complexFibre_exists_finite_frame_cover C σ hSmooth L hL
  let U : s → Opens (ComplexRationalPoint C σ) := fun i =>
    ⟨(complexFibreLineFrameChart C σ hSmooth L i.val).source,
      (complexFibreLineFrameChart C σ hSmooth L i.val).open_source⟩
  have hU : (⨆ i, U i) = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨i, hi, hp⟩ := hs p
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hp⟩
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C σ hSmooth U hU
  refine ⟨⟨s, hs, fun i => ρ i, ?_, ρ.nonneg, ?_, hρ⟩⟩
  · intro i j
    exact complexFibre_contMDiff_frame_pullback C σ hSmooth L (ρ i) (ρ i).contMDiff j
  · intro p
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ p)

/-- A fixed choice from the constructed finite subordinate partition. -/
def complexFibreFiniteFramePartition (hL : LocallyRankOne L) :
    ComplexFibreFiniteFramePartition C σ hSmooth L :=
  Classical.choice (complexFibre_exists_finite_frame_partition C σ hSmooth L hL)

end ArithCoh.Archimedean
