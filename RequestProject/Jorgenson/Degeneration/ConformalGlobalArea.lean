module

public import RequestProject.Jorgenson.Degeneration.ConformalSurfaceAreaOverlap
public import Mathlib.Topology.Compactness.Lindelof

/-! # Global area assembled from the original local metric measures -/

@[expose] public noncomputable section
open Set Topology MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Conformal
variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {c : ι → OpenPartialHomeomorph M ℂ}

/-- Disjointized original chart pieces assemble an actual measure on the surface. -/
def AtlasMetric.areaFromCover (A : AtlasMetric c) (q : ℕ → ι) : Measure M :=
  Measure.sum (fun n => (A.chartArea (q n)).restrict
    (disjointed (fun k => (c (q k)).source) n))

/-- The assembled measure equals the original local area on every measurable chart subset. -/
theorem AtlasMetric.areaFromCover_apply (A : AtlasMetric c) (q : ℕ → ι)
    (hq : ∀ p : M, ∃ n, p ∈ (c (q n)).source)
    (i : ι) (s : Set M) (hs : MeasurableSet s) (hsub : s ⊆ (c i).source) :
    A.areaFromCover q s = A.chartArea i s := by
  let U := fun n => (c (q n)).source
  have hm : ∀ n, MeasurableSet (disjointed U n) :=
    MeasurableSet.disjointed (fun n => (c (q n)).open_source.measurableSet)
  have hu : (⋃ n, s ∩ disjointed U n) = s := by
    rw [← inter_iUnion, iUnion_disjointed]
    ext p
    constructor
    · exact fun h => h.1
    · intro hp
      obtain ⟨n, hn⟩ := hq p
      exact ⟨hp, mem_iUnion.mpr ⟨n, hn⟩⟩
  have hd : Pairwise (fun n m => Disjoint (s ∩ disjointed U n) (s ∩ disjointed U m)) := by
    intro n m hnm
    exact (disjoint_disjointed U hnm).mono inter_subset_right inter_subset_right
  rw [AtlasMetric.areaFromCover, Measure.sum_apply _ hs]
  calc
    _ = ∑' n, A.chartArea i (s ∩ disjointed U n) := by
      apply tsum_congr
      intro n
      rw [Measure.restrict_apply hs]
      apply A.chartArea_overlap (q n) i _ (hs.inter (hm n))
      intro p hp
      exact ⟨disjointed_subset U n hp.2, hsub hp.1⟩
    _ = A.chartArea i (⋃ n, s ∩ disjointed U n) :=
      (measure_iUnion hd (fun n => hs.inter (hm n))).symm
    _ = A.chartArea i s := by rw [hu]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The original covering atlas supplies its own countable chart sequence. -/
theorem AtlasMetric.exists_countable_chart_cover [SecondCountableTopology M] [Nonempty M]
    (A : AtlasMetric c) : ∃ q : ℕ → ι, ∀ p : M, ∃ n, p ∈ (c (q n)).source := by
  classical
  have hc : (univ : Set M) ⊆ ⋃ i, (c i).source := by
    intro p _
    obtain ⟨i, hi⟩ := A.cover p
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, htc, ht⟩ := isLindelof_univ.elim_countable_subcover
    (fun i => (c i).source) (fun i => (c i).open_source) hc
  have htn : t.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty M›
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ p))
    obtain ⟨hit, _⟩ := mem_iUnion.mp hi
    exact ⟨i, hit⟩
  letI : Countable t := htc.to_subtype
  letI : Nonempty t := htn.to_subtype
  obtain ⟨q, hq⟩ := exists_surjective_nat t
  refine ⟨fun n => (q n).val, ?_⟩
  intro p
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ p))
  obtain ⟨hit, hp⟩ := mem_iUnion.mp hi
  obtain ⟨n, hn⟩ := hq ⟨i, hit⟩
  exact ⟨n, by simpa only [hn] using hp⟩

/-- Global native surface area constructed from the SAME original metric atlas. -/
def AtlasMetric.area [SecondCountableTopology M] [Nonempty M] (A : AtlasMetric c) : Measure M :=
  A.areaFromCover (Classical.choose A.exists_countable_chart_cover)

theorem AtlasMetric.area_apply [SecondCountableTopology M] [Nonempty M]
    (A : AtlasMetric c) (i : ι) (s : Set M) (hs : MeasurableSet s)
    (hsub : s ⊆ (c i).source) : A.area s = A.chartArea i s :=
  A.areaFromCover_apply _ (Classical.choose_spec A.exists_countable_chart_cover) i s hs hsub

/-- The local chart restriction law uniquely determines global native area. -/
theorem AtlasMetric.area_unique [SecondCountableTopology M] [Nonempty M]
    (A : AtlasMetric c) (μ : Measure M)
    (hμ : ∀ i s, MeasurableSet s → s ⊆ (c i).source → μ s = A.chartArea i s) :
    μ = A.area := by
  obtain ⟨q, hq⟩ := A.exists_countable_chart_cover
  let U := fun n => (c (q n)).source
  have hm : ∀ n, MeasurableSet (disjointed U n) :=
    MeasurableSet.disjointed (fun n => (c (q n)).open_source.measurableSet)
  ext s hs
  have hu : (⋃ n, s ∩ disjointed U n) = s := by
    rw [← inter_iUnion, iUnion_disjointed]
    ext p
    constructor
    · exact fun h => h.1
    · intro hp
      obtain ⟨n, hn⟩ := hq p
      exact ⟨hp, mem_iUnion.mpr ⟨n, hn⟩⟩
  have hd : Pairwise (fun n m => Disjoint (s ∩ disjointed U n) (s ∩ disjointed U m)) := by
    intro n m hnm
    exact (disjoint_disjointed U hnm).mono inter_subset_right inter_subset_right
  calc
    μ s = μ (⋃ n, s ∩ disjointed U n) := congrArg μ hu.symm
    _ = ∑' n, μ (s ∩ disjointed U n) := measure_iUnion hd (fun n => hs.inter (hm n))
    _ = ∑' n, A.area (s ∩ disjointed U n) := by
      apply tsum_congr
      intro n
      have hsub : s ∩ disjointed U n ⊆ (c (q n)).source :=
        inter_subset_right.trans (disjointed_subset U n)
      rw [hμ (q n) _ (hs.inter (hm n)) hsub,
        A.area_apply (q n) _ (hs.inter (hm n)) hsub]
    _ = A.area (⋃ n, s ∩ disjointed U n) :=
      (measure_iUnion hd (fun n => hs.inter (hm n))).symm
    _ = A.area s := congrArg A.area hu

/-- The global area does not depend on the selected countable subcover or its ordering. -/
theorem AtlasMetric.areaFromCover_eq_area [SecondCountableTopology M] [Nonempty M]
    (A : AtlasMetric c) (q : ℕ → ι) (hq : ∀ p : M, ∃ n, p ∈ (c (q n)).source) :
    A.areaFromCover q = A.area := by
  apply A.area_unique
  exact fun i s hs hsub => A.areaFromCover_apply q hq i s hs hsub

end ArithCoh.Jorgenson.Degeneration.Conformal
