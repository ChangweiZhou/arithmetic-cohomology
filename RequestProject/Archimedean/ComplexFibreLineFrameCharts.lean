module

public import RequestProject.Archimedean.ComplexFibreLineTransitions
public import RequestProject.Archimedean.ComplexFibreGlobalTransitions

/-!
# Actual complex-fibre charts subordinate to algebraic line frames

The inverse image of an arbitrary algebraic open is open in the already
constructed topology of genuine complex points. This is proved by principal
neighborhoods and the actual affine point open embeddings.

A chart index consists only of a genuine center, an actual scalar frame on an
algebraic open, and membership of the center in that open. Its chart is the
literal restriction of the previously chosen global chart to the inverse
image of the frame domain. Point coverage follows from the proved local
rank-one property of `complexLine`; transition analyticity follows from the
already proved full global transitions. Neither is a field of the index.

This constructs the frame-subordinate chart cover needed for coefficient
descent. It does not identify an intrinsic analytic bundle or construct its
section spaces, differential, cohomology, or metric.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Every algebraic open pulls back to a genuine analytic open of complex
points. The proof constructs principal affine neighborhoods of each point. -/
theorem complexRationalPoint_isOpen_preimage_open
    (U : (complexFibre C σ).Opens) :
    letI := complexRationalPointTopology C σ
    IsOpen {p : ComplexRationalPoint C σ | p.val default ∈ U} := by
  letI := complexRationalPointTopology C σ
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨V, q, hq⟩ := complexRationalPoint_exists_affine C σ p
  have hpV : p.val default ∈ V.val :=
    (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ V.val p).mp
      ⟨q, hq⟩
  obtain ⟨s, hsU, hps⟩ := V.property.exists_basicOpen_le ⟨p.val default, hp⟩ hpV
  refine ⟨Set.range (ComplexFibreAffinePoint.toComplexRationalPoint C σ
      ((complexFibre C σ).basicOpen s)), ?_, ?_, ?_⟩
  · intro r hr
    exact hsU
      ((ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ
        ((complexFibre C σ).basicOpen s) r).mp hr)
  · exact (ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ
      ((complexFibre C σ).basicOpen s) (V.property.basicOpen s)).isOpen_range
  · exact (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ
      ((complexFibre C σ).basicOpen s) p).mpr hps

/-- Forgetting a genuine analytic point to its underlying scheme point is
continuous for the existing explicit topology. -/
theorem complexRationalPoint_continuous_underlyingPoint :
    letI := complexRationalPointTopology C σ
    Continuous (fun p : ComplexRationalPoint C σ => p.val default) := by
  letI := complexRationalPointTopology C σ
  apply continuous_def.mpr
  intro S hS
  exact complexRationalPoint_isOpen_preimage_open C σ ⟨S, hS⟩

/-- The data indexing a frame-subordinate chart. Analytic openness,
compatibility, and coverage are proved below, not assumed here. -/
structure ComplexFibreLineFrameChartIndex (L : C.X.Modules) where
  center : ComplexRationalPoint C σ
  frameOpen : (complexFibre C σ).Opens
  frame : ModuleTrivialOn (complexLine C σ L) frameOpen
  center_mem : center.val default ∈ frameOpen

/-- Restrict the fixed global chart at the genuine center to the actual
algebraic frame domain. The chart and inverse functions are retained literally. -/
def complexFibreLineFrameChart
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    OpenPartialHomeomorph (ComplexRationalPoint C σ) ℂ := by
  letI := complexRationalPointTopology C σ
  exact (complexFibreGlobalChartAt C σ hSmooth i.center).restrOpen
    {p : ComplexRationalPoint C σ | p.val default ∈ i.frameOpen}
    (complexRationalPoint_isOpen_preimage_open C σ i.frameOpen)

/-- The source is exactly the original chart source intersected with the
inverse image of the frame domain. -/
theorem complexFibreLineFrameChart_source
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    (complexFibreLineFrameChart C σ hSmooth L i).source =
      (complexFibreGlobalChartAt C σ hSmooth i.center).source ∩
        {p : ComplexRationalPoint C σ | p.val default ∈ i.frameOpen} := rfl

/-- The target retains only coordinates whose actual inverse lies in the frame domain. -/
theorem complexFibreLineFrameChart_target
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    (complexFibreLineFrameChart C σ hSmooth L i).target =
      (complexFibreGlobalChartAt C σ hSmooth i.center).target ∩
        {z : ℂ | ((complexFibreGlobalChartAt C σ hSmooth i.center).symm z).val default ∈
          i.frameOpen} := rfl

/-- Restriction keeps the literal coordinate function. -/
theorem complexFibreLineFrameChart_apply
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L)
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    complexFibreLineFrameChart C σ hSmooth L i p =
      complexFibreGlobalChartAt C σ hSmooth i.center p := rfl

/-- Restriction keeps the literal inverse function; its geometric use is on
the restricted target identified above. -/
theorem complexFibreLineFrameChart_symm_apply
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    (complexFibreLineFrameChart C σ hSmooth L i).symm z =
      (complexFibreGlobalChartAt C σ hSmooth i.center).symm z := rfl

/-- Every point in a chart source genuinely belongs to that chart's frame domain. -/
theorem complexFibreLineFrameChart_source_mem_frameOpen
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L)
    (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    p ∈ (complexFibreLineFrameChart C σ hSmooth L i).source →
      p.val default ∈ i.frameOpen := by
  letI := complexRationalPointTopology C σ
  exact fun hp => hp.2

/-- The inverse of every actual target coordinate belongs to the frame domain. -/
theorem complexFibreLineFrameChart_target_mem_frameOpen
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      ((complexFibreLineFrameChart C σ hSmooth L i).symm z).val default ∈
        i.frameOpen := by
  letI := complexRationalPointTopology C σ
  exact fun hz => hz.2

/-- The frame-subordinate restriction still contains its genuine center. -/
theorem complexFibreLineFrameChart_mem_source
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    i.center ∈ (complexFibreLineFrameChart C σ hSmooth L i).source := by
  letI := complexRationalPointTopology C σ
  exact ⟨complexFibreGlobalChartAt_mem_source C σ hSmooth i.center, i.center_mem⟩

/-- The frame-subordinate chart retains the zero-centered coordinate convention. -/
theorem complexFibreLineFrameChart_center
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    complexFibreLineFrameChart C σ hSmooth L i i.center = 0 := by
  letI := complexRationalPointTopology C σ
  exact complexFibreGlobalChartAt_center C σ hSmooth i.center

/-- Local rank one constructs an actual frame-subordinate chart centered at
any prescribed genuine point. -/
theorem complexFibreLineFrameChart_exists_at
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (hL : LocallyRankOne L) (p : ComplexRationalPoint C σ) :
    letI := complexRationalPointTopology C σ
    ∃ i : ComplexFibreLineFrameChartIndex C σ L,
      i.center = p ∧ p ∈ (complexFibreLineFrameChart C σ hSmooth L i).source := by
  letI := complexRationalPointTopology C σ
  obtain ⟨U, hp, ⟨A⟩⟩ := complexLine_exists_scalarFrame C σ L hL p
  let i : ComplexFibreLineFrameChartIndex C σ L := ⟨p, U, A, hp⟩
  exact ⟨i, rfl, complexFibreLineFrameChart_mem_source C σ hSmooth L i⟩

/-- These actual frame-subordinate sources cover all genuine complex points. -/
theorem complexFibreLineFrameChart_sources_cover
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := complexRationalPointTopology C σ
    (⋃ i : ComplexFibreLineFrameChartIndex C σ L,
      (complexFibreLineFrameChart C σ hSmooth L i).source) = Set.univ := by
  letI := complexRationalPointTopology C σ
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨i, _, hp⟩ := complexFibreLineFrameChart_exists_at C σ hSmooth L hL p
  exact Set.mem_iUnion.mpr ⟨i, hp⟩

/-- A frame-subordinate transition has actual source contained in the source
of the corresponding full global transition. -/
theorem complexFibreLineFrameChart_transition_source_subset
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i j : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source ⊆
        ((complexFibreGlobalChartAt C σ hSmooth i.center).symm.trans
          (complexFibreGlobalChartAt C σ hSmooth j.center)).source := by
  letI := complexRationalPointTopology C σ
  intro z hz
  exact ⟨hz.1.1, hz.2.1⟩

/-- Holomorphicity on the complete frame-subordinate overlap is inherited
from the proved actual full global transition, whose function is unchanged. -/
theorem complexFibreLineFrameChart_transition_analyticOnNhd
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i j : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)
    AnalyticOnNhd ℂ T T.source := by
  letI := complexRationalPointTopology C σ
  exact (complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth
    i.center j.center).mono
      (complexFibreLineFrameChart_transition_source_subset C σ hSmooth L i j)

/-- Both directions of every actual frame-subordinate transition are
holomorphic on their respective genuine domains. -/
theorem complexFibreLineFrameChart_transition_analyticOnNhd_both
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (i j : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)
    AnalyticOnNhd ℂ T T.source ∧ AnalyticOnNhd ℂ T.symm T.target := by
  letI := complexRationalPointTopology C σ
  exact ⟨complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j,
    complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i⟩

end ArithCoh.Archimedean
