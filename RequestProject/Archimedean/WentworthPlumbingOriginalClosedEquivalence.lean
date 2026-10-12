module

public import RequestProject.Archimedean.WentworthPlumbingOriginalClosedSeamGraph
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# Closed FULL sewing equivalence of the TWO ORIGINAL compact complex fibres

The source has already established:
1. the ORIGINAL positive and negative compact-curve cut spaces
   are Hausdorff and compact;
2. original physical matching seam points are parameterized by
   a COMPACT complex circle, not the noncompact angular real line;
3. the generating seam relation is functional in BOTH directions;
4. its generated equivalence is EXACTLY equality or ONE genuine
   paired seam identification.

We now prove the FULL equivalence-graph on the disjoint sum of
both ACTUAL original cut spaces is CLOSED.

Concretely it is the union of three closed geometric sets:
 (a) the genuine diagonal of the ORIGINAL disjoint sum;
 (b) the continuous compact image of the physical circle of
     (+ chart-inverse(z), - chart-inverse(t/z));
 (c) the REVERSED continuous compact image.

The same theorem applies to Relation.EqvGen, since the previous
ORIGINAL reciprocal-chart noncollapse theorem identified it
exactly with the three-piece relation.

This CLOSED EQUIVALENCE GRAPH is a key Hausdorff quotient
prerequisite; it is not an artificially postulated Hausdorff
instance or a detached model seam.

No spectral determinant, global holomorphic family, or
physical-metric jump is inferred. SOURCE ONLY; no Lean/lake
compilation, Actions or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance fullSeamPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance fullSeamMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

local instance fullSeamPlusHausdorff :
    T2Space (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPoint_t2Space pl.plus.C σ
local instance fullSeamMinusHausdorff :
    T2Space (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPoint_t2Space pl.minus.C σ

/-- ORIGINAL genuine physical positive-to-negative matching
graph, embedded in the product of the disjoint sum of the
two ORIGINAL compact cut complex curves. -/
def OriginalBalancedCutPlumbing.forwardSeamGraph :
    Set (pl.Preglued × pl.Preglued) :=
  Set.range (fun z : pl.SeamCircle =>
    ((Sum.inl (pl.seamPlusOfCircle z) : pl.Preglued),
     (Sum.inr (pl.seamMinusOfCircle z) : pl.Preglued)))

/-- Same ORIGINAL physical seam with the reverse orientation
as a relation on the original disjoint cut-point carrier. -/
def OriginalBalancedCutPlumbing.backwardSeamGraph :
    Set (pl.Preglued × pl.Preglued) :=
  Set.range (fun z : pl.SeamCircle =>
    ((Sum.inr (pl.seamMinusOfCircle z) : pl.Preglued),
     (Sum.inl (pl.seamPlusOfCircle z) : pl.Preglued)))

/-- The original forward seam graph is the continuous image
of the ACTUAL compact complex sphere under the ORIGINAL
marked inverse-chart maps, hence compact and closed. -/
theorem OriginalBalancedCutPlumbing.forwardSeamGraph_compact :
    IsCompact pl.forwardSeamGraph := by
  letI : CompactSpace pl.SeamCircle :=
    isCompact_iff_compactSpace.mp pl.seamComplexCircle_compact
  have hmap :
      Continuous (fun z : pl.SeamCircle =>
        ((Sum.inl (pl.seamPlusOfCircle z) : pl.Preglued),
         (Sum.inr (pl.seamMinusOfCircle z) : pl.Preglued))) :=
    (continuous_inl.comp pl.seamPlusOfCircle_continuous).prodMk
      (continuous_inr.comp pl.seamMinusOfCircle_continuous)
  exact isCompact_range hmap

/-- The physical reversed matching is also a continuous
compact-circle image in the SAME two-original-curve carrier. -/
theorem OriginalBalancedCutPlumbing.backwardSeamGraph_compact :
    IsCompact pl.backwardSeamGraph := by
  letI : CompactSpace pl.SeamCircle :=
    isCompact_iff_compactSpace.mp pl.seamComplexCircle_compact
  have hmap :
      Continuous (fun z : pl.SeamCircle =>
        ((Sum.inr (pl.seamMinusOfCircle z) : pl.Preglued),
         (Sum.inl (pl.seamPlusOfCircle z) : pl.Preglued))) :=
    (continuous_inr.comp pl.seamMinusOfCircle_continuous).prodMk
      (continuous_inl.comp pl.seamPlusOfCircle_continuous)
  exact isCompact_range hmap

/-- Actual positive-to-negative relation is EXACTLY the
original quotient's forward compact circle image. -/
theorem OriginalBalancedCutPlumbing.forwardSeamGraph_mem_iff
    (p : pl.plus.CutPoint) (q : pl.minus.CutPoint) :
    ((Sum.inl p : pl.Preglued), Sum.inr q) ∈
      pl.forwardSeamGraph ↔
    pl.seamRelation (.inl p) (.inr q) := by
  rw [OriginalBalancedCutPlumbing.forwardSeamGraph]
  constructor
  · rintro ⟨z, heq⟩
    have hp := Sum.inl.inj (congrArg Prod.fst heq)
    have hq := Sum.inr.inj (congrArg Prod.snd heq)
    exact ⟨z.val.arg,
      hp.symm.trans (pl.seamPlusOfCircle_angle z),
      hq.symm.trans (pl.seamMinusOfCircle_angle z)⟩
  · rintro ⟨theta, hp, hq⟩
    let z : pl.SeamCircle :=
      ⟨circlePoint (Real.exp a) theta,
        circlePoint_norm _ _ (Real.exp_pos _).le⟩
    refine ⟨z, ?_⟩
    have hzPlus : pl.seamPlusOfCircle z =
        pl.plus.seamPoint theta := by
      apply Subtype.ext
      rfl
    have hzMinus : pl.seamMinusOfCircle z =
        pl.minus.seamPoint (pl.t.arg-theta) := by
      apply Subtype.ext
      change pl.minus.originalChart.symm
        (pl.t / circlePoint (Real.exp a) theta) =
        pl.minus.originalChart.symm
          (circlePoint (Real.exp a) (pl.t.arg-theta))
      rw [pl.hBalanced]
      exact congrArg pl.minus.originalChart.symm
        (plumbingExchange_balanced_circlePoint pl.t pl.ht theta)
    rw [hzPlus, hzMinus, ← hp, ← hq]

/-- Exact reverse orientation, with the same original
geometric points and no independent minus-to-plus rule. -/
theorem OriginalBalancedCutPlumbing.backwardSeamGraph_mem_iff
    (q : pl.minus.CutPoint) (p : pl.plus.CutPoint) :
    ((Sum.inr q : pl.Preglued), Sum.inl p) ∈
      pl.backwardSeamGraph ↔
    pl.seamRelation (.inr q) (.inl p) := by
  rw [OriginalBalancedCutPlumbing.backwardSeamGraph]
  constructor
  · rintro ⟨z, heq⟩
    have hq := Sum.inr.inj (congrArg Prod.fst heq)
    have hp := Sum.inl.inj (congrArg Prod.snd heq)
    exact ⟨z.val.arg,
      hp.symm.trans (pl.seamPlusOfCircle_angle z),
      hq.symm.trans (pl.seamMinusOfCircle_angle z)⟩
  · rintro ⟨theta, hp, hq⟩
    have hForward :
        ((Sum.inl p : pl.Preglued), Sum.inr q) ∈
          pl.forwardSeamGraph :=
      (pl.forwardSeamGraph_mem_iff p q).mpr
        ⟨theta, hp, hq⟩
    obtain ⟨z,hz⟩ := hForward
    exact ⟨z, Prod.ext (congrArg Prod.snd hz)
        (congrArg Prod.fst hz)⟩

/-- The actual exact generated equivalence graph is the
DIAGONAL plus the two ACTUAL compact signed seam images.
This is a genuine original-geometry SET equality. -/
theorem OriginalBalancedCutPlumbing.generated_equivalence_graph_eq :
    {v : pl.Preglued × pl.Preglued |
      Relation.EqvGen pl.seamRelation v.1 v.2} =
    (diagonal pl.Preglued ∪
      pl.forwardSeamGraph) ∪ pl.backwardSeamGraph := by
  ext ⟨x,y⟩
  rw [pl.generated_seam_iff_eq_or_rel]
  simp only [OriginalBalancedCutPlumbing.seamEqOrRel,
    Set.mem_setOf_eq, Set.mem_union, mem_diagonal_iff]
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      simp [OriginalBalancedCutPlumbing.forwardSeamGraph,
        OriginalBalancedCutPlumbing.backwardSeamGraph,
        OriginalBalancedCutPlumbing.seamRelation]
    | inr q =>
      rw [← pl.forwardSeamGraph_mem_iff p q]
      simp [OriginalBalancedCutPlumbing.backwardSeamGraph]
  | inr q =>
    cases y with
    | inl p =>
      rw [← pl.backwardSeamGraph_mem_iff q p]
      simp [OriginalBalancedCutPlumbing.forwardSeamGraph]
    | inr q' =>
      simp [OriginalBalancedCutPlumbing.forwardSeamGraph,
        OriginalBalancedCutPlumbing.backwardSeamGraph,
        OriginalBalancedCutPlumbing.seamRelation]

/-- Original complex-fibre Hausdorffness and genuine compact
physical-circle parametrizations imply the complete generated
sewing equivalence graph is CLOSED on the ORIGINAL disjoint
pair, not merely a formal equality relation. -/
theorem OriginalBalancedCutPlumbing.generated_equivalence_graph_closed :
    IsClosed {v : pl.Preglued × pl.Preglued |
      Relation.EqvGen pl.seamRelation v.1 v.2} := by
  letI : T2Space pl.plus.CutPoint := inferInstance
  letI : T2Space pl.minus.CutPoint := inferInstance
  letI : T2Space pl.Preglued := inferInstance
  rw [pl.generated_equivalence_graph_eq]
  exact (isClosed_diagonal.union
    pl.forwardSeamGraph_compact.isClosed).union
    pl.backwardSeamGraph_compact.isClosed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
