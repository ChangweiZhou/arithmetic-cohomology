module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckAnalyticOverlap
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# The preimage of an ORIGINAL neck-coordinate open is an open saturated set

This is the first exact source for the final G1C-2 neck-homeomorphism gate.
A mere continuous injective map from an open subset of ℂ to a
Hausdorff quotient is not automatically a homeomorphism.

Let W be an actual OPEN complex set of neck coordinates, with
  W ⊆ {z≠0, z∈chart_plus.target, t/z∈chart_minus.target}.
Its ORIGINAL sewn-boundary inverse image is the disjoint sum of:
 (a) positive ORIGINAL cut points p in the marked chart source
     whose genuine chart coordinate chart_plus(p) lies in W;
 (b) negative ORIGINAL cut points q in the marked chart source
     whose genuine reciprocal coordinate t/chart_minus(q) lies in W.

These slices are proved OPEN in the existing actual cut-curve
topologies. The second one uses the holomorphic reciprocal map
away from its genuine pole, rather than a free model coordinate.

On original paired physical seam points
  z_plus = r exp(iθ), z_minus = r exp(i(arg(t)-θ))
the two slice-membership tests are EXACTLY equivalent because
t/z_minus=z_plus. Consequently the original slice union
is saturated under the TRUE generated seam equivalence:
an entire equivalence class belongs or does not belong.

This is a real geometric proof about ORIGINAL marked compact
curves and their exact cut-and-sewn quotient; it does not
postulate a topological embedding or an analytic atlas.

The subsequent source identifies this saturated set with
the actual neckPoint image and derives its quotient openness.

SOURCE ONLY, no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance positiveSliceOriginalTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance negativeSliceOriginalTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- Actual positive original cut-curve points which belong to
the original marked chart and whose genuine coordinate lies in W. -/
def OriginalBalancedCutPlumbing.positiveNeckSlice
    (W : Set ℂ) : Set pl.plus.CutPoint :=
  {p | p.val ∈ pl.plus.originalChart.source ∧
       pl.plus.originalChart p.val ∈ W}

/-- Actual negative original cut-curve points, encoded in the
SAME positive coordinate via the TRUE reciprocal t/z_minus. -/
def OriginalBalancedCutPlumbing.negativeNeckSlice
    (W : Set ℂ) : Set pl.minus.CutPoint :=
  {q | q.val ∈ pl.minus.originalChart.source ∧
       pl.minus.originalChart q.val ≠ 0 ∧
       pl.t / pl.minus.originalChart q.val ∈ W}

/-- Actual ORIGINAL positive/negative cut-surface union whose
saturation is the true image of an open coordinate subset
under the previously constructed neckPoint map. -/
def OriginalBalancedCutPlumbing.neckSliceUnion
    (W : Set ℂ) : Set pl.Preglued :=
  {x | match x with
    | .inl p => p ∈ pl.positiveNeckSlice W
    | .inr q => q ∈ pl.negativeNeckSlice W}

/-- Positive original cut chart slice is open whenever W is,
using the ORIGINAL open partial homeomorphism on complex points. -/
theorem OriginalBalancedCutPlumbing.positiveNeckSlice_isOpen
    (W : Set ℂ) (hW : IsOpen W) :
    IsOpen (pl.positiveNeckSlice W) := by
  have hChart : IsOpen
      (pl.plus.originalChart.source ∩
        pl.plus.originalChart ⁻¹' W) :=
    pl.plus.originalChart.isOpen_inter_preimage hW
  exact hChart.preimage continuous_subtype_val

/-- Nonzero original minus chart coordinates whose TRUE reciprocal
lies in W form an OPEN set of ℂ. The inversion pole is excluded. -/
theorem OriginalBalancedCutPlumbing.minusReciprocalSlice_isOpen
    (W : Set ℂ) (hW : IsOpen W) :
    IsOpen {w : ℂ | w ≠ 0 ∧ pl.t/w ∈ W} := by
  have hOpen : IsOpen ({w : ℂ | w ≠ 0}) :=
    (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  have hCont :
      ContinuousOn (fun w : ℂ => pl.t/w) {w : ℂ | w ≠ 0} := by
    intro w hw
    exact (continuousAt_const.div continuousAt_id hw).continuousWithinAt
  simpa only [Set.mem_setOf_eq, Set.mem_inter_iff,
    Set.mem_preimage] using
    hCont.isOpen_inter_preimage hOpen hW

/-- Negative original cut chart slice is also OPEN in the
actual original curve topology. The proof is not a free
continuity assumption about a t-indexed boundary isometry. -/
theorem OriginalBalancedCutPlumbing.negativeNeckSlice_isOpen
    (W : Set ℂ) (hW : IsOpen W) :
    IsOpen (pl.negativeNeckSlice W) := by
  let V : Set ℂ := {w : ℂ | w ≠ 0 ∧ pl.t/w ∈ W}
  have hV : IsOpen V :=
    pl.minusReciprocalSlice_isOpen W hW
  have hChart : IsOpen
      (pl.minus.originalChart.source ∩
        pl.minus.originalChart ⁻¹' V) :=
    pl.minus.originalChart.isOpen_inter_preimage hV
  exact hChart.preimage continuous_subtype_val

/-- The COMPLETE actual preglued positive/negative neck
slices are OPEN in the disjoint sum of the two original
compact cut curve subspace topologies. -/
theorem OriginalBalancedCutPlumbing.neckSliceUnion_isOpen
    (W : Set ℂ) (hW : IsOpen W) :
    IsOpen (pl.neckSliceUnion W) := by
  rw [isOpen_sum_iff]
  exact ⟨pl.positiveNeckSlice_isOpen W hW,
    pl.negativeNeckSlice_isOpen W hW⟩

/-- The two ORIGINAL marked compact-curve seam representatives
satisfy exactly the SAME W-neighborhood membership condition.
It is not enough to know the quotient merely identifies the
points: this theorem proves the saturation of the actual
original chart-open subsets that will be projected. -/
theorem OriginalBalancedCutPlumbing.neckSlice_seam_iff
    (W : Set ℂ) (theta : ℝ) :
    (Sum.inl (pl.plus.seamPoint theta) : pl.Preglued) ∈
        pl.neckSliceUnion W ↔
    (Sum.inr (pl.minus.seamPoint (pl.t.arg-theta)) :
        pl.Preglued) ∈ pl.neckSliceUnion W := by
  have hp := (pl.plus.seamPoint_source_and_radius theta).1
  have hm := (pl.minus.seamPoint_source_and_radius
    (pl.t.arg-theta)).1
  have hwNonzero : circlePoint (Real.exp a)
      (pl.t.arg-theta) ≠ 0 := by
    intro h
    have hNorm := circlePoint_norm (Real.exp a)
      (pl.t.arg-theta) (Real.exp_pos a).le
    rw [h, norm_zero] at hNorm
    exact (ne_of_gt (Real.exp_pos a)) hNorm.symm
  change
    ((pl.plus.seamPoint theta).val ∈
        pl.plus.originalChart.source ∧
      pl.plus.originalChart
        (pl.plus.seamPoint theta).val ∈ W) ↔
    ((pl.minus.seamPoint (pl.t.arg-theta)).val ∈
        pl.minus.originalChart.source ∧
      pl.minus.originalChart
        (pl.minus.seamPoint (pl.t.arg-theta)).val ≠ 0 ∧
      pl.t / pl.minus.originalChart
        (pl.minus.seamPoint (pl.t.arg-theta)).val ∈ W)
  rw [pl.plus.seamPoint_chart, pl.minus.seamPoint_chart,
    ← pl.plusCircle_eq_div theta]
  simp only [hp, hm, hwNonzero, true_and]

/-- Membership in the original PREGLUED open slice is invariant
under EVERY TRUE basic physical seam generator, in both directions. -/
theorem OriginalBalancedCutPlumbing.neckSlice_seam_invariant
    (W : Set ℂ) (x y : pl.Preglued)
    (hrel : pl.seamRelation x y) :
    x ∈ pl.neckSliceUnion W ↔ y ∈ pl.neckSliceUnion W := by
  cases x with
  | inl p =>
    cases y with
    | inl q => exact False.elim hrel
    | inr q =>
      obtain ⟨theta,hp,hq⟩ := hrel
      subst p
      subst q
      exact pl.neckSlice_seam_iff W theta
  | inr q =>
    cases y with
    | inl p =>
      obtain ⟨theta,hp,hq⟩ := hrel
      subst p
      subst q
      exact (pl.neckSlice_seam_iff W theta).symm
    | inr q' => exact False.elim hrel

/-- Because the actual generated equivalence is EXACTLY
equality or one physical original seam generator, the open
original curve slice is SATURATED under the full relation.
No abstract saturated-open premise is introduced. -/
theorem OriginalBalancedCutPlumbing.neckSlice_equivalence_invariant
    (W : Set ℂ) (x y : pl.Preglued)
    (heq : Relation.EqvGen pl.seamRelation x y) :
    x ∈ pl.neckSliceUnion W ↔
      y ∈ pl.neckSliceUnion W := by
  have hClass := (pl.generated_seam_iff_eq_or_rel x y).mp heq
  rcases hClass with h | h
  · subst y
    rfl
  · exact pl.neckSlice_seam_invariant W x y h

/-- For EVERY actual chart-open subset W of complex neck
coordinates, the full quotient preimage of its original
cut-surface slice image is precisely that same original
open slice. This is the exact SATURATION endpoint. -/
theorem OriginalBalancedCutPlumbing.neckSlice_quotient_preimage
    (W : Set ℂ) :
    (fun x : pl.Preglued =>
      (Quot.mk pl.seamRelation x : pl.CutGlued)) ⁻¹'
        ((fun x : pl.Preglued =>
          (Quot.mk pl.seamRelation x : pl.CutGlued)) ''
          pl.neckSliceUnion W) =
      pl.neckSliceUnion W := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (pl.neckSlice_equivalence_invariant W y x
      (Quot.exact pl.seamRelation hxy)).mp hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- The physical quotient IMAGE of any ORIGINAL positive
coordinate-open set W is open in the TRUE final topology
provided both original cut-curve chart slices are used.
This is NOT an open-mapping assumption about neckPoint;
it is derived from the actual saturated original curve opens. -/
theorem OriginalBalancedCutPlumbing.neckSlice_quotient_image_isOpen
    (W : Set ℂ) (hW : IsOpen W) :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    IsOpen ((fun x : pl.Preglued =>
      (Quot.mk pl.seamRelation x : pl.CutGlued)) ''
        pl.neckSliceUnion W) := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  apply (isOpen_coinduced).mpr
  rw [pl.neckSlice_quotient_preimage]
  exact pl.neckSliceUnion_isOpen W hW

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
