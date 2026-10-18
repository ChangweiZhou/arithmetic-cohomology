module

public import RequestProject.Archimedean.WentworthPlumbingOriginalTotalFamilyTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointHolomorphicNeck
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenSaturation
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# Joint (t,z) ORIGINAL neck slices in ONE FIXED AMBIENT pair of compact curves

The previous fixed-t sewn neck open-embedding proof identified
its physical image with open, saturated plus/minus chart slices.
At the family level, the space of original cut points has the
INDUCED topology from a single fixed parameter disk times the
unchanged original plus/minus compact complex curves.

For an ACTUAL open W subset of the joint complex coordinates
(t,z), the original parameter-dependent pre-sewing slices are:

positive original curve: original marked chart p is defined,
  (t,chart_plus(p)) belongs to W;

negative original curve: original marked chart q is nonzero,
  (t,t/chart_minus(q)) belongs to W.

They are defined on the FIXED original compact complex-curve
carriers, not a disjoint choice of auxiliary Fourier annuli.

This module proves that each of these two sets is open in the
correct fixed ambient parameter × original curve space by
continuity of the actual original marked chart on its source
and the jointly continuous holomorphic reciprocal t/w on
the nonzero target.

Their images under the canonical open embeddings into the
FIXED original ambient parameter × (plus ⊕ minus) sum are
open, and their union gives the exact original pre-sewing
family neck slice.

At an individual noncentral parameter t the slice is EXACTLY
the old original one-fibre `pl.neckSliceUnion`, evaluated on
the old original compact cut spaces. This last equality
allows us to reuse the fixed-fibre genuine seam saturation
without postulating a new total-space equivalence relation.

This is a genuine family-level topological producer, not a
declaration of a holomorphic total-family atlas.

SOURCE ONLY. No Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance jointSlicesPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointSlicesMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Actual original family open set on the FIXED plus
compact complex curve, before restricting to the moving
original cut |chart_plus(p)|>=sqrt(|t|). -/
def OriginalFixedTwoCurvePlumbing.jointPositiveAmbientSlice
    (W : Set (ℂ × ℂ)) :
    Set (P.Parameter × ComplexRationalPoint P.plus.C σ) :=
  {x | x.2 ∈ P.plus.originalChart.source ∧
    (x.1.val,P.plus.originalChart x.2) ∈ W}

/-- Actual original family open set on the FIXED minus
compact curve, with z=t/w expressed in the same common
positive complex-neck coordinate and actual t. -/
def OriginalFixedTwoCurvePlumbing.jointNegativeAmbientSlice
    (W : Set (ℂ × ℂ)) :
    Set (P.Parameter × ComplexRationalPoint P.minus.C σ) :=
  {x | x.2 ∈ P.minus.originalChart.source ∧
    P.minus.originalChart x.2 ≠ 0 ∧
    (x.1.val,x.1.val/P.minus.originalChart x.2) ∈ W}

/-- The original plus marked chart defines a continuous
TWO-VARIABLE (t,p) to (t,z_plus) coordinate change ON its
actual fixed original curve chart-source product. -/
theorem OriginalFixedTwoCurvePlumbing.jointPlus_chartContinuousOn :
    ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.plus.C σ =>
        (x.1.val,P.plus.originalChart x.2))
      {x | x.2 ∈ P.plus.originalChart.source} := by
  let S : Set (P.Parameter × ComplexRationalPoint P.plus.C σ) :=
    {x | x.2 ∈ P.plus.originalChart.source}
  have ht : ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.plus.C σ =>
        x.1.val) S :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hz : ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.plus.C σ =>
        P.plus.originalChart x.2) S :=
    P.plus.originalChart.continuousOn.comp
      continuous_snd.continuousOn
      (fun x hx => hx)
  exact ht.prodMk hz

/-- The original plus family chart slice is OPEN in the
unchanged complex parameter × ORIGINAL projective fibre
topology. The original marked inverse-chart source
openness is essential, not inferred from a global chart
function that is arbitrary outside its partial domain. -/
theorem OriginalFixedTwoCurvePlumbing.jointPositiveAmbientSlice_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    IsOpen (P.jointPositiveAmbientSlice W) := by
  let S : Set (P.Parameter × ComplexRationalPoint P.plus.C σ) :=
    {x | x.2 ∈ P.plus.originalChart.source}
  have hS : IsOpen S :=
    P.plus.originalChart.open_source.preimage continuous_snd
  have hV : IsOpen
      (S ∩ (fun x : P.Parameter × ComplexRationalPoint P.plus.C σ =>
        (x.1.val,P.plus.originalChart x.2)) ⁻¹' W) :=
    P.jointPlus_chartContinuousOn.isOpen_inter_preimage hS hW
  exact hV

/-- Joint continuity of the actual original reciprocal
(t,w) -> (t,t/w) wherever the negative original marked
chart coordinate w is nonzero. The t dependence is
continuous IN THE SAME COMPLEX PARAMETER, not pointwise
in a new unrelated smoothing parameter. -/
theorem OriginalFixedTwoCurvePlumbing.jointMinus_chartContinuousOn :
    ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.minus.C σ =>
        (x.1.val,x.1.val/P.minus.originalChart x.2))
      {x | x.2 ∈ P.minus.originalChart.source ∧
        P.minus.originalChart x.2 ≠ 0} := by
  let S : Set (P.Parameter × ComplexRationalPoint P.minus.C σ) :=
    {x | x.2 ∈ P.minus.originalChart.source ∧
      P.minus.originalChart x.2 ≠ 0}
  have hT : ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.minus.C σ =>
        x.1.val) S :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hMarked : ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.minus.C σ =>
        P.minus.originalChart x.2) S :=
    (P.minus.originalChart.continuousOn.comp
      continuous_snd.continuousOn
      (fun x hx => hx.1)).mono (fun x hx => hx)
  have hRecip : ContinuousOn
      (fun x : P.Parameter × ComplexRationalPoint P.minus.C σ =>
        x.1.val/P.minus.originalChart x.2) S :=
    hT.div hMarked (fun x hx => hx.2)
  exact hT.prodMk hRecip

/-- The actual minus original curve joint neck slice is
OPEN in the fixed parameter × ORIGINAL negative compact
curve topology, including the true t/w complex pole
exclusion. -/
theorem OriginalFixedTwoCurvePlumbing.jointNegativeAmbientSlice_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    IsOpen (P.jointNegativeAmbientSlice W) := by
  let S : Set (P.Parameter × ComplexRationalPoint P.minus.C σ) :=
    {x | x.2 ∈ P.minus.originalChart.source ∧
      P.minus.originalChart x.2 ≠ 0}
  have hSource : IsOpen S := by
    have hWnonzero : IsOpen ({w : ℂ | w ≠ 0}) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
    have hG : IsOpen
        (P.minus.originalChart.source ∩
          P.minus.originalChart ⁻¹' {w : ℂ | w ≠ 0}) :=
      P.minus.originalChart.isOpen_inter_preimage hWnonzero
    exact hG.preimage continuous_snd
  exact P.jointMinus_chartContinuousOn.isOpen_inter_preimage
    hSource hW

/-- Original fixed-ambient positive inclusion (t,p) ↦
(t,Sum.inl p) is an OPEN embedding: the underlying p is
a point of the already accepted ORIGINAL plus curve. -/
def OriginalFixedTwoCurvePlumbing.ambientPlusInclusion :
    (P.Parameter × ComplexRationalPoint P.plus.C σ) →
      P.FixedAmbient :=
  fun x => (x.1,Sum.inl x.2)

/-- The independent original fixed-ambient minus inclusion
preserves the very same true complex parameter t. -/
def OriginalFixedTwoCurvePlumbing.ambientMinusInclusion :
    (P.Parameter × ComplexRationalPoint P.minus.C σ) →
      P.FixedAmbient :=
  fun x => (x.1,Sum.inr x.2)

/-- Both original fixed-surface inclusions are open maps.
This is an actual property of product/sum topologies, not
an assumed openness of the parameter-dependent SEWING
quotient map (which need not be open on arbitrary subsets). -/
theorem OriginalFixedTwoCurvePlumbing.ambientPlus_isOpenMap :
    IsOpenMap P.ambientPlusInclusion :=
  IsOpenMap.id.prodMap isOpenMap_inl

theorem OriginalFixedTwoCurvePlumbing.ambientMinus_isOpenMap :
    IsOpenMap P.ambientMinusInclusion :=
  IsOpenMap.id.prodMap isOpenMap_inr

/-- The complete original joint family neck region in
ONE FIXED ambient pair of complex curves is the union
of the two separately proved open marked-chart slices. -/
def OriginalFixedTwoCurvePlumbing.jointFixedAmbientSlice
    (W : Set (ℂ × ℂ)) : Set P.FixedAmbient :=
  (P.ambientPlusInclusion '' P.jointPositiveAmbientSlice W) ∪
  (P.ambientMinusInclusion '' P.jointNegativeAmbientSlice W)

/-- Openness of the entire original joint neck region
BEFORE physical sewing. This is a direct actual chart
continuity theorem on the FIXED original surfaces. -/
theorem OriginalFixedTwoCurvePlumbing.jointFixedAmbientSlice_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    IsOpen (P.jointFixedAmbientSlice W) :=
  (P.ambientPlus_isOpenMap _
    (P.jointPositiveAmbientSlice_isOpen W hW)).union
    (P.ambientMinus_isOpenMap _
      (P.jointNegativeAmbientSlice_isOpen W hW))

/-- The moving-cut original prequotient neck slice is
literally the inverse image of the OPEN subset in
the FIXED ambient original complex-fibre product. -/
def OriginalFixedTwoCurvePlumbing.jointRawNeckSlice
    (W : Set (ℂ × ℂ)) : Set P.TotalPreglued :=
  P.totalRawFixedCoordinates ⁻¹' P.jointFixedAmbientSlice W

/-- The moving-cut original pre-sewing collar is OPEN
in the genuinely JOINT t-dependent induced original
complex-curve topology. It is not a fibrewise topology
claim improperly upgraded by parameter substitution. -/
theorem OriginalFixedTwoCurvePlumbing.jointRawNeckSlice_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    IsOpen (P.jointRawNeckSlice W) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  exact (P.jointFixedAmbientSlice_isOpen W hW).preimage
    continuous_induced_dom

/-- Restriction of the SAME two-variable original coordinate
set W to the ACTUAL noncentral fibre parameter t. -/
def OriginalFixedTwoCurvePlumbing.jointSliceAt
    (W : Set (ℂ × ℂ)) (t : P.Parameter) : Set ℂ :=
  {z | (t.val,z) ∈ W}

/-- The open moving-parameter original neck slice restricts
to EXACTLY the ALREADY CONSTRUCTED original fixed-t two-cap
slice, with each cap recut from ONE fixed original curve.
No additional t-dependent geometric circle model is chosen. -/
theorem OriginalFixedTwoCurvePlumbing.jointRawNeckSlice_fibre
    (W : Set (ℂ × ℂ)) (t : P.Parameter)
    (u : (P.fibreData t.val t.property).Preglued) :
    (⟨t,u⟩ : P.TotalPreglued) ∈ P.jointRawNeckSlice W ↔
      u ∈ (P.fibreData t.val t.property).neckSliceUnion
        (P.jointSliceAt W t) := by
  cases u with
  | inl p =>
    simp [OriginalFixedTwoCurvePlumbing.jointRawNeckSlice,
      OriginalFixedTwoCurvePlumbing.jointFixedAmbientSlice,
      OriginalFixedTwoCurvePlumbing.jointPositiveAmbientSlice,
      OriginalFixedTwoCurvePlumbing.jointNegativeAmbientSlice,
      OriginalFixedTwoCurvePlumbing.jointSliceAt,
      OriginalBalancedCutPlumbing.neckSliceUnion,
      OriginalBalancedCutPlumbing.positiveNeckSlice,
      OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates,
      OriginalFixedTwoCurvePlumbing.ambientPlusInclusion,
      OriginalFixedTwoCurvePlumbing.ambientMinusInclusion]
  | inr q =>
    simp [OriginalFixedTwoCurvePlumbing.jointRawNeckSlice,
      OriginalFixedTwoCurvePlumbing.jointFixedAmbientSlice,
      OriginalFixedTwoCurvePlumbing.jointPositiveAmbientSlice,
      OriginalFixedTwoCurvePlumbing.jointNegativeAmbientSlice,
      OriginalFixedTwoCurvePlumbing.jointSliceAt,
      OriginalBalancedCutPlumbing.neckSliceUnion,
      OriginalBalancedCutPlumbing.negativeNeckSlice,
      OriginalFixedTwoCurvePlumbing.totalRawFixedCoordinates,
      OriginalFixedTwoCurvePlumbing.ambientPlusInclusion,
      OriginalFixedTwoCurvePlumbing.ambientMinusInclusion]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
