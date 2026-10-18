module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodePlusCoreOverlapHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeMinusCoreOverlapIff
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# ACTUAL NEGATIVE ORIGINAL NODE/CORE OVERLAP: OPEN IMAGE AND CONTINUOUS t/w INVERSE

The real original negative projective compact curve uses a DIFFERENT
marked complex coordinate from the positive original curve.
Its genuine node-to-fixed-core overlap is |w|>R0 with
  (z,w) ↦ (t=zw, oldMinusMarkedChart.symm(w)).
This source proves that this REAL map is an OPEN EMBEDDING of the
negative annular node region onto an OPEN subset of the old
negative full-disk fixed exterior product.

For an original negative fixed exterior point (t,q) in its OLD
marked source write w=oldMinusMarkedChart(q). The image criterion
is precisely
  |w|<exp(b_minus) AND |t|<|w| exp(b_plus).
The missing original lower radius |w|>exp(a0)=R0 comes from q
being outside the original initial closed disk, not from a free
overlap hypothesis. In particular w≠0.

These inequalities describe an OPEN subset of the actual original
product complex topology using the pre-existing marked chart's
continuousOn theorem on its genuine open source. The inverse is
the ACTUAL holomorphic reciprocal coordinate expression
  (t,q) ↦ (z=t/w,w),
which is jointly continuous, including at t=0, since the true
negative marked coordinate is nonzero on the overlap.

Both compositions are the IDENTITY: the proofs use actual old
marked inverse-chart identities and the true old parameter t=zw.
The result is a HOMEOMORPHISM, hence an OPEN EMBEDDING into
the original negative fixed exterior full-disk product.

The positive result was separately proved and no arbitrary
symmetry identifying the two original compact curves is assumed.
Together they supply the two last necessary gluing interfaces
for the local zw=t chart in the CORRECTED five-source topology.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance negativeNodeCoreCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The TRUE old negative full-parameter core points (t,q)
occurring in the local analytic node chart: the unchanged old
negative marked chart is defined and |t/w|<exp(b_plus). -/
def OriginalFixedTwoCurvePlumbing.minusFullCoreNodeOverlap :
    Set P.ExtendedMinusCore :=
  {x | x.2.val ∈ P.minus.originalChart.source ∧
    ‖P.minus.originalChart x.2.val‖ < Real.exp P.minus.b ∧
    ‖x.1.val‖ <
      ‖P.minus.originalChart x.2.val‖ * Real.exp P.plus.b}

/-- The genuine negative marked-source region is OPEN in
the full-disk product with the unchanged original compact curve. -/
theorem OriginalFixedTwoCurvePlumbing.minusFullCoreMarkedSource_isOpen :
    IsOpen {x : P.ExtendedMinusCore |
      x.2.val ∈ P.minus.originalChart.source} := by
  exact P.minus.originalChart.open_source.preimage
    (continuous_subtype_val.comp continuous_snd)

/-- The ACTUAL original negative marked coordinate varies
jointly continuously with t on the TRUE old marked source. -/
theorem OriginalFixedTwoCurvePlumbing.minusFullCoreMarked_continuousOn :
    ContinuousOn
      (fun x : P.ExtendedMinusCore =>
        (x.1.val, P.minus.originalChart x.2.val))
      {x | x.2.val ∈ P.minus.originalChart.source} := by
  have hT : Continuous (fun x : P.ExtendedMinusCore => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous (fun x : P.ExtendedMinusCore => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hW : ContinuousOn
      (fun x : P.ExtendedMinusCore => P.minus.originalChart x.2.val)
      {x | x.2.val ∈ P.minus.originalChart.source} :=
    P.minus.originalChart.continuousOn.comp hP.continuousOn
      (fun x hx => hx)
  exact hT.continuousOn.prod hW

/-- The true negative original marked annular overlap image
is OPEN in the full-disk original negative compact-curve
product, including over the real central parameter t=0. -/
theorem OriginalFixedTwoCurvePlumbing.minusFullCoreNodeOverlap_isOpen :
    IsOpen P.minusFullCoreNodeOverlap := by
  let S : Set P.ExtendedMinusCore :=
    {x | x.2.val ∈ P.minus.originalChart.source}
  let F : P.ExtendedMinusCore → ℂ × ℂ :=
    fun x => (x.1.val, P.minus.originalChart x.2.val)
  let T : Set (ℂ × ℂ) :=
    {v | ‖v.2‖ < Real.exp P.minus.b ∧
      ‖v.1‖ < ‖v.2‖ * Real.exp P.plus.b}
  have hS : IsOpen S := P.minusFullCoreMarkedSource_isOpen
  have hF : ContinuousOn F S := P.minusFullCoreMarked_continuousOn
  have hT : IsOpen T := by
    have h1 : IsOpen {v : ℂ × ℂ | ‖v.2‖ < Real.exp P.minus.b} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have h2 : IsOpen {v : ℂ × ℂ |
        ‖v.1‖ < ‖v.2‖ * Real.exp P.plus.b} :=
      isOpen_lt (continuous_norm.comp continuous_fst)
        ((continuous_norm.comp continuous_snd).mul continuous_const)
    exact h1.inter h2
  change IsOpen (S ∩ F ⁻¹' T)
  exact hF.isOpen_inter_preimage hS hT

/-- Its actual negative marked coordinate is NONZERO,
since q is outside the initial original closed disk and
its marked-chart coordinate has |w|>R0>0. -/
theorem OriginalFixedTwoCurvePlumbing.minusFullCoreNodeOverlap_wpos
    (x : P.ExtendedMinusCore)
    (hx : x ∈ P.minusFullCoreNodeOverlap) :
    0 < ‖P.minus.originalChart x.2.val‖ :=
  (Real.exp_pos a0).trans
    (P.minusExterior_chart_norm_gt x.2.val x.2.property hx.1)

/-- The true inverse coordinate map from old full-disk NEGATIVE
core to the SAME original local smoothing node is literally
(t,q)↦(z=t/w,w), with w=oldMinusMarkedChart(q), including t=0. -/
noncomputable def OriginalFixedTwoCurvePlumbing.minusFullCoreToNode
    (x : {v : P.ExtendedMinusCore // v ∈ P.minusFullCoreNodeOverlap}) :
    {v : P.CentralNodeLocal // v ∈ P.nodeMinusCoreDomain} := by
  let t : ℂ := x.val.1.val
  let w : ℂ := P.minus.originalChart x.val.2.val
  have hwPos : 0 < ‖w‖ :=
    P.minusFullCoreNodeOverlap_wpos x.val x.property
  have hwNZ : w ≠ 0 := norm_pos_iff.mp hwPos
  have hzBound : ‖t / w‖ < Real.exp P.plus.b := by
    rw [norm_div]
    exact (div_lt_iff₀ hwPos).mpr x.property.2.2
  have hMul : (t / w) * w = t := div_mul_cancel₀ t hwNZ
  let zw : P.CentralNodeLocal :=
    ⟨(t / w,w),
      ⟨hzBound,x.property.2.1,by rw [hMul]; exact x.val.1.property⟩⟩
  exact ⟨zw,
    P.minusExterior_chart_norm_gt x.val.2.val x.val.2.property x.property.1⟩

/-- The actual reciprocal old-minus-core→node map is
jointly CONTINUOUS on its true open original overlap,
including the entire t=0 original negative axis. -/
theorem OriginalFixedTwoCurvePlumbing.minusFullCoreToNode_continuous :
    Continuous P.minusFullCoreToNode := by
  have hT : Continuous
      (fun x : {v : P.ExtendedMinusCore // v ∈ P.minusFullCoreNodeOverlap} =>
        x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hP : Continuous
      (fun x : {v : P.ExtendedMinusCore // v ∈ P.minusFullCoreNodeOverlap} =>
        x.val.2.val) :=
    continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)
  have hW : Continuous
      (fun x : {v : P.ExtendedMinusCore // v ∈ P.minusFullCoreNodeOverlap} =>
        P.minus.originalChart x.val.2.val) :=
    P.minus.originalChart.continuousOn.comp_continuous hP
      (fun x => x.property.1)
  have hWnz : ∀ x : {v : P.ExtendedMinusCore //
      v ∈ P.minusFullCoreNodeOverlap},
      P.minus.originalChart x.val.2.val ≠ 0 := by
    intro x
    exact norm_pos_iff.mp
      (P.minusFullCoreNodeOverlap_wpos x.val x.property)
  apply continuous_subtype_mk
  apply continuous_subtype_mk
  exact (hT.div hW hWnz).prodMk hW

/-- The old REAL node-to-negative-core coordinate map lands in
exactly the open ORIGINAL negative full-disk overlap region. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_mem_overlap
    (zw : {v : P.CentralNodeLocal // v ∈ P.nodeMinusCoreDomain}) :
    P.nodeMinusCoreCoordinates zw ∈ P.minusFullCoreNodeOverlap := by
  constructor
  · exact P.minus.originalChart.map_target
      (P.nodeMinusCore_w_mem_target zw.val)
  constructor
  · rw [P.nodeMinusCoreCoordinates_marked]
    exact zw.val.property.2.1
  · rw [P.nodeMinusCoreCoordinates_parameter,
      P.nodeMinusCoreCoordinates_marked,norm_mul]
    have hwpos : 0 < ‖zw.val.val.2‖ :=
      (Real.exp_pos a0).trans zw.property
    calc
      ‖zw.val.val.1‖ * ‖zw.val.val.2‖ =
          ‖zw.val.val.2‖ * ‖zw.val.val.1‖ := mul_comm _ _
      _ < ‖zw.val.val.2‖ * Real.exp P.plus.b :=
        mul_lt_mul_of_pos_left zw.val.property.1 hwpos

/-- Forward then reverse is literally the SAME old negative
projective curve point and the same noncentral/central parameter. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_inverse
    (x : {v : P.ExtendedMinusCore // v ∈ P.minusFullCoreNodeOverlap}) :
    P.nodeMinusCoreCoordinates (P.minusFullCoreToNode x) = x.val := by
  apply Prod.ext
  · apply Subtype.ext
    change
      (x.val.1.val / P.minus.originalChart x.val.2.val) *
        (P.minus.originalChart x.val.2.val) = x.val.1.val
    exact div_mul_cancel₀ _ (norm_pos_iff.mp
      (P.minusFullCoreNodeOverlap_wpos x.val x.property))
  · apply Subtype.ext
    change P.minus.originalChart.symm
      (P.minus.originalChart x.val.2.val) = x.val.2.val
    exact P.minus.originalChart.left_inv x.property.1

/-- Reverse then forward recovers the SAME original local
analytic smoothing point (z,w) including the central negative
curve branch z=0. No split into independently chosen Riemann
surfaces is needed. -/
theorem OriginalFixedTwoCurvePlumbing.minusFullCoreToNode_inverse
    (zw : {v : P.CentralNodeLocal // v ∈ P.nodeMinusCoreDomain}) :
    P.minusFullCoreToNode
      ⟨P.nodeMinusCoreCoordinates zw,
        P.nodeMinusCoreCoordinates_mem_overlap zw⟩ = zw := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change
      (zw.val.val.1 * zw.val.val.2) /
        (P.minus.originalChart
          (P.minus.originalChart.symm zw.val.val.2)) =
      zw.val.val.1
    rw [P.minus.originalChart.right_inv
      (P.nodeMinusCore_w_mem_target zw.val)]
    exact mul_div_cancel_left₀ _
      (P.nodeMinusCore_w_ne_zero zw)
  · exact P.nodeMinusCoreCoordinates_marked zw

/-- The image of the genuine negative node-to-old-core map
is EXACTLY the previously proved OPEN marked-coordinate
annulus in the SAME original negative full-disk core product. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_range_eq :
    Set.range P.nodeMinusCoreCoordinates =
      P.minusFullCoreNodeOverlap := by
  ext x
  constructor
  · rintro ⟨zw,rfl⟩
    exact P.nodeMinusCoreCoordinates_mem_overlap zw
  · intro hx
    refine ⟨P.minusFullCoreToNode ⟨x,hx⟩,?_⟩
    exact P.nodeMinusCoreCoordinates_inverse ⟨x,hx⟩

/-- The old negative projective-curve marked core annulus
and REAL complex smoothing node negative annulus are
genuinely homeomorphic in BOTH directions. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodeMinusCoreHomeomorph :
    {v : P.CentralNodeLocal // v ∈ P.nodeMinusCoreDomain} ≃ₜ
      {x : P.ExtendedMinusCore // x ∈ P.minusFullCoreNodeOverlap} where
  toEquiv := {
    toFun := fun zw => ⟨P.nodeMinusCoreCoordinates zw,
      P.nodeMinusCoreCoordinates_mem_overlap zw⟩
    invFun := P.minusFullCoreToNode
    left_inv := P.minusFullCoreToNode_inverse
    right_inv := fun x => Subtype.ext
      (P.nodeMinusCoreCoordinates_inverse x)
  }
  continuous_toFun := by
    apply continuous_subtype_mk
    exact P.nodeMinusCoreCoordinates_continuous
  continuous_invFun := P.minusFullCoreToNode_continuous

/-- SECOND corrected-family local gluing endpoint:
actual node→ORIGINAL negative full-disk core coordinate map
is an OPEN EMBEDDING onto the independently original,
genuinely OPEN marked annulus `minusFullCoreNodeOverlap`.

This is the true two-variable (z,w)↦(zw,oldChartMinus.symm w)
coordinate comparison, NOT an assumed model family. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCoreCoordinates_isOpenEmbedding :
    IsOpenEmbedding P.nodeMinusCoreCoordinates := by
  have hOpen :
      IsOpen P.minusFullCoreNodeOverlap :=
    P.minusFullCoreNodeOverlap_isOpen
  exact hOpen.isOpenEmbedding_subtypeVal.comp
    P.nodeMinusCoreHomeomorph.isOpenEmbedding

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
