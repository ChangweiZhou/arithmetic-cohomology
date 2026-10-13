module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskNodeClosedSectorRawSections
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing

set_option autoImplicit false

/-!
# THE TWO CLOSED-HALF ORIGINAL RAW SECTIONS SEW TO THE SAME ACTUAL zw=t NODE POINT

The previous file divides the genuine original analytic node Ω into
two CLOSED subsets |w|≤|z| and |z|≤|w|. Each is mapped continuously
to the SAME full-disk original moving-cut raw carrier using the
appropriate unchanged old compact projective curve marked inverse
chart. These maps are defined at t=0 and do NOT falsely assign
points of the negative axis to the original positive branch.

This module proves the necessary physical point comparison:
  fullRawSewing(nodePositiveSectorRaw(z,w))
       = centralLocalIntoExtended(z,w)   on |w|≤|z|;
  fullRawSewing(nodeNegativeSectorRaw(z,w))
       = centralLocalIntoExtended(z,w)   on |z|≤|w|.

First, on the positive sector, the old moving cut's physical
reciprocal R(t,z) defined in earlier sources equals w EXACTLY,
since t=zw and the wedge forces both t and w to vanish if z=0.
On the negative sector, R(t,w) equals z EXACTLY, for the same
physical reason. Both statements include the central node.

Second, each continuous half-sector raw map factors through
the ALREADY CONSTRUCTED original marked RAW node source
`FullPlusRawNode` or `FullMinusRawNode`, whose true coordinate
map was proved to land in Ω and whose actual physical sewn image
was proved exactly equal to `centralLocalIntoExtended`.

The half-sector sections therefore map every node coordinate to
the SAME original sewn point via the actual physical fullRawSewing.
No abstract analytic sheaf or quotient-topology identification is
assumed. The source also works on the moving physical balanced
seam, where the positive and negative sections become two raw
points identified by the real original reciprocal sewing.

These are the exact raw-section identities needed to recover
the quotient topology on the corrected node chart: openness
of the raw preimage of a sewn subset pulls back to openness
on each CLOSED sector, and the finite closed-sector cover
then yields openness on the entire analytic node Ω.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance sectionPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance sectionMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The original physical reciprocal t/z on the POSITIVE
closed half of Ω equals the ACTUAL minus node coordinate w,
including z=0 at the original marked central node. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSector_reciprocal
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    originalRawExtendedReciprocal
        (v.val.val.1*v.val.val.2,v.val.val.1) =
      v.val.val.2 := by
  by_cases hz : v.val.val.1 = 0
  · have hwN : ‖v.val.val.2‖ ≤ 0 := by
      simpa only [hz,norm_zero] using v.property
    have hw : v.val.val.2 = 0 :=
      norm_eq_zero.mp (le_antisymm hwN (norm_nonneg _))
    simp [originalRawExtendedReciprocal,hz,hw]
  · rw [originalRawExtendedReciprocal,if_neg hz]
    rw [mul_comm]
    exact mul_div_cancel_left₀ _ hz

/-- On the independently original NEGATIVE closed half, the
true reciprocal t/w equals the actual positive node variable z,
including w=0 at the common original central marked node. -/
theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSector_reciprocal
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    originalRawExtendedReciprocal
        (v.val.val.1*v.val.val.2,v.val.val.2) =
      v.val.val.1 := by
  by_cases hw : v.val.val.2 = 0
  · have hzN : ‖v.val.val.1‖ ≤ 0 := by
      simpa only [hw,norm_zero] using v.property
    have hz : v.val.val.1 = 0 :=
      norm_eq_zero.mp (le_antisymm hzN (norm_nonneg _))
    simp [originalRawExtendedReciprocal,hw,hz]
  · rw [originalRawExtendedReciprocal,if_neg hw]
    exact mul_div_cancel_left₀ _ hw

/-- The positive CLOSED-HALF raw section factors through the
EXISTING original positive physically retained raw node source.
Its true old marked chart value is literally z. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodePositiveSectorToMarkedRaw
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    P.FullPlusRawNode := by
  let t : P.FullParameter :=
    ⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩
  let p := P.plus.originalChart.symm v.val.val.1
  have hTarget : v.val.val.1 ∈ P.plus.originalChart.target :=
    P.centralPlusCoordinate_mem_target
      ⟨v.val.val.1,v.val.property.1⟩
  have hSource : p ∈ P.plus.originalChart.source :=
    P.plus.originalChart.map_target hTarget
  have hChartValue : P.plus.originalChart p = v.val.val.1 :=
    P.plus.originalChart.right_inv hTarget
  have hOther :
      ‖originalRawExtendedReciprocal
        (t.val,P.plus.originalChart p)‖ <
        Real.exp P.minus.b := by
    rw [hChartValue]
    rw [P.nodePositiveSector_reciprocal v]
    exact v.val.property.2.1
  exact ⟨(t,p),
    ⟨P.nodePositiveSector_allowed v,hSource,
      by rw [hChartValue]; exact v.val.property.1,hOther⟩⟩

/-- The actual NEGATIVE closed-half raw section factors
through the independently original negative physically
retained marked raw source, with real old marked coordinate w. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodeNegativeSectorToMarkedRaw
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    P.FullMinusRawNode := by
  let t : P.FullParameter :=
    ⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩
  let q := P.minus.originalChart.symm v.val.val.2
  have hTarget : v.val.val.2 ∈ P.minus.originalChart.target :=
    P.centralMinusCoordinate_mem_target
      ⟨v.val.val.2,v.val.property.2.1⟩
  have hSource : q ∈ P.minus.originalChart.source :=
    P.minus.originalChart.map_target hTarget
  have hChartValue : P.minus.originalChart q = v.val.val.2 :=
    P.minus.originalChart.right_inv hTarget
  have hOther :
      ‖originalRawExtendedReciprocal
        (t.val,P.minus.originalChart q)‖ <
        Real.exp P.plus.b := by
    rw [hChartValue]
    rw [P.nodeNegativeSector_reciprocal v]
    exact v.val.property.1
  exact ⟨(t,q),
    ⟨P.nodeNegativeSector_allowed v,hSource,
      by rw [hChartValue]; exact v.val.property.2.1,hOther⟩⟩

/-- The positive sector real raw map is exactly the previously
proved ORIGINAL marked raw node source inclusion. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSectorRaw_factor
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    P.nodePositiveSectorRaw v =
      P.fullPlusRawNodeIntoRaw
        (P.nodePositiveSectorToMarkedRaw v) := by
  apply Subtype.ext
  rfl

theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSectorRaw_factor
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    P.nodeNegativeSectorRaw v =
      P.fullMinusRawNodeIntoRaw
        (P.nodeNegativeSectorToMarkedRaw v) := by
  apply Subtype.ext
  rfl

/-- The original positive marked raw source's continuous node
coordinates recover EXACTLY the starting actual (z,w) node
point throughout the entire true positive closed half. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSectorToMarkedRaw_coordinate
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    P.fullPlusRawNodeCoordinate
      (P.nodePositiveSectorToMarkedRaw v) = v.val := by
  apply Subtype.ext
  apply Prod.ext
  · exact P.plus.originalChart.right_inv
      (P.centralPlusCoordinate_mem_target
        ⟨v.val.val.1,v.val.property.1⟩)
  · change originalRawExtendedReciprocal
        (v.val.val.1*v.val.val.2,
         P.plus.originalChart
           (P.plus.originalChart.symm v.val.val.1)) =
        v.val.val.2
    rw [P.plus.originalChart.right_inv
      (P.centralPlusCoordinate_mem_target
        ⟨v.val.val.1,v.val.property.1⟩)]
    exact P.nodePositiveSector_reciprocal v

theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSectorToMarkedRaw_coordinate
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    P.fullMinusRawNodeCoordinate
      (P.nodeNegativeSectorToMarkedRaw v) = v.val := by
  apply Subtype.ext
  apply Prod.ext
  · change originalRawExtendedReciprocal
        (v.val.val.1*v.val.val.2,
         P.minus.originalChart
           (P.minus.originalChart.symm v.val.val.2)) =
        v.val.val.1
    rw [P.minus.originalChart.right_inv
      (P.centralMinusCoordinate_mem_target
        ⟨v.val.val.2,v.val.property.2.1⟩)]
    exact P.nodeNegativeSector_reciprocal v
  · exact P.minus.originalChart.right_inv
      (P.centralMinusCoordinate_mem_target
        ⟨v.val.val.2,v.val.property.2.1⟩)

/-- MAIN POSITIVE ORIGINAL PHYSICAL RAW SECTION IDENTITY
through the marked central node and throughout the physical
moving seam: full raw sewing gives the identical old
corrected analytic Ω node attachment point. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSectorRaw_sameSewn
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    P.fullRawSewing (P.nodePositiveSectorRaw v) =
      P.centralLocalIntoExtended v.val := by
  rw [P.nodePositiveSectorRaw_factor]
  rw [P.fullPlusRawNode_sameSewn]
  rw [P.nodePositiveSectorToMarkedRaw_coordinate]

/-- Same exact point-level physical sewing section on the
NEGATIVE original closed half of the old analytic node. -/
theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSectorRaw_sameSewn
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    P.fullRawSewing (P.nodeNegativeSectorRaw v) =
      P.centralLocalIntoExtended v.val := by
  rw [P.nodeNegativeSectorRaw_factor]
  rw [P.fullMinusRawNode_sameSewn]
  rw [P.nodeNegativeSectorToMarkedRaw_coordinate]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
