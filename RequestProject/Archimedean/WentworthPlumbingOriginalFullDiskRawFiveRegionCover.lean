module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawFixedCoreOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawNoncentralHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing

set_option autoImplicit false

/-!
# FIVE ACTUAL OPEN ORIGINAL RAW REGIONS COVER THE ENTIRE FULL-DISK FAMILY

The earlier source proved that the full physical raw sewing map is
jointly continuous on the OPEN t!=0 raw stratum, and on TWO true
OPEN marked-neighborhood subsets containing the original central
marked points, via the uniform reciprocal and the physical
zw=t attachment. It also proved joint continuity on TWO true
OPEN raw fixed original curve exterior products across t=0.

This module proves those five raw regions COVER EVERY original raw
point, in ONE globally fixed compact projective two-curve family.

For t!=0 all physical retained cut points lie in the original
noncentral open raw subspace, already proved homeomorphic to the
old actual moving-cut family, with continuous sewing.

At central t=0 the full raw fibre consists of TWO complete
unchanged old projective curves. For each original plus/minus
curve point:
  * outside the ORIGINAL initial marked closed disk radius R0,
    it lies in that same old full-disk fixed exterior source;
  * inside the original initial marked closed disk R0, the
    ACTUAL old chart is defined there by the old hA cutoff;
    its coordinate satisfies |z|≤R0<exp(b_plus) (or |w|<b_minus).
    Since the physical reciprocal R(0,z) or R(0,w) equals zero,
    its other-node-coordinate bound is automatically satisfied.
    The TRUE original raw point therefore lies in the OPEN
    marked-node source built in the preceding modules.

Every branch uses the ACTUAL same full-disk curve point and t,
not an abstract copy of its fibre or an assumed smoothing atlas.
No extra geometric hypothesis is needed beyond the unchanged
original old marked chart cutoff and physical sewing.

This finishes the local topological COVER hypothesis for the
next global `Continuous P.fullRawSewing` theorem. Since all
five source maps are already proved OPEN EMBEDDINGS and the
compositions with physical sewing are jointly continuous, no
unproved stratum-pasting principle is required.

SOURCE ONLY; no Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance rawCoverPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance rawCoverMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance rawCoverTotalTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- ANY original compact positive curve point inside the INITIAL
old closed marked disk at t=0 belongs to the genuine node-marked
raw source, using its existing old marked chart inverse and
the physical zero reciprocal. -/
theorem OriginalFixedTwoCurvePlumbing.fullZero_plus_marked_covered
    (p : ComplexRationalPoint P.plus.C σ)
    (hp : p ∈ P.plus.originalClosedDisk) :
    ∃ x : P.FullPlusRawNode,
      P.fullPlusRawNodeIntoRaw x =
        P.centralPlusIntoFullRaw p := by
  obtain ⟨z,hz,hpPoint⟩ := hp
  have hTarget : z ∈ P.plus.originalChart.target := P.plus.hA hz
  have hChart : p ∈ P.plus.originalChart.source := by
    rw [← hpPoint]
    exact P.plus.originalChart.map_target hTarget
  have hNorm : ‖P.plus.originalChart p‖ ≤ Real.exp a0 := by
    rw [← hpPoint,P.plus.originalChart.right_inv hTarget]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hPlusOuter : ‖P.plus.originalChart p‖ <
      Real.exp P.plus.b :=
    hNorm.trans_lt (Real.exp_lt_exp.mpr P.plus.hab)
  have hMinusOuter :
      ‖originalRawExtendedReciprocal
        ((P.fullZero).val,P.plus.originalChart p)‖ <
        Real.exp P.minus.b := by
    rw [show (P.fullZero).val = (0 : ℂ) from rfl,
      originalRawExtendedReciprocal_zero,norm_zero]
    exact Real.exp_pos P.minus.b
  let x : P.FullPlusRawNode :=
    ⟨(P.fullZero,p),
      ⟨P.fullAllowed_centralPlus p,hChart,
        hPlusOuter,hMinusOuter⟩⟩
  exact ⟨x,rfl⟩

/-- Same ACTUAL central raw marked-source coverage on the
second unchanged original negative compact projective curve. -/
theorem OriginalFixedTwoCurvePlumbing.fullZero_minus_marked_covered
    (q : ComplexRationalPoint P.minus.C σ)
    (hq : q ∈ P.minus.originalClosedDisk) :
    ∃ x : P.FullMinusRawNode,
      P.fullMinusRawNodeIntoRaw x =
        P.centralMinusIntoFullRaw q := by
  obtain ⟨w,hw,hqPoint⟩ := hq
  have hTarget : w ∈ P.minus.originalChart.target := P.minus.hA hw
  have hChart : q ∈ P.minus.originalChart.source := by
    rw [← hqPoint]
    exact P.minus.originalChart.map_target hTarget
  have hNorm : ‖P.minus.originalChart q‖ ≤ Real.exp a0 := by
    rw [← hqPoint,P.minus.originalChart.right_inv hTarget]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  have hMinusOuter : ‖P.minus.originalChart q‖ <
      Real.exp P.minus.b :=
    hNorm.trans_lt (Real.exp_lt_exp.mpr P.minus.hab)
  have hPlusOuter :
      ‖originalRawExtendedReciprocal
        ((P.fullZero).val,P.minus.originalChart q)‖ <
        Real.exp P.plus.b := by
    rw [show (P.fullZero).val = (0 : ℂ) from rfl,
      originalRawExtendedReciprocal_zero,norm_zero]
    exact Real.exp_pos P.plus.b
  let x : P.FullMinusRawNode :=
    ⟨(P.fullZero,q),
      ⟨P.fullAllowed_centralMinus q,hChart,
        hMinusOuter,hPlusOuter⟩⟩
  exact ⟨x,rfl⟩

/-- EXACT original RAW five-way OPEN COVER, at EVERY
physical moving-cut raw point including the original
shrinking balanced seam and both old full central curves.

All five maps already have source-proved open embeddings
and their compositions with the ACTUAL raw sewing map
already have source-proved continuity. -/
theorem OriginalFixedTwoCurvePlumbing.fullRaw_five_region_cover
    (x : P.FullRawPoints) :
    (∃ r : P.TotalPreglued, P.oldRawIntoFullRaw r = x) ∨
    (∃ r : P.ExtendedPlusCore, P.fullPlusCoreIntoRaw r = x) ∨
    (∃ r : P.ExtendedMinusCore, P.fullMinusCoreIntoRaw r = x) ∨
    (∃ r : P.FullPlusRawNode, P.fullPlusRawNodeIntoRaw r = x) ∨
    (∃ r : P.FullMinusRawNode, P.fullMinusRawNodeIntoRaw r = x) := by
  obtain ⟨⟨t,side⟩,hAllowed⟩ := x
  by_cases ht : t.val ≠ 0
  · let y : P.FullRawNonzero :=
      ⟨⟨(t,side),hAllowed⟩,ht⟩
    have hInv := P.fullRawNonzero_left_inverse y
    exact Or.inl ⟨P.fullRawNonzeroIntoOld y,
      congrArg Subtype.val hInv⟩
  · have htZero : t = P.fullZero :=
      Subtype.ext (of_not_not ht)
    subst t
    cases side with
    | inl p =>
      by_cases hExt : p ∈ P.plus.originalExteriorOpen
      · let v : P.ExtendedPlusCore :=
          (P.fullZero,⟨p,hExt⟩)
        refine Or.inr (Or.inl ⟨v,?_⟩)
        rfl
      · have hDisk : p ∈ P.plus.originalClosedDisk := by
          simpa [OriginalCompactExteriorCap.originalExteriorOpen]
            using hExt
        obtain ⟨v,hVal⟩ :=
          P.fullZero_plus_marked_covered p hDisk
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v,hVal⟩)))
    | inr q =>
      by_cases hExt : q ∈ P.minus.originalExteriorOpen
      · let v : P.ExtendedMinusCore :=
          (P.fullZero,⟨q,hExt⟩)
        exact Or.inr (Or.inr (Or.inl ⟨v,rfl⟩))
      · have hDisk : q ∈ P.minus.originalClosedDisk := by
          simpa [OriginalCompactExteriorCap.originalExteriorOpen]
            using hExt
        obtain ⟨v,hVal⟩ :=
          P.fullZero_minus_marked_covered q hDisk
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v,hVal⟩)))

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
