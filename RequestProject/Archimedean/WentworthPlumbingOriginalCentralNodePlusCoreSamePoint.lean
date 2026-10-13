module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeFullCoreOverlapCoordinates
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckContinuous

set_option autoImplicit false

/-!
# ACTUAL SAME-POINT GLUING ON THE POSITIVE OLD CORE / CENTRAL NODE OVERLAP

The preceding source constructs, for the TRUE complex node region Ω,
the positive original marked-core overlap |z|>R0 where
R0=exp(a0), and the genuinely continuous ORIGINAL core coordinate map
  (z,w) ↦ (t=zw, oldPlusMarkedChart.symm(z)).

Merely writing that coordinate expression does not identify the
POINTS in the one real original sewn extended family. This file
proves the ACTUAL original physical compatibility:

  extendedPlusCoreIntoTotal(nodePlusCoreCoordinates(z,w))
      = centralLocalIntoExtended(z,w)

on the ENTIRE real original open overlap |z|>R0, INCLUDING t=0.

At t=0, z is nonzero, so w=0. Both sides are literally the
SAME old central positive marked curve point in the original
primitive central Quot, using its unchanged marked inverse chart.

At t≠0, the new local node model's old comparison is
  (z,w)↦(t=zw,z)↦oldJointNeckPoint(t,z).
Because |z|>R0>sqrt(|t|), this is on the genuine positive
OUTER side of the original balanced physical sewing. The old
positive exterior point and its actual joint neck representative
have identical SAME original fixed ambient parameter and original
curve point; injectivity of the previously built original raw
fixed-coordinate map proves their literal equality. After
quotienting by the old TRUE physical seam, they are the SAME
sewn point.

The proof never supplies a free compatibility/analyticity
hypothesis and does not replace the unchanged original
projective curve by an annulus model.

The reverse SAME-POINT classification (every real plus
core/central-node overlap point has |z|>R0), the negative
original core analogue, and their arbitrary-open image tests
remain separate next gluing leaves.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance samePointPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance samePointMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Strict initial exterior radius makes the ORIGINAL positive
node-local coordinate z nonzero, independent of whether t=zw
vanishes. This controls the branch selection at central t=0. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCore_z_ne_zero
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain}) :
    zw.val.val.1 ≠ 0 := by
  have hR : 0 < ‖zw.val.val.1‖ :=
    (Real.exp_pos a0).trans zw.property
  exact norm_pos_iff.mp hR

/-- A positive original core/neck point on the REAL original
node-local overlap is always on the OUTER physical radial side
at nonzero t, since the balanced seam lies INSIDE R0. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCore_outer_of_nonzero
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain})
    (ht : P.centralNodeParameter zw.val ≠ 0) :
    balancedRadius (P.centralNodeParameter zw.val) ≤
      ‖zw.val.val.1‖ := by
  let t : P.Parameter :=
    ⟨P.centralNodeParameter zw.val,ht,zw.val.property.2.2⟩
  exact (P.balancedRadius_lt_initial t).trans zw.property |>.le

/-- MAIN SAME-POINT theorem on the genuine original POSITIVE
full-disk fixed-core/node overlap, including the original
t=0 marked positive branch and every t!=0 original outer
balanced-sewn joint neck point. The two objects are not merely
isomorphic models: they are equal in P.ExtendedPoints. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCore_actualSameSewnPoint
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodePlusCoreDomain}) :
    P.extendedPlusCoreIntoTotal (P.nodePlusCoreCoordinates zw) =
      P.centralLocalIntoExtended zw.val := by
  let v : P.CentralNodeLocal := zw.val
  by_cases ht : P.centralNodeParameter v = 0
  · have hwZero : v.val.2 = 0 := by
      have hMul : v.val.1 * v.val.2 = 0 := ht
      exact (mul_eq_zero.mp hMul).resolve_left
        (P.nodePlusCore_z_ne_zero zw)
    have hZeroBase :
        (P.nodePlusCoreCoordinates zw).1.val = 0 := ht
    have hValue :
        P.extendedPlusCoreIntoTotal (P.nodePlusCoreCoordinates zw) =
          Sum.inr (P.centralPlus
            (P.plus.originalChart.symm v.val.1)) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_neg (by simpa only [hZeroBase])]
    rw [hValue,P.centralLocalIntoExtended_plusAxis v hwZero]
  · let t : P.Parameter :=
      ⟨P.centralNodeParameter v,ht,v.property.2.2⟩
    let zwn : P.CentralNodeNoncentral :=
      ⟨v.val,v.property,ht⟩
    let tz : P.JointNeckCoordinate :=
      P.centralNodeNoncentral_to_jointNeck zwn
    have htEq : P.jointParameter tz = t :=
      Subtype.ext rfl
    have hOuter :
        balancedRadius tz.val.1 ≤ ‖tz.val.2‖ :=
      P.nodePlusCore_outer_of_nonzero zw ht
    let p : P.FixedPlusCore :=
      (t,(P.nodePlusCoreCoordinates zw).2)
    have hRaw :
        P.fixedPlusCoreRaw p =
          P.jointPlusRawOfOuter tz hOuter := by
      apply P.totalRawFixedCoordinates_injective
      rw [P.fixedPlusRaw_fixedAmbient]
      change
        (t,Sum.inl (P.plus.originalChart.symm v.val.1)) =
        (P.jointParameter tz,
          Sum.inl (P.plus.originalChart.symm tz.val.2))
      rw [htEq]
      rfl
    have hPhysical :
        P.fixedPlusCoreIntoTotal p =
          P.centralNoncentralIntoOld zwn := by
      change
        P.totalSewingProjection (P.fixedPlusCoreRaw p) =
        P.jointNeckPoint tz
      rw [P.jointNeckPoint_outer tz hOuter]
      exact congrArg P.totalSewingProjection hRaw
    have hFullParameter :
        (P.nodePlusCoreCoordinates zw).1.val = t.val := rfl
    have hOldCore :
        P.extendedPlusCoreIntoTotal (P.nodePlusCoreCoordinates zw) =
          Sum.inl (P.fixedPlusCoreIntoTotal p) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_pos ht]
      rfl
    rw [hOldCore,P.centralLocalIntoExtended_nonzero v ht]
    exact congrArg Sum.inl hPhysical

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
