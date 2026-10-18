module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeFullCoreOverlapCoordinates
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralZeroAxisImageEquality
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckContinuous

set_option autoImplicit false

/-!
# TRUE NEGATIVE ORIGINAL FULL-DISK CORE / zw=t NODE SAME-POINT ATTACHMENT

The original extended positive full-disk compact curve fixed
exterior has a source-level open embedding in the REPAIRED
five-piece unpunctured topology. The negative original curve
requires the different ORIGINAL reciprocal seam orientation:
on its t=0 branch z=0 and on noncentral points z=t/w.

This file proves a genuine same-extended-point theorem on
the negative local node annulus
  Ω_minus = {(z,w)∈Ω : R0<|w|}, R0=exp(a0):

  extendedMinusCoreIntoTotal(t=zw, oldMinusChart.symm(w))
      = centralLocalIntoExtended(z,w)

INCLUDING the old central original negative full-curve
marked Quot, not merely for nonzero t.

At t=0, the strict old negative exterior bound |w|>R0
forces w!=0 and thus z=0. Both sides are the SAME original
central negative marked inverse-chart point.

At t!=0, the negative radius |w|>R0 exceeds the true
balanced physical sewing radius sqrt(|t|). The literal
plumbing reciprocal gives the positive neck coordinate
z=t/w with |z|≤sqrt(|t|). Thus the actual old
`jointNeckPoint` takes its INNER negative representative,
whose original fixed curve point is the inverse old minus
marked chart of t/z=w. Equality in the ONE original
fixed ambient curve space proves the raw cut representatives
identical. Their sewn quotient classes are therefore
literally the SAME old noncentral point.

The proof uses the actual old two compact projective
complex curves, true moving radius and original marked
coordinates, not an arbitrary analytic chart comparison
supplied as a hypothesis.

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

local instance minusNodeOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance minusNodeOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Strict original negative fixed exterior radius ensures the
real old negative marked coordinate w never vanishes on
the actual negative local node/core overlap. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCore_w_ne_zero
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain}) :
    zw.val.val.2 ≠ 0 := by
  have hwpos : 0 < ‖zw.val.val.2‖ :=
    (Real.exp_pos a0).trans zw.property
  exact norm_pos_iff.mp hwpos

/-- On the real negative fixed-core overlap, the ACTUAL
old positive neck coordinate z always lies on the INNER
physical radial side at every nonzero smoothing parameter. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCore_inner_of_nonzero
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain})
    (ht : P.centralNodeParameter zw.val ≠ 0) :
    ‖zw.val.val.1‖ ≤
      balancedRadius (P.centralNodeParameter zw.val) := by
  let v : P.CentralNodeLocal := zw.val
  let t : P.Parameter :=
    ⟨P.centralNodeParameter v,ht,v.property.2.2⟩
  let r : ℝ := balancedRadius t.val
  have hrPos : 0 < r := balancedRadius_pos t.val ht
  have hwGt : r < ‖v.val.2‖ :=
    (P.balancedRadius_lt_initial t).trans zw.property
  have hwNZ : v.val.2 ≠ 0 := P.nodeMinusCore_w_ne_zero zw
  have hwPos : 0 < ‖v.val.2‖ := norm_pos_iff.mpr hwNZ
  have hzEq : (v.val.1*v.val.2)/v.val.2 = v.val.1 := by
    rw [mul_comm]
    exact mul_div_cancel_left₀ v.val.1 hwNZ
  have hLe : ‖t.val/v.val.2‖ ≤ r := by
    rw [norm_div]
    apply (div_le_iff₀ hwPos).mpr
    calc
      ‖t.val‖ = r^2 := (balancedRadius_sq t.val).symm
      _ = r*r := pow_two _
      _ ≤ r*‖v.val.2‖ :=
        mul_le_mul_of_nonneg_left hwGt.le hrPos.le
      _ = ‖v.val.2‖*r := mul_comm _ _
  change ‖v.val.1‖ ≤ r
  rw [←hzEq]
  exact hLe

/-- MAIN ACTUAL NEGATIVE SAME-POINT theorem: both REAL
original unpunctured negative projective compact-curve
fixed exterior and node-local coordinate (z,w) name
the SAME extended sewn point for the entire true
negative overlap |w|>R0, including the central fibre. -/
theorem OriginalFixedTwoCurvePlumbing.nodeMinusCore_actualSameSewnPoint
    (zw : {u : P.CentralNodeLocal // u ∈ P.nodeMinusCoreDomain}) :
    P.extendedMinusCoreIntoTotal (P.nodeMinusCoreCoordinates zw) =
      P.centralLocalIntoExtended zw.val := by
  let v : P.CentralNodeLocal := zw.val
  by_cases ht : P.centralNodeParameter v = 0
  · have hzZero : v.val.1 = 0 := by
      have hMul : v.val.1*v.val.2 = 0 := ht
      exact (mul_eq_zero.mp hMul).resolve_right
        (P.nodeMinusCore_w_ne_zero zw)
    have hZeroBase :
        (P.nodeMinusCoreCoordinates zw).1.val = 0 := ht
    have hOldCentral :
        P.extendedMinusCoreIntoTotal (P.nodeMinusCoreCoordinates zw) =
          Sum.inr (P.centralMinus
            (P.minus.originalChart.symm v.val.2)) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_neg (by simpa only [hZeroBase])]
    rw [hOldCentral,P.centralLocalIntoExtended_minusAxis_all v hzZero]
  · let t : P.Parameter :=
      ⟨P.centralNodeParameter v,ht,v.property.2.2⟩
    let zwn : P.CentralNodeNoncentral :=
      ⟨v.val,v.property,ht⟩
    let tz : P.JointNeckCoordinate :=
      P.centralNodeNoncentral_to_jointNeck zwn
    have htEq : P.jointParameter tz = t :=
      Subtype.ext rfl
    have hInner :
        ‖tz.val.2‖ ≤ balancedRadius tz.val.1 :=
      P.nodeMinusCore_inner_of_nonzero zw ht
    have hInnerLog :
        ‖tz.val.2‖ ≤
          Real.exp (P.logRadius t.val) := by
      rw [P.exp_logRadius t.val t.property]
      exact hInner
    have hzNZ : v.val.1 ≠ 0 :=
      (P.centralNodeNoncentral_both_ne_zero zwn).1
    have hwCoord : tz.val.1/tz.val.2 = v.val.2 := by
      change (v.val.1*v.val.2)/v.val.1 = v.val.2
      rw [mul_comm]
      exact mul_div_cancel_left₀ v.val.2 hzNZ
    let p : P.FixedMinusCore :=
      (t,(P.nodeMinusCoreCoordinates zw).2)
    have hRaw :
        P.fixedMinusCoreRaw p =
          P.jointMinusRawOfInner tz hInner := by
      apply P.totalRawFixedCoordinates_injective
      rw [P.fixedMinusRaw_fixedAmbient]
      change
        (t,Sum.inr (P.minus.originalChart.symm v.val.2)) =
        (P.jointParameter tz,
          Sum.inr (P.minus.originalChart.symm (tz.val.1/tz.val.2)))
      rw [htEq,hwCoord]
    have hPhysical :
        P.fixedMinusCoreIntoTotal p =
          P.centralNoncentralIntoOld zwn := by
      change P.totalSewingProjection (P.fixedMinusCoreRaw p) =
        P.jointNeckPoint tz
      have hInner' : ‖tz.val.2‖ ≤
          Real.exp (P.logRadius tz.val.1) := by
        rw [P.exp_logRadius tz.val.1 tz.property.1]
        exact hInner
      rw [P.jointNeckPoint_inner tz hInner]
      exact congrArg P.totalSewingProjection hRaw
    have hOldCore :
        P.extendedMinusCoreIntoTotal (P.nodeMinusCoreCoordinates zw) =
          Sum.inl (P.fixedMinusCoreIntoTotal p) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_pos ht]
      rfl
    rw [hOldCore,P.centralLocalIntoExtended_nonzero v ht]
    exact congrArg Sum.inl hPhysical

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
