module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreNeckCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreSaturation
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckContinuous

set_option autoImplicit false

/-!
# SAME-POINT ORIGINAL mixed relative core / (t,z) NECK coordinate identification

An analytic formula for a scalar transition is NOT sufficient
to establish the true relative holomorphic atlas: it must
agree with the two real charts at every genuine sewn point.

This source proves exact physical MIXED OVERLAP IDENTITIES
on the ACTUAL original parameter-dependent sewing quotient.

For an ORIGINAL positive fixed exterior point (t,p)
and a genuine joint neck point (s,z) having the SAME
global sewn total-family class, the previously source-
proved `fixedPlusCoreRaw_unique` singleton-class theorem
forces the neck to be on its positive OUTER half. Otherwise
the quotient class would have a negative raw representative,
contradicting uniqueness of the original positive exterior.

Equality of the ACTUAL original raw representatives then
forces t=s and
    z = originalPlusMarkedChart(p)
in the SAME old projective complex curve.

For an ORIGINAL negative fixed exterior point (t,q),
the same argument forces the neck to be STRICTLY on its
negative INNER half. The exact ORIGINAL reciprocal chart
identity gives
    z = t/originalMinusMarkedChart(q)
and again t=s. No free unitary/antiholomorphic reflection
or detached Fourier model is used.

These source-level theorems are the exact mathematical
input to identify the MIXED ℂ² chart transitions with
(t,u)→(t,marked(chosen^{-1}(u))) on the plus original
core, and (t,u)→(t,t/marked(chosen^{-1}(u))) on
the minus original core.

The full analytic-on-entire-source transition statements
remain separate next proof obligations.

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

local instance realJointOverlapPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance realJointOverlapMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The TRUE original fixed-plus / joint-neck overlap
cannot come from the inner negative half of the sewn neck,
since a fixed-plus ORIGINAL exterior equivalence class
has exactly one original pre-sewing representative. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlus_overlap_outer
    (x : P.FixedPlusCore) (tz : P.JointNeckCoordinate)
    (hSame : P.fixedPlusCoreIntoTotal x = P.jointNeckPoint tz) :
    balancedRadius tz.val.1 ≤ ‖tz.val.2‖ := by
  by_contra hn
  have hInner : ‖tz.val.2‖ < balancedRadius tz.val.1 :=
    lt_of_not_ge hn
  have hRaw :
      P.fixedPlusCoreRaw x =
        P.jointMinusRawOfInner tz hInner.le :=
    P.fixedPlusCoreRaw_unique x _
      (hSame.trans (P.jointNeckPoint_inner tz hInner.le))
  have hSide := congrArg
    (fun v : P.FixedAmbient => v.2)
    (congrArg P.totalRawFixedCoordinates hRaw)
  exact Sum.inl_ne_inr hSide

/-- Hence the ORIGINAL same-point positive overlap has
LITERALLY the SAME complex parameter and the SAME marked
positive coordinate in the old unchanged projective fibre.
No independent chart compatibility is postulated. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlus_overlap_coordinates
    (x : P.FixedPlusCore) (tz : P.JointNeckCoordinate)
    (hSame : P.fixedPlusCoreIntoTotal x = P.jointNeckPoint tz) :
    x.1.val = tz.val.1 ∧
      P.plus.originalChart x.2.val = tz.val.2 := by
  have hT := congrArg P.parameterProjection hSame
  rw [P.fixedPlusCore_parameter,
    P.jointNeckPoint_over_parameter] at hT
  have hOuter : balancedRadius tz.val.1 ≤ ‖tz.val.2‖ :=
    P.fixedPlus_overlap_outer x tz hSame
  have hRaw :
      P.fixedPlusCoreRaw x =
        P.jointPlusRawOfOuter tz hOuter :=
    P.fixedPlusCoreRaw_unique x _
      (hSame.trans (P.jointNeckPoint_outer tz hOuter))
  have hSide := congrArg
    (fun v : P.FixedAmbient => v.2)
    (congrArg P.totalRawFixedCoordinates hRaw)
  have hPoint :
      x.2.val = P.plus.originalChart.symm tz.val.2 :=
    Sum.inl.inj hSide
  have hTarget : tz.val.2 ∈ P.plus.originalChart.target :=
    (P.jointNeck_mem_fibre tz).2.1
  have hCoord :
      P.plus.originalChart x.2.val = tz.val.2 := by
    rw [hPoint]
    exact P.plus.originalChart.right_inv hTarget
  exact ⟨hT,hCoord⟩

/-- The TRUE fixed-negative core/relative-neck overlap
cannot be in the positive OUTER half: a negative original
fixed exterior class is NOT any original plus cut class. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinus_overlap_inner
    (x : P.FixedMinusCore) (tz : P.JointNeckCoordinate)
    (hSame : P.fixedMinusCoreIntoTotal x = P.jointNeckPoint tz) :
    ‖tz.val.2‖ < balancedRadius tz.val.1 := by
  by_contra hn
  have hOuter : balancedRadius tz.val.1 ≤ ‖tz.val.2‖ :=
    le_of_not_gt hn
  have hRaw :
      P.fixedMinusCoreRaw x =
        P.jointPlusRawOfOuter tz hOuter :=
    P.fixedMinusCoreRaw_unique x _
      (hSame.trans (P.jointNeckPoint_outer tz hOuter))
  have hSide := congrArg
    (fun v : P.FixedAmbient => v.2)
    (congrArg P.totalRawFixedCoordinates hRaw)
  exact Sum.inr_ne_inl hSide

/-- Exact ORIGINAL negative relative coordinate law:
for the SAME real global sewn total-family point, the
complex neck coordinate is the genuinely holomorphic
reciprocal of its unchanged negative original marked
coordinate, with the SAME nonzero complex t. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinus_overlap_coordinates
    (x : P.FixedMinusCore) (tz : P.JointNeckCoordinate)
    (hSame : P.fixedMinusCoreIntoTotal x = P.jointNeckPoint tz) :
    x.1.val = tz.val.1 ∧
      tz.val.2 = tz.val.1 / P.minus.originalChart x.2.val := by
  have hT := congrArg P.parameterProjection hSame
  rw [P.fixedMinusCore_parameter,
    P.jointNeckPoint_over_parameter] at hT
  have hInner : ‖tz.val.2‖ < balancedRadius tz.val.1 :=
    P.fixedMinus_overlap_inner x tz hSame
  have hRaw :
      P.fixedMinusCoreRaw x =
        P.jointMinusRawOfInner tz hInner.le :=
    P.fixedMinusCoreRaw_unique x _
      (hSame.trans (P.jointNeckPoint_inner tz hInner.le))
  have hSide := congrArg
    (fun v : P.FixedAmbient => v.2)
    (congrArg P.totalRawFixedCoordinates hRaw)
  have hPoint :
      x.2.val = P.minus.originalChart.symm
        (tz.val.1 / tz.val.2) :=
    Sum.inr.inj hSide
  have hTarget :
      tz.val.1 / tz.val.2 ∈ P.minus.originalChart.target :=
    (P.jointNeck_mem_fibre tz).2.2
  have hCoord :
      P.minus.originalChart x.2.val =
        tz.val.1 / tz.val.2 := by
    rw [hPoint]
    exact P.minus.originalChart.right_inv hTarget
  have hInv :
      tz.val.1 / (tz.val.1 / tz.val.2) = tz.val.2 :=
    plumbingExchange_involutive tz.val.1 tz.val.2
      tz.property.1.1 (P.jointNeck_z_ne_zero tz)
  have hNeck : tz.val.2 =
      tz.val.1 / P.minus.originalChart x.2.val := by
    rw [hCoord]
    exact hInv.symm
  exact ⟨hT,hNeck⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
