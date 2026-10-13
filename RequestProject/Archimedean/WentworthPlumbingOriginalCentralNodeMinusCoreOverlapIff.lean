module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeMinusCoreSamePoint
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFixedExteriorQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreNoCollapse
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedCoreNeckCoordinates

set_option autoImplicit false

/-!
# EXACT ORIGINAL NEGATIVE FULL-DISK CURVE CORE ↔ CENTRAL NODE OVERLAP

The previous source gives a literal same-point equation on the
true ORIGINAL negative fixed exterior / analytic node overlap
Ω_minus={|w|>R0}, mapping (z,w) to
 (t=zw,oldMinusMarkedChart.symm(w)).
This must be proved NECESSARY as well as sufficient before
openness in the repaired five-piece topology can be claimed.

Given ANY negative original full-disk fixed-core point x and
local zw=t node point representing the SAME extended point:
  * If t=0, the old negative original central Quot point
    cannot equal an old positive central axis point because
    the negative fixed exterior excludes the ONLY marked
    cross-identification. Thus the node lies on z=0,
    and equality of original negative central Quot classes
    forces x.2=oldMinusMarkedChart.symm(w).
  * If t≠0, equality in the OLD original sewn family
    identifies the negative fixed exterior representative
    with the SAME original joint neck. The old real
    geometric theorem forces the INNER negative radial side,
    so the full original moving-cut prequotient representatives
    coincide. Their fixed ambient negative curve points
    give x.2=oldMinusMarkedChart.symm(t/z)=
          oldMinusMarkedChart.symm(w).
    Since x.2 is outside the INITIAL closed marked disk,
    |w|>R0 is mandatory.

The converse follows from the preceding ACTUAL same-point
theorem on Ω_minus. This identifies the WHOLE genuine
negative core↔node overlap as exactly the original
t-independent negative compact curve annulus, not a
model isomorphism asserted without physical sewing.

Together with the positive analogue, both ORIGINAL core/node
overlaps have full exact iff statements. Their source-open
pullbacks are the next mathematical source tests.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance minusOverlapOldPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance minusOverlapOldMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- If an unchanged negative original compact curve point
outside its initial closed marked disk lies in the marked
chart's true SOURCE, its old marked coordinate necessarily
has |w|>exp(a0). No independently chosen radius condition. -/
theorem OriginalFixedTwoCurvePlumbing.minusExterior_chart_norm_gt
    (q : ComplexRationalPoint P.minus.C σ)
    (hq : q ∈ P.minus.originalExteriorOpen)
    (hs : q ∈ P.minus.originalChart.source) :
    Real.exp a0 < ‖P.minus.originalChart q‖ := by
  by_contra hNot
  have hLE : ‖P.minus.originalChart q‖ ≤ Real.exp a0 :=
    le_of_not_gt hNot
  have hDisk : q ∈ P.minus.originalClosedDisk := by
    refine ⟨P.minus.originalChart q,?_,?_⟩
    · change ‖P.minus.originalChart q‖ ≤ Real.exp a0
      exact hLE
    · exact P.minus.originalChart.left_inv hs
  exact hq hDisk

/-- Any SAME real extended original sewn point in both
negative full-disk core and local analytic node image
must be on the negative local overlap |w|>R0. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusNode_overlap_radius
    (x : P.ExtendedMinusCore) (zw : P.CentralNodeLocal)
    (heq : P.extendedMinusCoreIntoTotal x =
      P.centralLocalIntoExtended zw) :
    zw ∈ P.nodeMinusCoreDomain := by
  have hParam := congrArg P.extendedParameter heq
  rw [P.extendedMinusCore_parameter,
    P.centralLocalIntoExtended_parameter] at hParam
  by_cases hZero : P.centralNodeParameter zw = 0
  · have hxZero : x.1.val = 0 := hParam.trans hZero
    have hxCore :
        P.extendedMinusCoreIntoTotal x =
          Sum.inr (P.centralMinus x.2.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_neg (by simpa only [hxZero])]
    by_cases hw : zw.val.2 = 0
    · rw [hxCore,P.centralLocalIntoExtended_plusAxis zw hw] at heq
      have hCross := Sum.inr.inj heq
      exact False.elim
        (P.centralMinus_fixedExterior_not_plus
          x.2.val x.2.property
          (P.plus.originalChart.symm zw.val.1) hCross)
    · have hz : zw.val.1 = 0 :=
        (mul_eq_zero.mp hZero).resolve_right hw
      rw [hxCore,
        P.centralLocalIntoExtended_minusAxis_all zw hz] at heq
      have hOldPoint : x.2.val =
          P.minus.originalChart.symm zw.val.2 :=
        P.centralMinus_injective (Sum.inr.inj heq)
      have hSource : x.2.val ∈ P.minus.originalChart.source := by
        rw [hOldPoint]
        exact P.minus.originalChart.map_target
          (P.nodeMinusCore_w_mem_target zw)
      have hR := P.minusExterior_chart_norm_gt
        x.2.val x.2.property hSource
      rw [hOldPoint,
        P.minus.originalChart.right_inv
          (P.nodeMinusCore_w_mem_target zw)] at hR
      exact hR
  · have hxNZ : x.1.val ≠ 0 := by
      rw [hParam]
      exact hZero
    let t : P.Parameter :=
      ⟨x.1.val,hxNZ,x.1.property⟩
    let zwn : P.CentralNodeNoncentral :=
      ⟨zw.val,zw.property,hZero⟩
    let tz : P.JointNeckCoordinate :=
      P.centralNodeNoncentral_to_jointNeck zwn
    have hxCore :
        P.extendedMinusCoreIntoTotal x =
          Sum.inl (P.fixedMinusCoreIntoTotal (t,x.2)) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
      simp only [dif_pos hxNZ]
      rfl
    rw [hxCore,
      P.centralLocalIntoExtended_nonzero zw hZero] at heq
    have hOld : P.fixedMinusCoreIntoTotal (t,x.2) =
      P.jointNeckPoint tz := Sum.inl.inj heq
    have hInner : ‖tz.val.2‖ < balancedRadius tz.val.1 :=
      P.fixedMinus_overlap_inner (t,x.2) tz hOld
    have hRaw : P.fixedMinusCoreRaw (t,x.2) =
        P.jointMinusRawOfInner tz hInner.le := by
      apply P.fixedMinusCoreRaw_unique (t,x.2)
      exact hOld.trans (P.jointNeckPoint_inner tz hInner.le)
    have hAmbient := congrArg
      (fun a : P.FixedAmbient => a.2)
      (congrArg P.totalRawFixedCoordinates hRaw)
    have hMarkedPoint : x.2.val =
        P.minus.originalChart.symm
          (tz.val.1/tz.val.2) := by
      change Sum.inr x.2.val =
        Sum.inr (P.minus.originalChart.symm
          (tz.val.1/tz.val.2)) at hAmbient
      exact Sum.inr.inj hAmbient
    have hWValue : tz.val.1/tz.val.2 = zw.val.2 := by
      have hzNZ : zw.val.1 ≠ 0 :=
        (P.centralNodeNoncentral_both_ne_zero zwn).1
      change (zw.val.1*zw.val.2)/zw.val.1 = zw.val.2
      rw [mul_comm]
      exact mul_div_cancel_left₀ zw.val.2 hzNZ
    have hMarked : x.2.val =
        P.minus.originalChart.symm zw.val.2 := by
      rw [hMarkedPoint,hWValue]
    have hSource : x.2.val ∈ P.minus.originalChart.source := by
      rw [hMarked]
      exact P.minus.originalChart.map_target
        (P.nodeMinusCore_w_mem_target zw)
    have hR := P.minusExterior_chart_norm_gt
      x.2.val x.2.property hSource
    rw [hMarked,
      P.minus.originalChart.right_inv
        (P.nodeMinusCore_w_mem_target zw)] at hR
    exact hR

/-- COMPLETE original negative full-disk exterior/central
node overlap equality on the same real extended family:
it holds IFF the node point has |w|>R0 and the
negative original compact-curve coordinate point is
literally (t=zw, oldMinusMarkedChart.symm w). -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusNode_overlap_iff
    (x : P.ExtendedMinusCore) (zw : P.CentralNodeLocal) :
    P.extendedMinusCoreIntoTotal x =
      P.centralLocalIntoExtended zw ↔
    ∃ h : zw ∈ P.nodeMinusCoreDomain,
      x = P.nodeMinusCoreCoordinates ⟨zw,h⟩ := by
  constructor
  · intro heq
    have hR : zw ∈ P.nodeMinusCoreDomain :=
      P.extendedMinusNode_overlap_radius x zw heq
    have hForward :=
      P.nodeMinusCore_actualSameSewnPoint ⟨zw,hR⟩
    have hx : x = P.nodeMinusCoreCoordinates ⟨zw,hR⟩ :=
      P.extendedMinusCoreIntoTotal_injective
        (heq.trans hForward.symm)
    exact ⟨hR,hx⟩
  · rintro ⟨hR,rfl⟩
    exact P.nodeMinusCore_actualSameSewnPoint ⟨zw,hR⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
