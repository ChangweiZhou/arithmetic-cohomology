module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodePlusCoreSamePoint
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFixedExteriorQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreNoCollapse

set_option autoImplicit false

/-!
# EXACT WHOLE-OVERLAP CLASSIFICATION: ORIGINAL PLUS FULL-DISK CORE ↔ NODE

The corrected global five-piece family must prove that its original
FULL-DISK positive fixed compact-curve exterior and the genuine
analytic central zw=t node overlap in a jointly continuous way.

The previous source proves that EVERY local point with |z|>R0
is attached to the SAME real original positive full-core point
  (t=zw, oldPositiveMarkedChart.symm z),
including at t=0, where its negative coordinate w=0.

This file proves the CONVERSE from ACTUAL equality of sewn
original total points: if an arbitrary positive full-disk
fixed-core point x and node-local point zw have
    extendedPlusCoreIntoTotal(x) = centralLocalIntoExtended(zw),
then |z|>R0 and the full original core coordinate x is
EXACTLY the already constructed (zw,oldChart.symm z).

Proof splits into the true original central and noncentral
geometric cases:
  - At t=0, two original positive full-curve central Quot
    points equal only if their SAME original curve points equal.
    If the node-local point were on the negative axis away from
    the origin, an old positive fixed exterior point would have
    to equal a negative old central point. The ORIGINAL central
    cross-equivalence theorem forbids this, since fixed exterior
    points cannot be marked centers.
  - At t≠0, the REAL original global sewn point equality
    identifies a fixed original plus exterior point with a
    true joint neck coordinate. Physical singleton classes
    force the OUTER positive radial representative; equality
    in the ORIGINAL fixed ambient curve point space recovers
    p=oldPositiveMarkedChart.symm z, hence |z|>R0 by the actual
    initial marked closed disk definition.

Thus the overlap is not a freely assumed analytic
identification: it is precisely the previously constructed
original positive annular coordinate chart on the REAL sewn
extended family, with same t, p and complex coordinate z.

The negative analogue remains an independent next source.
Neither the global full-core open embedding nor structure
sheaf is inferred solely from this pointwise theorem.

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

local instance plusOverlapOldCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance plusOverlapOtherCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- ORIGINAL point outside the initial marked CLOSED disk:
if it belongs to the old marked coordinate source then
its ACTUAL marked coordinate has modulus STRICTLY larger
than the unchanged initial disk radius R0. -/
theorem OriginalFixedTwoCurvePlumbing.plusExterior_chart_norm_gt
    (p : ComplexRationalPoint P.plus.C σ)
    (hp : p ∈ P.plus.originalExteriorOpen)
    (hs : p ∈ P.plus.originalChart.source) :
    Real.exp a0 < ‖P.plus.originalChart p‖ := by
  by_contra hNot
  have hLE : ‖P.plus.originalChart p‖ ≤ Real.exp a0 :=
    le_of_not_gt hNot
  have hDisk : p ∈ P.plus.originalClosedDisk := by
    refine ⟨P.plus.originalChart p,?_,?_⟩
    · change ‖P.plus.originalChart p‖ ≤ Real.exp a0
      exact hLE
    · exact P.plus.originalChart.left_inv hs
  exact hp hDisk

/-- A real original full-disk plus core point cannot map
to a local central node point unless that node point is
strictly OUTSIDE the ORIGINAL initial positive marked
closed disk: R0<|z|. This is derived from the actual
old quotient equality, not assumed as an overlap condition. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusNode_overlap_radius
    (x : P.ExtendedPlusCore) (zw : P.CentralNodeLocal)
    (heq : P.extendedPlusCoreIntoTotal x =
      P.centralLocalIntoExtended zw) :
    zw ∈ P.nodePlusCoreDomain := by
  have hParam := congrArg P.extendedParameter heq
  rw [P.extendedPlusCore_parameter,
    P.centralLocalIntoExtended_parameter] at hParam
  by_cases hZero : P.centralNodeParameter zw = 0
  · have hxZero : x.1.val = 0 := hParam.trans hZero
    have hxCore :
        P.extendedPlusCoreIntoTotal x =
          Sum.inr (P.centralPlus x.2.val) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_neg (by simpa only [hxZero])]
    by_cases hw : zw.val.2 = 0
    · rw [hxCore,P.centralLocalIntoExtended_plusAxis zw hw] at heq
      have hOldPoint : x.2.val =
          P.plus.originalChart.symm zw.val.1 :=
        P.centralPlus_injective (Sum.inr.inj heq)
      have hSource : x.2.val ∈ P.plus.originalChart.source := by
        rw [hOldPoint]
        exact P.plus.originalChart.map_target
          (P.nodePlusCore_z_mem_target zw)
      have hR := P.plusExterior_chart_norm_gt
        x.2.val x.2.property hSource
      rw [hOldPoint,
        P.plus.originalChart.right_inv
          (P.nodePlusCore_z_mem_target zw)] at hR
      exact hR
    · have hz : zw.val.1 = 0 :=
        (mul_eq_zero.mp hZero).resolve_right hw
      rw [hxCore,
        P.centralLocalIntoExtended_minusAxis zw hz hw] at heq
      have hCross :=
        Sum.inr.inj heq
      exact False.elim
        (P.centralPlus_fixedExterior_not_minus
          x.2.val x.2.property
          (P.minus.originalChart.symm zw.val.2) hCross)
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
        P.extendedPlusCoreIntoTotal x =
          Sum.inl (P.fixedPlusCoreIntoTotal (t,x.2)) := by
      unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
      simp only [dif_pos hxNZ]
      rfl
    rw [hxCore,
      P.centralLocalIntoExtended_nonzero zw hZero] at heq
    have hOld : P.fixedPlusCoreIntoTotal (t,x.2) =
      P.jointNeckPoint tz := Sum.inl.inj heq
    have hOuter : balancedRadius tz.val.1 ≤ ‖tz.val.2‖ :=
      P.fixedPlus_overlap_outer (t,x.2) tz hOld
    have hRaw : P.fixedPlusCoreRaw (t,x.2) =
        P.jointPlusRawOfOuter tz hOuter := by
      apply P.fixedPlusCoreRaw_unique (t,x.2)
      exact hOld.trans (P.jointNeckPoint_outer tz hOuter)
    have hAmbient := congrArg
      (fun a : P.FixedAmbient => a.2)
      (congrArg P.totalRawFixedCoordinates hRaw)
    have hMarkedPoint : x.2.val =
        P.plus.originalChart.symm zw.val.1 := by
      change Sum.inl x.2.val =
        Sum.inl (P.plus.originalChart.symm zw.val.1) at hAmbient
      exact Sum.inl.inj hAmbient
    have hSource : x.2.val ∈ P.plus.originalChart.source := by
      rw [hMarkedPoint]
      exact P.plus.originalChart.map_target
        (P.nodePlusCore_z_mem_target zw)
    have hR := P.plusExterior_chart_norm_gt
      x.2.val x.2.property hSource
    rw [hMarkedPoint,
      P.plus.originalChart.right_inv
        (P.nodePlusCore_z_mem_target zw)] at hR
    exact hR

/-- EXACT original plus-core / analytic-node equality:
an arbitrary full-disk original plus exterior point equals
a node-local smoothing point in the SAME sewn extended family
IFF that node point is in the TRUE |z|>R0 original overlap
and the plus original core point is the explicit genuine
(t=zw, oldPlusMarkedChart.symm z) coordinate point. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusNode_overlap_iff
    (x : P.ExtendedPlusCore) (zw : P.CentralNodeLocal) :
    P.extendedPlusCoreIntoTotal x =
      P.centralLocalIntoExtended zw ↔
    ∃ h : zw ∈ P.nodePlusCoreDomain,
      x = P.nodePlusCoreCoordinates ⟨zw,h⟩ := by
  constructor
  · intro heq
    have hR : zw ∈ P.nodePlusCoreDomain :=
      P.extendedPlusNode_overlap_radius x zw heq
    have hForward :=
      P.nodePlusCore_actualSameSewnPoint ⟨zw,hR⟩
    have hx : x = P.nodePlusCoreCoordinates ⟨zw,hR⟩ :=
      P.extendedPlusCoreIntoTotal_injective
        (heq.trans hForward.symm)
    exact ⟨hR,hx⟩
  · rintro ⟨hR,rfl⟩
    exact P.nodePlusCore_actualSameSewnPoint ⟨zw,hR⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
