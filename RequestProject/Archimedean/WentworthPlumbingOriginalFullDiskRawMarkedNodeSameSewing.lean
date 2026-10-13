module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawMarkedNodeCoordinates
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralZeroAxisImageEquality
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalMovingCutClosed

set_option autoImplicit false

/-!
# EXACT SAME PHYSICAL SEWN POINT: ORIGINAL FULL RAW MARKED CURVE AND CENTRAL NODE

The original full disk raw moving-cut family has been constructed
from ONE fixed pair of projective complex curves, with cut radius
sqrt(||t||), entire original marked curves at zero, and literal
physical `fullRawSewing` quotient to the corrected extended family.

On true raw positive marked neighborhoods the previous source
constructed jointly CONTINUOUS central smoothing coordinates
    (z,R(t,z)) with z=originalPlusMarkedChart(p),
and on negative ones
    (R(t,w),w) with w=originalMinusMarkedChart(q),
where R is the source-proved continuous reciprocal extension on
the physical cut wedge. Both satisfy the exact equation z*w=t.

THIS SOURCE proves these are not detached coordinate models:
for EVERY point of each true raw marked domain, the actual
physical full raw sewn quotient class is LITERALLY the same as
the attachment of that coordinate to the true corrected local
central node Ω.

At t=0, R(0,z)=0 and R(0,w)=0; the original positive/negative
marked inverses recover exactly the SAME original curve point in
the existing central primitive marked Quot. At the origin both
branches name the SAME old marked-node point.

At t!=0, the actual old source cut condition forces:
 positive: sqrt(||t||) ≤ ||z||, so the joint neck is represented
   on the true old POSITIVE outer half by that SAME curve point;
 negative: sqrt(||t||) ≤ ||w||, so ||t/w||≤sqrt(||t||), and the
   joint neck is represented on the true old NEGATIVE inner half.
The old physical `jointNeckPoint_outer` and `jointNeckPoint_inner`
theorems then identify the ORIGINAL moving-cut raw representatives,
using injectivity of the same fixed-curve ambient coordinate map.

Thus these are actual gluing EQUALITIES on the true old original
curves in the same sewn extended family. Together with previous
joint continuity of their source maps they are the essential
node-chart ingredient for proving `Continuous fullRawSewing`
at t=0, and ultimately full compact-preimage properness.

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

local instance physicalMarkedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance physicalMarkedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The canonical complex reciprocal at t=0 is exactly zero
for EVERY marked coordinate, including the original center. -/
theorem originalRawExtendedReciprocal_zero (z : ℂ) :
    originalRawExtendedReciprocal (0,z) = 0 := by
  by_cases hz : z = 0
  · simp [originalRawExtendedReciprocal,hz]
  · simp [originalRawExtendedReciprocal,hz]

/-- An actual original positive raw marked node-domain point
embeds into the SAME global original full raw cut carrier,
retaining the exact parameter and unchanged projective curve. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullPlusRawNodeIntoRaw
    (x : P.FullPlusRawNode) : P.FullRawPoints :=
  ⟨(x.val.1,Sum.inl x.val.2),x.property.1⟩

noncomputable def OriginalFixedTwoCurvePlumbing.fullMinusRawNodeIntoRaw
    (x : P.FullMinusRawNode) : P.FullRawPoints :=
  ⟨(x.val.1,Sum.inr x.val.2),x.property.1⟩

theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNodeIntoRaw_continuous :
    letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
    Continuous P.fullPlusRawNodeIntoRaw := by
  letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
  apply continuous_subtype_mk
  exact continuous_fst.comp continuous_subtype_val |>.prodMk
    (continuous_inl.comp (continuous_snd.comp continuous_subtype_val))

theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNodeIntoRaw_continuous :
    letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
    Continuous P.fullMinusRawNodeIntoRaw := by
  letI : TopologicalSpace P.FullRawPoints := P.fullRawTopology
  apply continuous_subtype_mk
  exact continuous_fst.comp continuous_subtype_val |>.prodMk
    (continuous_inr.comp (continuous_snd.comp continuous_subtype_val))

/-- Positive raw physical sewing agrees IDENTICALLY at t=0
with the same original curve point's corrected central
node attachment, including at the marked center itself. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNode_sameSewn_zero
    (x : P.FullPlusRawNode) (ht : x.val.1.val = 0) :
    P.fullRawSewing (P.fullPlusRawNodeIntoRaw x) =
      P.centralLocalIntoExtended (P.fullPlusRawNodeCoordinate x) := by
  let v := P.fullPlusRawNodeCoordinate x
  have hW : v.val.2 = 0 := by
    change originalRawExtendedReciprocal
      (x.val.1.val,P.plus.originalChart x.val.2) = 0
    rw [ht]
    exact originalRawExtendedReciprocal_zero _
  have hCentral :
      P.fullRawSewing (P.fullPlusRawNodeIntoRaw x) =
        Sum.inr (P.centralPlus x.val.2) := by
    simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullPlusRawNodeIntoRaw,ht]
  rw [hCentral,P.centralLocalIntoExtended_plusAxis v hW]
  change Sum.inr (P.centralPlus x.val.2) =
    Sum.inr (P.centralPlus
      (P.plus.originalChart.symm (P.plus.originalChart x.val.2)))
  rw [P.plus.originalChart.left_inv x.property.2.1]

/-- Negative raw physical sewing likewise equals the original
negative central branch of the real local smoothing node. -/
theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNode_sameSewn_zero
    (x : P.FullMinusRawNode) (ht : x.val.1.val = 0) :
    P.fullRawSewing (P.fullMinusRawNodeIntoRaw x) =
      P.centralLocalIntoExtended (P.fullMinusRawNodeCoordinate x) := by
  let v := P.fullMinusRawNodeCoordinate x
  have hZ : v.val.1 = 0 := by
    change originalRawExtendedReciprocal
      (x.val.1.val,P.minus.originalChart x.val.2) = 0
    rw [ht]
    exact originalRawExtendedReciprocal_zero _
  have hCentral :
      P.fullRawSewing (P.fullMinusRawNodeIntoRaw x) =
        Sum.inr (P.centralMinus x.val.2) := by
    simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullMinusRawNodeIntoRaw,ht]
  rw [hCentral,P.centralLocalIntoExtended_minusAxis_all v hZ]
  change Sum.inr (P.centralMinus x.val.2) =
    Sum.inr (P.centralMinus
      (P.minus.originalChart.symm (P.minus.originalChart x.val.2)))
  rw [P.minus.originalChart.left_inv x.property.2.1]

/-- On an original positive raw marked point with nonzero
complex parameter, the REAL old physical balanced cut point
coincides with the original joint-neck POSITIVE outer
pre-sewing representative (t,z). -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNode_sameSewn_nonzero
    (x : P.FullPlusRawNode) (ht : x.val.1.val ≠ 0) :
    P.fullRawSewing (P.fullPlusRawNodeIntoRaw x) =
      P.centralLocalIntoExtended (P.fullPlusRawNodeCoordinate x) := by
  let t : P.Parameter := ⟨x.val.1.val,⟨ht,x.val.1.property⟩⟩
  let v : P.CentralNodeLocal := P.fullPlusRawNodeCoordinate x
  have hvT : P.centralNodeParameter v = t.val :=
    P.fullPlusRawNodeCoordinate_parameter x
  have hvNonzero : P.centralNodeParameter v ≠ 0 := by
    rw [hvT]
    exact ht
  let zwn : P.CentralNodeNoncentral :=
    ⟨v.val,v.property,hvNonzero⟩
  let tz : P.JointNeckCoordinate :=
    P.centralNodeNoncentral_to_jointNeck zwn
  have hTz : P.jointParameter tz = t := Subtype.ext hvT
  have hOuter : balancedRadius tz.val.1 ≤ ‖tz.val.2‖ :=
    P.fullAllowed_plus_radius_le x.val.1 x.val.2
      x.property.1 x.property.2.1
  have hCut : x.val.2 ∈
      (P.fibreData t.val t.property).plus.cutSet :=
    (P.fullAllowed_plus_iff_oldCut t x.val.2).mp
      (by change (x.val.1,Sum.inl x.val.2) ∈ P.fullAllowedFixed
          exact x.property.1)
  let oldRaw : P.TotalPreglued :=
    ⟨t,Sum.inl ⟨x.val.2,hCut⟩⟩
  have hRaw : oldRaw = P.jointPlusRawOfOuter tz hOuter := by
    apply P.totalRawFixedCoordinates_injective
    change (t,Sum.inl x.val.2) =
      (P.jointParameter tz,
        Sum.inl (P.plus.originalChart.symm tz.val.2))
    rw [hTz]
    have hInverse : P.plus.originalChart.symm tz.val.2 =
        x.val.2 := by
      change P.plus.originalChart.symm
        (P.plus.originalChart x.val.2) = x.val.2
      exact P.plus.originalChart.left_inv x.property.2.1
    rw [hInverse]
  have hPhysical :
      P.fullRawSewing (P.fullPlusRawNodeIntoRaw x) =
        Sum.inl (P.totalSewingProjection oldRaw) := by
    simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullPlusRawNodeIntoRaw,ht]
  rw [hPhysical,hRaw,← P.jointNeckPoint_outer tz hOuter]
  have hLocal :=
    P.centralLocalIntoExtended_nonzero v hvNonzero
  rw [hLocal]
  change Sum.inl (P.jointNeckPoint tz) =
    Sum.inl (P.centralNoncentralIntoOld zwn)
  unfold OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld
  rfl

/-- Independently, the genuine retained original negative
raw marked point on the t!=0 fibre equals the NEGATIVE
inner original physical neck representative using
z=t/w and the SAME old projective curve point. -/
theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNode_sameSewn_nonzero
    (x : P.FullMinusRawNode) (ht : x.val.1.val ≠ 0) :
    P.fullRawSewing (P.fullMinusRawNodeIntoRaw x) =
      P.centralLocalIntoExtended (P.fullMinusRawNodeCoordinate x) := by
  let t : P.Parameter := ⟨x.val.1.val,⟨ht,x.val.1.property⟩⟩
  let v : P.CentralNodeLocal := P.fullMinusRawNodeCoordinate x
  have hvT : P.centralNodeParameter v = t.val :=
    P.fullMinusRawNodeCoordinate_parameter x
  have hvNonzero : P.centralNodeParameter v ≠ 0 := by
    rw [hvT]
    exact ht
  let zwn : P.CentralNodeNoncentral :=
    ⟨v.val,v.property,hvNonzero⟩
  let tz : P.JointNeckCoordinate :=
    P.centralNodeNoncentral_to_jointNeck zwn
  have hTz : P.jointParameter tz = t := Subtype.ext hvT
  have hwNZ : P.minus.originalChart x.val.2 ≠ 0 := by
    intro hZero
    exact ht (P.fullAllowed_minus_marked_zero_implies_t_zero
      x.val.1 x.val.2 x.property.1 x.property.2.1 hZero)
  have hzNZ : v.val.1 ≠ 0 :=
    (P.centralNodeNoncentral_both_ne_zero zwn).1
  have hMinusCoord : tz.val.1 / tz.val.2 =
      P.minus.originalChart x.val.2 := by
    change (x.val.1.val /
      P.minus.originalChart x.val.2) = _ at *
    change x.val.1.val / (x.val.1.val /
      P.minus.originalChart x.val.2) =
      P.minus.originalChart x.val.2
    exact plumbingExchange_involutive _
      (P.minus.originalChart x.val.2) ht hwNZ
  have hInner : ‖tz.val.2‖ ≤ balancedRadius tz.val.1 := by
    have hr : balancedRadius t.val ≤
        ‖P.minus.originalChart x.val.2‖ :=
      P.fullAllowed_minus_radius_le x.val.1 x.val.2
        x.property.1 x.property.2.1
    have hRpos : 0 < balancedRadius t.val :=
      balancedRadius_pos t.val ht
    have hWpos : 0 < ‖P.minus.originalChart x.val.2‖ :=
      norm_pos_iff.mpr hwNZ
    change ‖t.val/P.minus.originalChart x.val.2‖ ≤
      balancedRadius t.val
    rw [norm_div]
    apply (div_le_iff₀ hWpos).mpr
    calc
      ‖t.val‖ = (balancedRadius t.val)^2 :=
        (balancedRadius_sq t.val).symm
      _ = balancedRadius t.val * balancedRadius t.val :=
        pow_two _
      _ ≤ balancedRadius t.val * ‖P.minus.originalChart x.val.2‖ :=
        mul_le_mul_of_nonneg_left hr hRpos.le
      _ = ‖P.minus.originalChart x.val.2‖ * balancedRadius t.val :=
        mul_comm _ _
  have hCut : x.val.2 ∈
      (P.fibreData t.val t.property).minus.cutSet :=
    (P.fullAllowed_minus_iff_oldCut t x.val.2).mp
      (by change (x.val.1,Sum.inr x.val.2) ∈ P.fullAllowedFixed
          exact x.property.1)
  let oldRaw : P.TotalPreglued :=
    ⟨t,Sum.inr ⟨x.val.2,hCut⟩⟩
  have hRaw : oldRaw = P.jointMinusRawOfInner tz hInner := by
    apply P.totalRawFixedCoordinates_injective
    change (t,Sum.inr x.val.2) =
      (P.jointParameter tz,
        Sum.inr (P.minus.originalChart.symm (tz.val.1/tz.val.2)))
    rw [hTz,hMinusCoord]
    rw [P.minus.originalChart.left_inv x.property.2.1]
  have hPhysical :
      P.fullRawSewing (P.fullMinusRawNodeIntoRaw x) =
        Sum.inl (P.totalSewingProjection oldRaw) := by
    simp [OriginalFixedTwoCurvePlumbing.fullRawSewing,
      OriginalFixedTwoCurvePlumbing.fullMinusRawNodeIntoRaw,ht]
  rw [hPhysical,hRaw,← P.jointNeckPoint_inner tz hInner]
  have hLocal :=
    P.centralLocalIntoExtended_nonzero v hvNonzero
  rw [hLocal]
  change Sum.inl (P.jointNeckPoint tz) =
    Sum.inl (P.centralNoncentralIntoOld zwn)
  unfold OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld
  rfl

/-- SOURCE-LEVEL PHYSICAL ORIGINAL GEOMETRIC GLUING:
on the ENTIRE actual raw positive marked neighborhood, with
t=0 INCLUDED, the real original full RAW→SEWN map agrees
exactly with the existing corrected analytic node attachment
of the jointly continuous original (z,R(t,z)) coordinates. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNode_sameSewn
    (x : P.FullPlusRawNode) :
    P.fullRawSewing (P.fullPlusRawNodeIntoRaw x) =
      P.centralLocalIntoExtended (P.fullPlusRawNodeCoordinate x) := by
  by_cases ht : x.val.1.val = 0
  · exact P.fullPlusRawNode_sameSewn_zero x ht
  · exact P.fullPlusRawNode_sameSewn_nonzero x ht

/-- Identical physical gluing equality on the negative original
raw marked projective curve, using its TRUE t/w reciprocal
and old negative physical inner seam rather than assuming a
symmetry of the two original algebraic curves. -/
theorem OriginalFixedTwoCurvePlumbing.fullMinusRawNode_sameSewn
    (x : P.FullMinusRawNode) :
    P.fullRawSewing (P.fullMinusRawNodeIntoRaw x) =
      P.centralLocalIntoExtended (P.fullMinusRawNodeCoordinate x) := by
  by_cases ht : x.val.1.val = 0
  · exact P.fullMinusRawNode_sameSewn_zero x ht
  · exact P.fullMinusRawNode_sameSewn_nonzero x ht

/-- The actual full raw physical sewing RESTRICTION to the
positive original marked node source is CONTINUOUS in BOTH
original coordinates all the way across t=0, by its exact
equality with the already established corrected node chart
attachment of the TRUE wedge-continuous coordinates. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_plusMarked_continuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous (P.fullRawSewing ∘ P.fullPlusRawNodeIntoRaw) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hEq :
      P.fullRawSewing ∘ P.fullPlusRawNodeIntoRaw =
      P.centralLocalIntoExtended ∘ P.fullPlusRawNodeCoordinate := by
    funext x
    exact P.fullPlusRawNode_sameSewn x
  rw [hEq]
  exact P.centralLocalIntoExtended_continuous_repaired.comp
    P.fullPlusRawNodeCoordinate_continuous

theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_minusMarked_continuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    Continuous (P.fullRawSewing ∘ P.fullMinusRawNodeIntoRaw) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hEq :
      P.fullRawSewing ∘ P.fullMinusRawNodeIntoRaw =
      P.centralLocalIntoExtended ∘ P.fullMinusRawNodeCoordinate := by
    funext x
    exact P.fullMinusRawNode_sameSewn x
  rw [hEq]
  exact P.centralLocalIntoExtended_continuous_repaired.comp
    P.fullMinusRawNodeCoordinate_continuous

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
