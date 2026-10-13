module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckImageEquality
public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedFamilyCompactness
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

/-!
# ALL original moving-cut points outside FIXED exteriors belong to the JOINT neck

The two ORIGINAL fixed exterior products now openly embed
into the parameter-dependent sewn quotient. Why do these
t-INDEPENDENT original cores, together with the previously
constructed real joint (t,z) neck, cover ALL the original
family? That coverage must be mathematically proved, not
assumed to produce a convenient atlas.

Take an arbitrary ORIGINAL plus cut point p at a nonzero
parameter t, outside the fixed original exterior at initial
radius R0. Its point is therefore in the original chart
image of the CLOSED disk of radius R0. The actual cut at
r(t)=sqrt(||t||) says its original coordinate z satisfies
   r(t) ≤ ||z|| ≤ R0.
Because R0<exp(b_plus), b_minus>a0, and the actual
plumbing relation has norm ||t||=r(t)², this retained
annular point satisfies the SAME jointly open collar:
   ||t||/exp(b_minus) < ||z|| < exp(b_plus).
The ORIGINAL quotient point is then exactly the existing
jointNeckPoint(t,z), by the unchanged old plus inverse
chart, without a new model annulus.

For an ORIGINAL minus cut point q inside its initial
closed disk, use the *true holomorphic reciprocal*
   z=t/w, w=originalMinusChart(q).
The inequalities r(t)≤||w||≤R0 give
   ||t||/exp(b_minus)<||z||≤r(t)<exp(b_plus).
The original minus quotient point equals
jointNeckPoint(t,t/w) by the original reciprocal involution.

Thus every point of the whole sewn family belongs to ONE
of three genuine original open chart carriers:
  fixed original plus exterior product,
  fixed original minus exterior product,
  actual joint holomorphic reciprocal neck image.

No arbitrary atlas coverage field is provided, and
the additional annulus between r(t) and R0 is NOT lost.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fixedCoverPlusPointTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fixedCoverMinusPointTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- An original positive moving cut point not in the
t-independent initial exterior lies in the ACTUAL
joint two-variable holomorphic plumbing neck image.
The proof uses its unchanged initial closed disk
coordinate, real moving lower radius and the fixed
original outer cutoffs, all from the SAME old curves. -/
theorem OriginalFixedTwoCurvePlumbing.plusCut_outside_fixedCore_mem_jointNeck
    (t : P.Parameter)
    (p : (P.fibreData t.val t.property).plus.CutPoint)
    (hp : p.val ∉ P.plus.originalExteriorOpen) :
    P.totalSewingProjection ⟨t,Sum.inl p⟩ ∈
      Set.range P.jointNeckPoint := by
  let pl := P.fibreData t.val t.property
  have hDisk : p.val ∈ P.plus.originalClosedDisk := by
    simpa only [OriginalCompactExteriorCap.originalExteriorOpen,
      Set.mem_compl_iff, not_not] using hp
  obtain ⟨z,hzBall,hEq⟩ := hDisk
  have hTarget : z ∈ P.plus.originalChart.target :=
    P.plus.closedDisk_subset_chart hzBall
  have hSource : p.val ∈ P.plus.originalChart.source := by
    rw [← hEq]
    exact P.plus.originalChart.map_target hTarget
  have hCoord : P.plus.originalChart p.val = z := by
    rw [← hEq]
    exact P.plus.originalChart.right_inv hTarget
  have hLower : balancedRadius t.val ≤ ‖z‖ := by
    have h := p.property hSource
    rw [P.exp_logRadius t.val t.property,hCoord] at h
    exact h
  have hUpper : ‖z‖ ≤ Real.exp a0 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzBall
  have hBoundMinus :
      ‖t.val‖ / Real.exp P.minus.b <
        balancedRadius t.val := by
    have h := pl.neckInnerRadius_lt_seam
    change ‖t.val‖ / Real.exp P.minus.b <
      Real.exp (P.logRadius t.val) at h
    rwa [P.exp_logRadius t.val t.property] at h
  have hBoundPlus : Real.exp a0 < Real.exp P.plus.b :=
    Real.exp_lt_exp.mpr P.plus.hab
  have hJoint : (t.val,z) ∈ P.jointNeckSet :=
    ⟨t.property,hBoundMinus.trans_le hLower,
      (lt_of_le_of_lt hUpper hBoundPlus)⟩
  let tz : P.JointNeckCoordinate := ⟨(t.val,z),hJoint⟩
  let zz : pl.NeckCoordinate :=
    ⟨z,P.jointNeck_mem_fibre tz⟩
  have hzOuter : Real.exp (P.logRadius t.val) ≤ ‖zz.val‖ := by
    rw [P.exp_logRadius t.val t.property]
    exact hLower
  have hPlus : pl.plusCutOfOuter zz hzOuter = p := by
    apply Subtype.ext
    change P.plus.originalChart.symm z = p.val
    exact hEq
  refine ⟨tz,?_⟩
  rw [P.jointNeckPoint_fibre t z hJoint]
  change (⟨t,pl.neckPoint zz⟩ : P.TotalPoints) =
      ⟨t,pl.inclPlus p⟩
  rw [pl.neckPoint_outer zz hzOuter,hPlus]

/-- An ORIGINAL negative moving cut point outside its
fixed initial open exterior belongs to the SAME real
joint complex collar after holomorphic inversion z=t/w.
Its coordinate inequalities are deduced from the actual
nonzero parameter and the SAME initial original disk. -/
theorem OriginalFixedTwoCurvePlumbing.minusCut_outside_fixedCore_mem_jointNeck
    (t : P.Parameter)
    (q : (P.fibreData t.val t.property).minus.CutPoint)
    (hq : q.val ∉ P.minus.originalExteriorOpen) :
    P.totalSewingProjection ⟨t,Sum.inr q⟩ ∈
      Set.range P.jointNeckPoint := by
  let pl := P.fibreData t.val t.property
  have hDisk : q.val ∈ P.minus.originalClosedDisk := by
    simpa only [OriginalCompactExteriorCap.originalExteriorOpen,
      Set.mem_compl_iff, not_not] using hq
  obtain ⟨w,hwBall,hEq⟩ := hDisk
  have hTarget : w ∈ P.minus.originalChart.target :=
    P.minus.closedDisk_subset_chart hwBall
  have hSource : q.val ∈ P.minus.originalChart.source := by
    rw [← hEq]
    exact P.minus.originalChart.map_target hTarget
  have hCoord : P.minus.originalChart q.val = w := by
    rw [← hEq]
    exact P.minus.originalChart.right_inv hTarget
  have hLowerRad : balancedRadius t.val ≤ ‖w‖ := by
    have h := q.property hSource
    rw [P.exp_logRadius t.val t.property,hCoord] at h
    exact h
  have hUpperRad : ‖w‖ ≤ Real.exp a0 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hwBall
  have hTPos : 0 < ‖t.val‖ :=
    norm_pos_iff.mpr t.property.1
  have hrPos : 0 < balancedRadius t.val :=
    balancedRadius_pos t.val t.property.1
  have hwPos : 0 < ‖w‖ := hrPos.trans_le hLowerRad
  have hBelowB : ‖w‖ < Real.exp P.minus.b :=
    hUpperRad.trans_lt (Real.exp_lt_exp.mpr P.minus.hab)
  have hInnerBound :
      ‖t.val‖ / Real.exp P.minus.b < ‖t.val/w‖ := by
    rw [norm_div]
    exact div_lt_div_of_pos_left hTPos hwPos hBelowB
  have hRecipLeRadius :
      ‖t.val/w‖ ≤ balancedRadius t.val := by
    rw [norm_div]
    apply (div_le_iff₀ hwPos).mpr
    calc
      ‖t.val‖ =
          balancedRadius t.val * balancedRadius t.val := by
            rw [← balancedRadius_sq]
            ring
      _ ≤ balancedRadius t.val * ‖w‖ :=
        mul_le_mul_of_nonneg_left hLowerRad hrPos.le
      _ = ‖w‖ * balancedRadius t.val := mul_comm _ _
  have hOutsideBound :
      balancedRadius t.val < Real.exp P.plus.b :=
    (P.balancedRadius_lt_initial t).trans
      (Real.exp_lt_exp.mpr P.plus.hab)
  have hJoint : (t.val,t.val/w) ∈ P.jointNeckSet :=
    ⟨t.property,hInnerBound,
      hRecipLeRadius.trans_lt hOutsideBound⟩
  let tz : P.JointNeckCoordinate :=
    ⟨(t.val,t.val/w),hJoint⟩
  let zz : pl.NeckCoordinate :=
    ⟨t.val/w,P.jointNeck_mem_fibre tz⟩
  have hzInner :
      ‖zz.val‖ ≤ Real.exp (P.logRadius t.val) := by
    rw [P.exp_logRadius t.val t.property]
    exact hRecipLeRadius
  have hInv : t.val/(t.val/w) = w :=
    plumbingExchange_involutive t.val w t.property.1
      (norm_pos_iff.mp hwPos)
  have hMinus : pl.minusCutOfInner zz hzInner = q := by
    apply Subtype.ext
    change P.minus.originalChart.symm (t.val/(t.val/w)) = q.val
    rw [hInv]
    exact hEq
  refine ⟨tz,?_⟩
  rw [P.jointNeckPoint_fibre t (t.val/w) hJoint]
  change (⟨t,pl.neckPoint zz⟩ : P.TotalPoints) =
      ⟨t,pl.inclMinus q⟩
  rw [pl.neckPoint_inner_of_le zz hzInner,hMinus]

/-- Every genuine ORIGINAL positive moving-cut point
of the t-family is EITHER in the fixed unchanged
original plus exterior image OR in the actual joint
two-variable holomorphic neck image. -/
theorem OriginalFixedTwoCurvePlumbing.plusCut_total_covered
    (t : P.Parameter)
    (p : (P.fibreData t.val t.property).plus.CutPoint) :
    P.totalSewingProjection ⟨t,Sum.inl p⟩ ∈
      Set.range P.fixedPlusCoreIntoTotal ∪
        Set.range P.jointNeckPoint := by
  by_cases hp : p.val ∈ P.plus.originalExteriorOpen
  · apply Or.inl
    let x : P.FixedPlusCore := (t,⟨p.val,hp⟩)
    refine ⟨x,?_⟩
    have hCut :
        P.fixedPlusCoreRaw x = (⟨t,Sum.inl p⟩ : P.TotalPreglued) := by
      apply P.totalRawFixedCoordinates_injective
      rfl
    exact congrArg P.totalSewingProjection hCut
  · exact Or.inr
      (P.plusCut_outside_fixedCore_mem_jointNeck t p hp)

/-- Every genuine ORIGINAL negative moving-cut point is
likewise covered by its fixed original exterior or the
same two-complex-dimensional true sewn neck. -/
theorem OriginalFixedTwoCurvePlumbing.minusCut_total_covered
    (t : P.Parameter)
    (q : (P.fibreData t.val t.property).minus.CutPoint) :
    P.totalSewingProjection ⟨t,Sum.inr q⟩ ∈
      Set.range P.fixedMinusCoreIntoTotal ∪
        Set.range P.jointNeckPoint := by
  by_cases hq : q.val ∈ P.minus.originalExteriorOpen
  · apply Or.inl
    let x : P.FixedMinusCore := (t,⟨q.val,hq⟩)
    refine ⟨x,?_⟩
    have hCut :
        P.fixedMinusCoreRaw x = (⟨t,Sum.inr q⟩ : P.TotalPreglued) := by
      apply P.totalRawFixedCoordinates_injective
      rfl
    exact congrArg P.totalSewingProjection hCut
  · exact Or.inr
      (P.minusCut_outside_fixedCore_mem_jointNeck t q hq)

/-- MAIN ORIGINAL JOINT FAMILY OPEN-COVER ENDPOINT.
The SAME total family of original projective complex-curve
points, with TRUE physical sewing relation z_plus*z_minus=t,
is globally covered by THREE ACTUAL already open regions:
  fixed positive original exterior,
  fixed negative original exterior,
  jointly open two-complex-dimensional plumbing neck.

No t-dependent family of core charts is provided as an input,
and no original moving annular points are lost in the cover.

This closes the topological COVER input for a global relative
analytic surface atlas, but analytic compatibility of the
full relative coordinate changes remains a separate step. -/
theorem OriginalFixedTwoCurvePlumbing.true_joint_core_neck_cover :
    Set.range P.fixedPlusCoreIntoTotal ∪
      Set.range P.fixedMinusCoreIntoTotal ∪
        Set.range P.jointNeckPoint = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨x,rfl⟩ := P.totalSewingProjection_surjective y
  obtain ⟨t,u⟩ := x
  cases u with
  | inl p =>
    rcases P.plusCut_total_covered t p with hPlus | hNeck
    · exact Or.inl (Or.inl hPlus)
    · exact Or.inr hNeck
  | inr q =>
    rcases P.minusCut_total_covered t q with hMinus | hNeck
    · exact Or.inl (Or.inr hMinus)
    · exact Or.inr hNeck

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
