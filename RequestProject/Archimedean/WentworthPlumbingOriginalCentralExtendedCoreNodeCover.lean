module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedFixedCoreSource
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralLocalImageOpen
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreNeckCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNeighborhoodOpen

set_option autoImplicit false

/-!
# FULL original unpunctured Wentworth family is covered by three real geometric regions

The newly source-constructed local node chart is an OPEN
EMBEDDING Ω⊂C² into the extended original family, with
genuine analytic coordinate t=zw, including the central node.
The previous source also extends the SAME two old
fixed compact-curve exterior products across t=0:
the old original exterior point maps to its already
existing noncentral sewn class if t!=0 and to the old
central full-curve quotient class at zero.

We now prove these THREE REAL geometric maps cover ALL
original extended total sewn points, not just the node:

1. At t!=0, the earlier real original three-way covering
   theorem already gives fixed plus core, fixed minus
   core or joint reciprocal neck. The two full-disk
   fixed-core maps restrict LITERALLY to those old maps,
   and the new node chart contains EXACTLY the old
   joint neck image off the central parameter.

2. At t=0, every point in the original central
   marked-node Quot comes from one of the two
   unchanged FULL projective compact curves. A point
   either lies in that curve's fixed exterior at the
   INITIAL radius R0 and is contained in its full-disk
   original core image, or lies in the original marked
   CLOSED disk radius R0. Because the original marked
   outer chart bound satisfies R0<exp(b), this latter
   point lies in the already proved OPEN original
   marked disk neighborhood, hence in the ACTUAL new
   local node chart image.

Thus the SAME ORIGINAL extended family satisfies the
THREE-WAY SET-THEORETIC COVER:
   range(extendedPlusCore)
 ∪ range(extendedMinusCore)
 ∪ range(centralLocalIntoExtended) = ExtendedPoints.

No additional marked points, charts or a new family
of abstract curve models are introduced.

This closes GLOBAL COVERAGE for the unpunctured
analytic atlas. The two extended old-core maps still
need genuine OPEN EMBEDDINGS into the extended total
topology and the lifted analytic transitions across
t=0 before `IsManifold` can be deduced globally.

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

local instance extendedCoverPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance extendedCoverMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- An original compact projective PLUS complex curve
point inside its INITIAL closed marked disk lies in
the ACTUAL larger marked-open disk from the SAME
unchanged original chart (since a0<b_plus). -/
theorem OriginalFixedTwoCurvePlumbing.initialPlusClosedDisk_subset_nodeDisk :
    P.plus.originalClosedDisk ⊆ P.centralPlusMarkedDisk := by
  intro p hp
  obtain ⟨z,hz,hpEq⟩ := hp
  refine ⟨z,?_,hpEq⟩
  have hRadius : ‖z‖ ≤ Real.exp a0 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hOuter : Real.exp a0 < Real.exp P.plus.b :=
    Real.exp_lt_exp.mpr P.plus.hab
  change z ∈ Metric.ball (0 : ℂ) (Real.exp P.plus.b)
  simpa only [Metric.mem_ball,dist_zero_right] using
    hRadius.trans_lt hOuter

/-- Same ORIGINAL marked disk inclusion on the
independently fixed negative compact complex curve. -/
theorem OriginalFixedTwoCurvePlumbing.initialMinusClosedDisk_subset_nodeDisk :
    P.minus.originalClosedDisk ⊆ P.centralMinusMarkedDisk := by
  intro q hq
  obtain ⟨w,hw,hqEq⟩ := hq
  refine ⟨w,?_,hqEq⟩
  have hRadius : ‖w‖ ≤ Real.exp a0 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  have hOuter : Real.exp a0 < Real.exp P.minus.b :=
    Real.exp_lt_exp.mpr P.minus.hab
  change w ∈ Metric.ball (0 : ℂ) (Real.exp P.minus.b)
  simpa only [Metric.mem_ball,dist_zero_right] using
    hRadius.trans_lt hOuter

/-- Every REAL original central point from the plus
full projective compact curve is covered by EITHER
the TRUE unpunctured old plus exterior product at t=0
or the SAME original central node local smoothing chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlus_extended_covered
    (p : ComplexRationalPoint P.plus.C σ) :
    (Sum.inr (P.centralPlus p) : P.ExtendedPoints) ∈
      Set.range P.extendedPlusCoreIntoTotal ∪
        Set.range P.centralLocalIntoExtended := by
  by_cases hExt : p ∈ P.plus.originalExteriorOpen
  · apply Or.inl
    let x : P.ExtendedPlusCore :=
      (P.fullZero,⟨p,hExt⟩)
    refine ⟨x,?_⟩
    exact P.extendedPlusCore_zero ⟨p,hExt⟩
  · apply Or.inr
    have hClosed : p ∈ P.plus.originalClosedDisk := by
      simpa [OriginalCompactExteriorCap.originalExteriorOpen]
        using hExt
    have hDisk : p ∈ P.centralPlusMarkedDisk :=
      P.initialPlusClosedDisk_subset_nodeDisk hClosed
    have hCentral :
        P.centralPlus p ∈
          P.centralMarkedNodeNeighborhood :=
      Or.inl ⟨p,hDisk,rfl⟩
    exact (P.central_mem_centralLocalImage_iff _).mpr hCentral

/-- The same exhaustive original-central argument on
the independently unchanged NEGATIVE full projective
complex curve: each central point is either in its
own fixed exterior or in the actual analytic node chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinus_extended_covered
    (q : ComplexRationalPoint P.minus.C σ) :
    (Sum.inr (P.centralMinus q) : P.ExtendedPoints) ∈
      Set.range P.extendedMinusCoreIntoTotal ∪
        Set.range P.centralLocalIntoExtended := by
  by_cases hExt : q ∈ P.minus.originalExteriorOpen
  · apply Or.inl
    let x : P.ExtendedMinusCore :=
      (P.fullZero,⟨q,hExt⟩)
    refine ⟨x,?_⟩
    exact P.extendedMinusCore_zero ⟨q,hExt⟩
  · apply Or.inr
    have hClosed : q ∈ P.minus.originalClosedDisk := by
      simpa [OriginalCompactExteriorCap.originalExteriorOpen]
        using hExt
    have hDisk : q ∈ P.centralMinusMarkedDisk :=
      P.initialMinusClosedDisk_subset_nodeDisk hClosed
    have hCentral :
        P.centralMinus q ∈
          P.centralMarkedNodeNeighborhood :=
      Or.inr ⟨q,hDisk,rfl⟩
    exact (P.central_mem_centralLocalImage_iff _).mpr hCentral

/-- Every old original t!=0 sewn point of the REAL
extended family is covered by either one of the
unchanged now-unpunctured projective curve exteriors
or the SAME central node chart's NONCENTRAL region. -/
theorem OriginalFixedTwoCurvePlumbing.old_extended_covered
    (y : P.TotalPoints) :
    (Sum.inl y : P.ExtendedPoints) ∈
      (Set.range P.extendedPlusCoreIntoTotal ∪
        Set.range P.extendedMinusCoreIntoTotal) ∪
          Set.range P.centralLocalIntoExtended := by
  have hCover : y ∈
      Set.range P.fixedPlusCoreIntoTotal ∪
        Set.range P.fixedMinusCoreIntoTotal ∪
          Set.range P.jointNeckPoint := by
    rw [P.true_joint_core_neck_cover]
    trivial
  rcases hCover with (hPlus | hMinus) | hNeck
  · obtain ⟨x,hx⟩ := hPlus
    apply Or.inl
    apply Or.inl
    refine ⟨(P.noncentralToFull x.1,x.2),?_⟩
    rw [P.extendedPlusCore_old]
    exact congrArg Sum.inl hx
  · obtain ⟨x,hx⟩ := hMinus
    apply Or.inl
    apply Or.inr
    refine ⟨(P.noncentralToFull x.1,x.2),?_⟩
    rw [P.extendedMinusCore_old]
    exact congrArg Sum.inl hx
  · apply Or.inr
    exact (P.old_mem_centralLocalImage_iff y).mpr hNeck

/-- MAIN UNPUNCTURED ORIGINAL GEOMETRIC COVER:
the node local open region and the two SAME OLD original
compact projective curve fixed exteriors over the FULL
complex base disk cover EVERY actual total sewn-family
point, both for t!=0 and on its t=0 central marked
quotient of the two ORIGINAL full curves. -/
theorem OriginalFixedTwoCurvePlumbing.extended_three_way_cover :
    Set.range P.extendedPlusCoreIntoTotal ∪
      Set.range P.extendedMinusCoreIntoTotal ∪
        Set.range P.centralLocalIntoExtended = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  cases y with
  | inl x =>
    exact P.old_extended_covered x
  | inr c =>
    induction c using Quot.ind with
    | _ u =>
      cases u with
      | inl p =>
        rcases P.centralPlus_extended_covered p with hp | hn
        · exact Or.inl (Or.inl hp)
        · exact Or.inr hn
      | inr q =>
        rcases P.centralMinus_extended_covered q with hm | hn
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hn

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
