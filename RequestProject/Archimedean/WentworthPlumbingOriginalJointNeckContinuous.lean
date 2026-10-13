module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenInjective
public import RequestProject.Archimedean.WentworthPlumbingOriginalTotalFamilyTopology
public import RequestProject.Archimedean.WentworthPlumbingBalancedRadiusNormal
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

/-!
# Joint continuity of the ACTUAL original family neck across the MOVING balanced seam

For a single fixed nonzero t, the earlier source proved the
physical sewn neckPoint was continuous by pasting the actual
positive and negative old complex-curve inverse-chart maps.

The key missing FAMILY theorem is subtler: the separating
physical circle MOVES with the actual complex parameter,
   r(t)=sqrt(||t||).
Continuity for each fixed t does not imply JOINT continuity
of a family (t,z) -> X_t into its newly constructed total
sewing quotient topology.

The original joint domain is now proved to be OPEN in ℂ²,
and the actual relative neckPoint is already source-proved
open and injective. We establish JOINT continuity separately:

  U_plus = {(t,z): sqrt(||t||) <= ||z||},
  U_minus = {(t,z): ||z|| <= sqrt(||t||)}.

Both are CLOSED subsets of the TRUE original jointly open
neck domain because the complex norm and real square root
are continuous. They COVER it and overlap exactly on the
physical moving balanced circle.

On U_plus the joint neck map is the literal ORIGINAL plus
marked-chart inverse, with its original t-dependent cut
witness. On U_minus it is the literal ORIGINAL negative
marked-chart inverse evaluated at the JOINT reciprocal t/z.
Each map is continuous in the total prequotient topology
INDUCED from the single fixed original compact-curve pair.
After the actual total sewing quotient both maps remain
continuous.

On U_plus∩U_minus the ORIGINAL fixed-t seam proof gives
the SAME total sewn point; there is NO independently assumed
seam compatibility of a family of unrelated annuli.

The topological closed-cover pasting theorem then proves
the actual `jointNeckPoint` is JOINTLY CONTINUOUS in the
concrete family topology. This is exactly the last
open-embedding prerequisite for the original two-dimensional
complex neck chart.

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

local instance jointContinuousPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointContinuousMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Continuity of the genuine physical balanced radius
r(t)=sqrt(||t||) as the actual original complex parameter
varies in ℂ. We do not pick a complex square-root BRANCH:
only the real positive radius is used to cut the originals. -/
theorem balancedRadius_continuous :
    Continuous balancedRadius := by
  unfold balancedRadius
  exact Real.continuous_sqrt.comp continuous_norm

/-- The genuine parameter-dependent POSITIVE physical half
of the original open joint neck collar. -/
def OriginalFixedTwoCurvePlumbing.jointOuterHalf :
    Set P.JointNeckCoordinate :=
  {tz | balancedRadius tz.val.1 ≤ ‖tz.val.2‖}

/-- The true negative physical half, including the SAME
balanced seam so that closed-set pasting can be applied. -/
def OriginalFixedTwoCurvePlumbing.jointInnerHalf :
    Set P.JointNeckCoordinate :=
  {tz | ‖tz.val.2‖ ≤ balancedRadius tz.val.1}

/-- The original joint physical OUTER half is CLOSED in
the actual open complex collar's induced topology, even
though the radius changes with parameter t. -/
theorem OriginalFixedTwoCurvePlumbing.jointOuterHalf_isClosed :
    IsClosed P.jointOuterHalf := by
  have ht : Continuous
      (fun tz : P.JointNeckCoordinate =>
        balancedRadius tz.val.1) :=
    balancedRadius_continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  have hz : Continuous
      (fun tz : P.JointNeckCoordinate => ‖tz.val.2‖) :=
    continuous_norm.comp
      (continuous_snd.comp continuous_subtype_val)
  exact isClosed_le ht hz

/-- Likewise the original physical INNER half is
CLOSED in the same joint collar. -/
theorem OriginalFixedTwoCurvePlumbing.jointInnerHalf_isClosed :
    IsClosed P.jointInnerHalf := by
  have ht : Continuous
      (fun tz : P.JointNeckCoordinate =>
        balancedRadius tz.val.1) :=
    balancedRadius_continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  have hz : Continuous
      (fun tz : P.JointNeckCoordinate => ‖tz.val.2‖) :=
    continuous_norm.comp
      (continuous_snd.comp continuous_subtype_val)
  exact isClosed_le hz ht

/-- The two physical closed HALF-COLLARS cover the ENTIRE
actual open joint (t,z) original complex neck. Their
overlap is precisely the moving seam r(t)=||z||. -/
theorem OriginalFixedTwoCurvePlumbing.jointHalves_cover :
    P.jointOuterHalf ∪ P.jointInnerHalf = Set.univ := by
  ext tz
  simp only [OriginalFixedTwoCurvePlumbing.jointOuterHalf,
    OriginalFixedTwoCurvePlumbing.jointInnerHalf,
    Set.mem_union,Set.mem_setOf_eq,Set.mem_univ,iff_true]
  exact le_total (balancedRadius tz.val.1) ‖tz.val.2‖

/-- A continuous original relative complex-parameter
coordinate on the JOINT neck (it uses only the real t,
not a free radius). -/
theorem OriginalFixedTwoCurvePlumbing.jointParameter_continuous :
    Continuous P.jointParameter := by
  apply continuous_subtype_mk
  exact continuous_fst.comp continuous_subtype_val

/-- ACTUAL ORIGINAL positive pre-sewing cut point from
the same complex parameter t and the actual old plus
marked chart inverse at z. The radial witness is the
parameter-varying original balanced cut, not a fixed
independent annulus. -/
noncomputable def OriginalFixedTwoCurvePlumbing.jointPlusRawOfOuter
    (tz : P.JointNeckCoordinate)
    (h : balancedRadius tz.val.1 ≤ ‖tz.val.2‖) :
    P.TotalPreglued := by
  let t := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  let z : pl.NeckCoordinate :=
    ⟨tz.val.2,P.jointNeck_mem_fibre tz⟩
  have hr : Real.exp (P.logRadius t.val) ≤ ‖z.val‖ := by
    rw [P.exp_logRadius t.val t.property]
    exact h
  exact ⟨t,Sum.inl (pl.plusCutOfOuter z hr)⟩

/-- ACTUAL ORIGINAL negative pre-sewing cut point from
the same t and old negative marked chart inverse evaluated
at the HOLOMORPHIC joint reciprocal t/z. -/
noncomputable def OriginalFixedTwoCurvePlumbing.jointMinusRawOfInner
    (tz : P.JointNeckCoordinate)
    (h : ‖tz.val.2‖ ≤ balancedRadius tz.val.1) :
    P.TotalPreglued := by
  let t := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  let z : pl.NeckCoordinate :=
    ⟨tz.val.2,P.jointNeck_mem_fibre tz⟩
  have hr : ‖z.val‖ ≤ Real.exp (P.logRadius t.val) := by
    rw [P.exp_logRadius t.val t.property]
    exact h
  exact ⟨t,Sum.inr (pl.minusCutOfInner z hr)⟩

/-- The ORIGINAL constructed joint family neck map agrees
EXACTLY on its physical positive radial half with the
old positive original cut point's true total sewing class. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_outer
    (tz : P.JointNeckCoordinate)
    (h : balancedRadius tz.val.1 ≤ ‖tz.val.2‖) :
    P.jointNeckPoint tz =
      P.totalSewingProjection (P.jointPlusRawOfOuter tz h) := by
  let t := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  let z : pl.NeckCoordinate :=
    ⟨tz.val.2,P.jointNeck_mem_fibre tz⟩
  have hr : Real.exp (P.logRadius t.val) ≤ ‖z.val‖ := by
    rw [P.exp_logRadius t.val t.property]
    exact h
  change (⟨t,pl.neckPoint z⟩ : P.TotalPoints) =
    ⟨t,pl.inclPlus (pl.plusCutOfOuter z hr)⟩
  exact congrArg (fun y : pl.CutGlued =>
    (⟨t,y⟩ : P.TotalPoints)) (pl.neckPoint_outer z hr)

/-- The original family neck map on the CLOSED negative
half, INCLUDING the moving seam, agrees with the original
negative cut point's total sewing class by the previously
proved genuine fixed-t reciprocal seam equation. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_inner
    (tz : P.JointNeckCoordinate)
    (h : ‖tz.val.2‖ ≤ balancedRadius tz.val.1) :
    P.jointNeckPoint tz =
      P.totalSewingProjection (P.jointMinusRawOfInner tz h) := by
  let t := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  let z : pl.NeckCoordinate :=
    ⟨tz.val.2,P.jointNeck_mem_fibre tz⟩
  have hr : ‖z.val‖ ≤ Real.exp (P.logRadius t.val) := by
    rw [P.exp_logRadius t.val t.property]
    exact h
  change (⟨t,pl.neckPoint z⟩ : P.TotalPoints) =
    ⟨t,pl.inclMinus (pl.minusCutOfInner z hr)⟩
  exact congrArg (fun y : pl.CutGlued =>
    (⟨t,y⟩ : P.TotalPoints)) (pl.neckPoint_inner_of_le z hr)

/-- The ORIGINAL plus inverse chart map of (t,z) is
continuous into the TRUE total moving-cut prequotient
topology on the entire positive CLOSED half-neck.
Proof passes through the single FIXED original ambient
parameter×complex-curve product; this is joint continuity,
not a family of unrelated continuous fixed-t maps. -/
theorem OriginalFixedTwoCurvePlumbing.jointPlusRaw_continuous :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    Continuous (fun tz : P.jointOuterHalf =>
      P.jointPlusRawOfOuter tz.val tz.property) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  have hV : Continuous
      (fun tz : P.jointOuterHalf => tz.val.val.2) :=
    continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hT : Continuous
      (fun tz : P.jointOuterHalf =>
        P.jointParameter tz.val) :=
    P.jointParameter_continuous.comp continuous_subtype_val
  have hChart : Continuous
      (fun tz : P.jointOuterHalf =>
        P.plus.originalChart.symm tz.val.val.2) :=
    P.plus.originalChart.symm.continuousOn.comp_continuous
      hV (fun tz =>
        (P.jointNeck_mem_fibre tz.val).2.1)
  have hFixed : Continuous
      (fun tz : P.jointOuterHalf =>
        P.totalRawFixedCoordinates
          (P.jointPlusRawOfOuter tz.val tz.property)) := by
    change Continuous (fun tz : P.jointOuterHalf =>
      (P.jointParameter tz.val,
        Sum.inl (P.plus.originalChart.symm tz.val.val.2)))
    exact hT.prodMk (continuous_inl.comp hChart)
  exact (continuous_induced_rng).mpr hFixed

/-- The ORIGINAL negative side is likewise jointly
continuous into the real moving-cut prequotient.
Its old negative curve inverse chart is evaluated at
the simultaneously varying holomorphic coordinate t/z. -/
theorem OriginalFixedTwoCurvePlumbing.jointMinusRaw_continuous :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    Continuous (fun tz : P.jointInnerHalf =>
      P.jointMinusRawOfInner tz.val tz.property) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  have hV : Continuous
      (fun tz : P.jointInnerHalf => tz.val.val.2) :=
    continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hParam : Continuous
      (fun tz : P.jointInnerHalf => tz.val.val.1) :=
    continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hT : Continuous
      (fun tz : P.jointInnerHalf =>
        P.jointParameter tz.val) :=
    P.jointParameter_continuous.comp continuous_subtype_val
  have hZero : ∀ tz : P.jointInnerHalf,
      tz.val.val.2 ≠ 0 :=
    fun tz => P.jointNeck_z_ne_zero tz.val
  have hRecip : Continuous
      (fun tz : P.jointInnerHalf =>
        tz.val.val.1/tz.val.val.2) :=
    hParam.div hV hZero
  have hChart : Continuous
      (fun tz : P.jointInnerHalf =>
        P.minus.originalChart.symm
          (tz.val.val.1/tz.val.val.2)) :=
    P.minus.originalChart.symm.continuousOn.comp_continuous
      hRecip (fun tz =>
        (P.jointNeck_mem_fibre tz.val).2.2)
  have hFixed : Continuous
      (fun tz : P.jointInnerHalf =>
        P.totalRawFixedCoordinates
          (P.jointMinusRawOfInner tz.val tz.property)) := by
    change Continuous (fun tz : P.jointInnerHalf =>
      (P.jointParameter tz.val,
        Sum.inr (P.minus.originalChart.symm
          (tz.val.val.1/tz.val.val.2))))
    exact hT.prodMk (continuous_inr.comp hChart)
  exact (continuous_induced_rng).mpr hFixed

/-- The actual relative sewn-neck map is CONTINUOUS on the
whole physical positive CLOSED half in the genuine
parameter-dependent total sewn topology. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_continuousOn_outer :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    ContinuousOn P.jointNeckPoint P.jointOuterHalf := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  have hEqual :
      (fun tz : P.jointOuterHalf =>
        P.jointNeckPoint tz.val) =
      (fun tz : P.jointOuterHalf =>
        P.totalSewingProjection
          (P.jointPlusRawOfOuter tz.val tz.property)) := by
    funext tz
    exact P.jointNeckPoint_outer tz.val tz.property
  rw [continuousOn_iff_continuous_restrict,hEqual]
  exact P.totalSewingProjection_continuous.comp
    P.jointPlusRaw_continuous

/-- The same actual JOINT sewn map is continuous on the
negative CLOSED half, including the moving physical seam
where the ORIGINAL two representations coincide exactly. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_continuousOn_inner :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    ContinuousOn P.jointNeckPoint P.jointInnerHalf := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  have hEqual :
      (fun tz : P.jointInnerHalf =>
        P.jointNeckPoint tz.val) =
      (fun tz : P.jointInnerHalf =>
        P.totalSewingProjection
          (P.jointMinusRawOfInner tz.val tz.property)) := by
    funext tz
    exact P.jointNeckPoint_inner tz.val tz.property
  rw [continuousOn_iff_continuous_restrict,hEqual]
  exact P.totalSewingProjection_continuous.comp
    P.jointMinusRaw_continuous

/-- MAIN G1C-3B RELATIVE CONTINUITY ENDPOINT.
The ACTUAL original family neck map is JOINTLY CONTINUOUS
across the MOVING radius r(t)=sqrt(||t||), using only
the two ORIGINAL compact curves, their unchanged marked
holomorphic charts, the fixed ambient family topology
and the exact same original reciprocal seam.

Together with the independently proved joint open-map
and injectivity theorems, this establishes every
topological hypothesis of a true RELATIVE open embedding.

This theorem does NOT claim the entire total family is
a proper holomorphic complex surface or contains t=0. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_continuous :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous P.jointNeckPoint := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  have hBoth :=
    (P.jointNeckPoint_continuousOn_outer).union_of_isClosed
      P.jointNeckPoint_continuousOn_inner
      P.jointOuterHalf_isClosed P.jointInnerHalf_isClosed
  rw [P.jointHalves_cover] at hBoth
  exact continuousOn_univ.mp hBoth

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
