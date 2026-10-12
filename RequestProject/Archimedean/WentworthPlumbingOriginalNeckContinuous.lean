module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckInjective
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalHausdorff
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Piecewise

set_option autoImplicit false

/-!
# Continuity of the CONSTRUCTED original holomorphic-neck quotient map

The original two-curve global point quotient and true reciprocal
coordinate target intersection have already been built. The
piecewise neckPoint z:NeckCoordinate -> X_t^cut sends:
  ||z|| >= r to the plus original inverse marked chart,
  ||z|| <  r to the minus original inverse chart at t/z.

Its injectivity is already proved from the exact original
geometric sewing noncollapse theorem; neither this continuity
proof nor the previous one assumes a chart embedding.

This file proves continuity in the ACTUAL FINAL quotient topology.
Both ORIGINAL cut surface injections are continuous by the
genuine quotient projection. On each CLOSED physical half-neck,
neckPoint agrees with the corresponding original inverse-chart
map, continuous into that original cut surface. On the balanced
circle, both values are equal IN THE QUOTIENT by the proved
original seam equation. The closed-set pasting lemma supplies
continuity of the complete neckPoint.

No freely chosen analytic manifold chart, abstract gluing
homeomorphism, or continuity assumption is provided.

Combined with the already proved neckPoint injection this
leaves the single local chart-topology step: openness of its
image and continuity of the local inverse. Only after that
can the holomorphic atlas be attached to the original quotient.

SOURCE ONLY; no Lean/lake compilation, Actions or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance neckContinuousPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance neckContinuousMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- The inclusion of the ACTUAL positive original cut compact
curve into the physically sewn quotient is continuous for
its true final quotient topology, rather than a new assumed
boundary inclusion property. -/
theorem OriginalBalancedCutPlumbing.inclPlus_continuous :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    Continuous pl.inclPlus := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.continuous_quotient_projection.comp continuous_inl

/-- Likewise for the ORIGINAL negative cut compact curve.
Both maps use the SAME primitive quotient and true seam. -/
theorem OriginalBalancedCutPlumbing.inclMinus_continuous :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    Continuous pl.inclMinus := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.continuous_quotient_projection.comp continuous_inr

/-- CLOSED positive-side half of the original open two-chart
neck target; it retains the balanced physical seam. -/
def OriginalBalancedCutPlumbing.neckOuterHalf :
    Set pl.NeckCoordinate :=
  {z | Real.exp a ≤ ‖z.val‖}

/-- CLOSED negative-side half, also including the physical
seam; their union covers EVERY valid original neck coordinate. -/
def OriginalBalancedCutPlumbing.neckInnerHalf :
    Set pl.NeckCoordinate :=
  {z | ‖z.val‖ ≤ Real.exp a}

theorem OriginalBalancedCutPlumbing.neckOuterHalf_isClosed :
    IsClosed pl.neckOuterHalf :=
  isClosed_le continuous_const
    (continuous_norm.comp continuous_subtype_val)

theorem OriginalBalancedCutPlumbing.neckInnerHalf_isClosed :
    IsClosed pl.neckInnerHalf :=
  isClosed_le (continuous_norm.comp continuous_subtype_val)
    continuous_const

/-- The original physical collar divides into TWO CLOSED
half-necks whose overlap is exactly the balanced seam. -/
theorem OriginalBalancedCutPlumbing.neck_halves_cover :
    pl.neckOuterHalf ∪ pl.neckInnerHalf = Set.univ := by
  ext z
  simp only [OriginalBalancedCutPlumbing.neckOuterHalf,
    OriginalBalancedCutPlumbing.neckInnerHalf,
    Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact le_total (Real.exp a) ‖z.val‖ |>.imp_right
    (fun h => le_of_not_ge h)

/-- At the balanced boundary the original neckPoint definition
uses the PLUS side, but its value ALSO equals the actual original
MINUS inverse chart, by the proved physical seam equation.

Thus on the ENTIRE CLOSED INNER HALF (including the seam), the
same function is represented by a continuous original minus
chart map. This avoids the standard invalid gluing of two
functions that merely agree almost everywhere. -/
theorem OriginalBalancedCutPlumbing.neckPoint_inner_of_le
    (z : pl.NeckCoordinate)
    (hz : ‖z.val‖ ≤ Real.exp a) :
    pl.neckPoint z =
      pl.inclMinus (pl.minusCutOfInner z hz) := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · exact pl.neckPoint_inner z hlt
  · have hOut : Real.exp a ≤ ‖z.val‖ := heq.ge
    rw [pl.neckPoint_outer z hOut]
    exact pl.neck_seam_glues z heq

/-- On its entire CLOSED OUTER HALF, the genuine neckPoint
is the original plus chart inverse, followed by the already
continuous ORIGINAL cut-to-glued map. -/
theorem OriginalBalancedCutPlumbing.neckPoint_continuousOn_outer :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    ContinuousOn pl.neckPoint pl.neckOuterHalf := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  have hVal :
      Continuous (fun z : pl.neckOuterHalf => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hChart :
      Continuous (fun z : pl.neckOuterHalf =>
        pl.plus.originalChart.symm z.val.val) :=
    pl.plus.originalChart.symm.continuousOn.comp_continuous
      hVal (fun z => z.val.property.2.1)
  have hCut :
      Continuous (fun z : pl.neckOuterHalf =>
        pl.plusCutOfOuter z.val z.property) :=
    continuous_subtype_mk _ hChart
  have hIncl :
      Continuous (fun z : pl.neckOuterHalf =>
        pl.inclPlus (pl.plusCutOfOuter z.val z.property)) :=
    pl.inclPlus_continuous.comp hCut
  have hEq :
      (fun z : pl.neckOuterHalf => pl.neckPoint z.val) =
      (fun z : pl.neckOuterHalf =>
        pl.inclPlus (pl.plusCutOfOuter z.val z.property)) := by
    funext z
    exact pl.neckPoint_outer z.val z.property
  rw [continuousOn_iff_continuous_restrict, hEq]
  exact hIncl

/-- On its entire CLOSED INNER HALF, the same original
neckPoint agrees with the original minus chart inverse
after the genuine holomorphic reciprocal map t/z. -/
theorem OriginalBalancedCutPlumbing.neckPoint_continuousOn_inner :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    ContinuousOn pl.neckPoint pl.neckInnerHalf := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  have hVal :
      Continuous (fun z : pl.neckInnerHalf => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hNoZero (z : pl.neckInnerHalf) : z.val.val ≠ 0 :=
    z.val.property.1
  have hRecip :
      Continuous (fun z : pl.neckInnerHalf =>
        pl.t / z.val.val) :=
    continuous_const.div hVal hNoZero
  have hChart :
      Continuous (fun z : pl.neckInnerHalf =>
        pl.minus.originalChart.symm (pl.t / z.val.val)) :=
    pl.minus.originalChart.symm.continuousOn.comp_continuous
      hRecip (fun z => z.val.property.2.2)
  have hCut :
      Continuous (fun z : pl.neckInnerHalf =>
        pl.minusCutOfInner z.val z.property) :=
    continuous_subtype_mk _ hChart
  have hIncl :
      Continuous (fun z : pl.neckInnerHalf =>
        pl.inclMinus (pl.minusCutOfInner z.val z.property)) :=
    pl.inclMinus_continuous.comp hCut
  have hEq :
      (fun z : pl.neckInnerHalf => pl.neckPoint z.val) =
      (fun z : pl.neckInnerHalf =>
        pl.inclMinus (pl.minusCutOfInner z.val z.property)) := by
    funext z
    exact pl.neckPoint_inner_of_le z.val z.property
  rw [continuousOn_iff_continuous_restrict, hEq]
  exact hIncl

/-- MAIN continuity endpoint: the ACTUAL two-sided original
reciprocal-coordinate neckPoint is continuous as a map
from its OPEN complex neck target to the TRUE final
quotient topology of both original compact cut curves.

The closed halves' maps agree on their balanced seam by
the actual quotient seam theorem; original cut inclusion
continuity and two-original-chart inverse continuity
supply each piece. There is NO separately assumed
continuous or holomorphic sewing map. -/
theorem OriginalBalancedCutPlumbing.neckPoint_continuous :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    Continuous pl.neckPoint := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  have hBoth :=
    (pl.neckPoint_continuousOn_outer).union_of_isClosed
      pl.neckPoint_continuousOn_inner
      pl.neckOuterHalf_isClosed pl.neckInnerHalf_isClosed
  rw [pl.neck_halves_cover] at hBoth
  exact continuousOn_univ.mp hBoth

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
