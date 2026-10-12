module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenChart
public import RequestProject.Archimedean.WentworthPlumbingOriginalOpenCoreNeckCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckAnalyticOverlap
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false

/-!
# Exact analytic transition of the sewn neck chart with BOTH ORIGINAL curve charts

We now have:
  - actual original compact complex-curve point spaces and their
    original open marked holomorphic coordinate charts;
  - an actual Hausdorff cut-and-sewn quotient from their original
    t/z boundary matching;
  - the source-level OPEN EMBEDDING neckPoint on the complete
    noncentral joint original chart target intersection;
  - its constructed ACTUAL OpenPartialHomeomorph neckChart
    CutGlued ⇀ ℂ, not an abstract chart hypothesis;
  - an open cover by the two ORIGINAL curve cores and the neck.

This file identifies the coordinate changes in the two
physical halves DIRECTLY on original marked-curve points:

POSITIVE original side: the neck coordinate equals the
unchanged original plus curve chart value z_plus. Transition
is the complex identity.

NEGATIVE original side: the neck coordinate equals
t/z_minus, where z_minus is the unchanged ORIGINAL minus
curve chart value. Transition is the actual holomorphic
reciprocal t/w, with the already proved derivative -t/w²
and a nonzero denominator throughout the original overlap.

The equalities are on the genuine sewn quotient using the
previous OPEN neck chart, not just detached scalar formulae.
They fix both the analytic sign and phase of the original
complex plumbing seam.

They are sufficient local compatibility inputs for an eventual
whole-surface holomorphic atlas, but this module does NOT yet
provide a global ChartedSpace / IsManifold construction nor
a jointly holomorphic t-family.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance originalTransitionPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalTransitionMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- The actual OPEN PARTIAL HOMEOMORPHISM neck chart of the sewn
quotient is the true INVERSE of the previously constructed
original piecewise neckPoint coordinate map. It evaluates
to EXACTLY z on every original complex neck coordinate. -/
theorem OriginalBalancedCutPlumbing.originalNeckOpenChart_apply_neckPoint
    (z : pl.NeckCoordinate) :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    pl.originalNeckOpenChart (pl.neckPoint z) = z.val := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  letI : Nonempty pl.NeckCoordinate := pl.neckCoordinate_nonempty
  let s : TopologicalSpace.Opens ℂ :=
    ⟨pl.neckCoordinateSet,pl.neckCoordinateSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(pl.neckAtSeam 0).val,(pl.neckAtSeam 0).property⟩⟩
  let E : OpenPartialHomeomorph pl.NeckCoordinate pl.CutGlued :=
    pl.neckPoint_isOpenEmbedding.toOpenPartialHomeomorph pl.neckPoint
  change (E.symm.trans (s.openPartialHomeomorphSubtypeCoe hs))
      (pl.neckPoint z) = z.val
  rw [OpenPartialHomeomorph.trans_apply,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- On the retained ORIGINAL positive complex-curve collar,
the global neck chart is EXACTLY the original marked
holomorphic coordinate chart: transition = identity. -/
theorem OriginalBalancedCutPlumbing.originalNeckChart_plus_transition
    (z : pl.NeckCoordinate)
    (hOuter : Real.exp a ≤ ‖z.val‖) :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    pl.originalNeckOpenChart
        (pl.inclPlus (pl.plusCutOfOuter z hOuter)) =
    pl.plus.originalChart
        (pl.plusCutOfOuter z hOuter).val := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  rw [← pl.neckPoint_outer z hOuter,
      pl.originalNeckOpenChart_apply_neckPoint,
      pl.plusCutOfOuter_chart]

/-- On the retained ORIGINAL negative complex-curve collar,
the SAME global neck chart has coordinate t/w with w the
original minus chart coordinate, not its complex conjugate
or an arbitrary reverse angular Fourier symbol. -/
theorem OriginalBalancedCutPlumbing.originalNeckChart_minus_transition
    (z : pl.NeckCoordinate)
    (hInner : ‖z.val‖ ≤ Real.exp a) :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    pl.originalNeckOpenChart
        (pl.inclMinus (pl.minusCutOfInner z hInner)) =
      pl.t / pl.minus.originalChart
        (pl.minusCutOfInner z hInner).val := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  rw [← pl.neckPoint_inner_of_le z hInner,
      pl.originalNeckOpenChart_apply_neckPoint,
      pl.minusCutOfInner_chart]
  exact (plumbingExchange_involutive
    pl.t z.val pl.ht z.property.1).symm

/-- ORIGINAL negative-to-global-neck complex transition
has the TRUE Wentworth holomorphic derivative, not the
derivative of the orientation-reversed real angular map.

On the minus chart coordinate w !=0, the transition
w -> t/w is genuinely complex differentiable. -/
theorem OriginalBalancedCutPlumbing.originalMinus_to_neck_hasDerivAt
    (w : ℂ) (hw : w ≠ 0) :
    HasDerivAt (fun x : ℂ => pl.t/x) (-pl.t/w^2) w :=
  ArithCoh.Archimedean.WentworthReverse.plumbing_coordinate_hasDerivAt
    pl.t w hw

/-- For the actual ORIGINAL noncentral plumbing parameter,
the negative-to-neck transition has nonvanishing complex
Jacobian on EVERY valid original minus chart coordinate. -/
theorem OriginalBalancedCutPlumbing.originalMinus_to_neck_jacobian_ne_zero
    (w : ℂ) (hw : w ≠ 0) :
    -pl.t/w^2 ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr pl.ht) (pow_ne_zero 2 hw)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
