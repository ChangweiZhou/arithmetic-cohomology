module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveRecut
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# ONE FIXED PAIR of original marked compact curves, ALL small t != 0 fibres

The previous global quotient construction was at a fixed t
and the prior cap inputs were permitted to vary with t.
This module corrects that distinction and constructs a
single mathematically meaningful INDEXED FAMILY OF GENUINE
CUT-AND-SEWN POINT CARRIERS from ONE FIXED PAIR of original
compact complex-curve fibres and their ORIGINAL marked charts.

Fix a logarithmic radius a0 and two original compact exteriors
whose closed coordinate disks of radius exp(a0) are contained
in the actual holomorphic charts. For every nonzero complex t
with ||t|| < exp(2*a0), define
  r(t) = sqrt(||t||), a(t) = log(r(t)).
By the actual complex polar identity,
  exp(a(t)) = r(t),  a(t) < a0.
Re-cut EACH FIXED original compact curve at a(t), then take
the primitive quotient of the two actual cut carriers by the
true boundary relation z_plus*z_minus=t.

All fibres use EXACTLY the same original algebraic curves,
smooth fibres, coordinate charts, area density, frame data
and outer chart cutoff. Only the removed disks and their
actual seam point relation vary with t.

This is an explicit t-indexed geometric family of UNDERLYING
POINT CARRIERS, not a holomorphic proper smooth family:
continuity/holomorphy in t of the total space, its local
analytic atlas, and relative complex structure are precisely
the next open G1C gates. We do NOT silently claim these.

SOURCE ONLY, no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

/-- Two ACTUAL original compact complex-curve fibres with
FIXED original coordinate charts and harmonic area geometry,
admissible at one common positive initial cut radius exp(a0).
There is NO new curve or chart choice at each t. -/
structure OriginalFixedTwoCurvePlumbing (a0 : ℝ) where
  plus : OriginalCompactExteriorCap σ a0
  minus : OriginalCompactExteriorCap σ a0

variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The ORIGINAL SMALL PUNCTURED COMPLEX PARAMETER DISK
on which both original charts contain the balanced neck. -/
def OriginalFixedTwoCurvePlumbing.admissible (t : ℂ) : Prop :=
  t ≠ 0 ∧ ‖t‖ < (Real.exp a0)^2

/-- Logarithmic balanced cut radius at the ACTUAL parameter,
not a separately chosen auxiliary Fourier radius. -/
noncomputable def OriginalFixedTwoCurvePlumbing.logRadius
    (t : ℂ) : ℝ :=
  Real.log (balancedRadius t)

/-- The genuine balanced log radius stays strictly below
the FIXED initial chart radius for every admissible t.
Therefore both pre-existing original compact-fibre charts
remain valid as the neck shrinks. -/
theorem OriginalFixedTwoCurvePlumbing.logRadius_lt_initial
    (t : ℂ) (ht : P.admissible t) :
    P.logRadius t < a0 := by
  have hrpos : 0 < balancedRadius t :=
    balancedRadius_pos t ht.1
  have hRpos : 0 < Real.exp a0 := Real.exp_pos a0
  have hSq : (balancedRadius t)^2 < (Real.exp a0)^2 := by
    rw [balancedRadius_sq]
    exact ht.2
  have hRadius : balancedRadius t < Real.exp a0 := by
    by_contra hn
    have hge : Real.exp a0 ≤ balancedRadius t :=
      le_of_not_gt hn
    nlinarith [sq_nonneg (balancedRadius t - Real.exp a0)]
  have hLog :=
    Real.log_lt_log hrpos hRadius
  simpa only [OriginalFixedTwoCurvePlumbing.logRadius,
    Real.log_exp] using hLog

/-- The changing inner cut is EXACTLY the physical balanced
neck radius sqrt(||t||), with NO extra metric scale. -/
theorem OriginalFixedTwoCurvePlumbing.exp_logRadius
    (t : ℂ) (ht : P.admissible t) :
    Real.exp (P.logRadius t) = balancedRadius t := by
  unfold OriginalFixedTwoCurvePlumbing.logRadius
  exact Real.exp_log (balancedRadius_pos t ht.1)

/-- From ONE fixed original marked pair, manufacture the
TWO original compact exteriors at the ACTUAL smaller radius
and instantiate the original geometric cut-and-sewn quotient.
The original curves/charts/area densities are definitionally
preserved by `OriginalCompactExteriorCap.recut`. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fibreData
    (t : ℂ) (ht : P.admissible t) :
    OriginalBalancedCutPlumbing σ (P.logRadius t) where
  plus := P.plus.recut (P.logRadius t)
    (P.logRadius_lt_initial t ht).le
  minus := P.minus.recut (P.logRadius t)
    (P.logRadius_lt_initial t ht).le
  t := t
  ht := ht.1
  hBalanced := P.exp_logRadius t ht

/-- Every noncentral fibre retains the EXACT SAME ORIGINAL
algebraic/projective positive curve as the reference member;
this is not just an unspecified isomorphism of point sets. -/
@[simp] theorem OriginalFixedTwoCurvePlumbing.fibre_plus_curve
    (t : ℂ) (ht : P.admissible t) :
    (P.fibreData t ht).plus.C = P.plus.C := rfl

/-- And the negative ORIGINAL algebraic curve is unchanged
throughout the same punctured parameter disk. -/
@[simp] theorem OriginalFixedTwoCurvePlumbing.fibre_minus_curve
    (t : ℂ) (ht : P.admissible t) :
    (P.fibreData t ht).minus.C = P.minus.C := rfl

/-- The actual first and second auxiliary larger chart cutoffs
are FIXED even though the balanced seam radius depends on t. -/
@[simp] theorem OriginalFixedTwoCurvePlumbing.fibre_plus_outerRadius
    (t : ℂ) (ht : P.admissible t) :
    (P.fibreData t ht).plus.b = P.plus.b := rfl

@[simp] theorem OriginalFixedTwoCurvePlumbing.fibre_minus_outerRadius
    (t : ℂ) (ht : P.admissible t) :
    (P.fibreData t ht).minus.b = P.minus.b := rfl

/-- Parameter space of the actual NONZERO complex deformation:
a SUBTYPE of a FIXED complex disk, not a formal index set. -/
abbrev OriginalFixedTwoCurvePlumbing.Parameter :=
  {t : ℂ // P.admissible t}

/-- The exact TWO-CURVE CUT-AND-SEWN original fibre carrier
over ONE point of the genuine punctured complex parameter
disk, constructed from the SAME original projective curves. -/
abbrev OriginalFixedTwoCurvePlumbing.Fibre
    (t : P.Parameter) : Type _ :=
  (P.fibreData t.val t.property).CutGlued

/-- The set-level TOTAL SPACE over the ACTUAL punctured
complex t-disk, using the genuinely constructed sewn
cut compact-fibre point carrier at each parameter. -/
abbrev OriginalFixedTwoCurvePlumbing.TotalPoints : Type _ :=
  (t : P.Parameter) × (P.Fibre t)

/-- Projection of the set-level indexed sewn family to
its ACTUAL original complex plumbing parameter. No
false topological/scheme smoothness is included. -/
def OriginalFixedTwoCurvePlumbing.parameterProjection :
    P.TotalPoints → ℂ :=
  fun ⟨t, _⟩ => t.val

/-- Every admissible t has an ACTUAL sewn point carrier with
a genuine original positive marked seam point. This is a
nonemptiness statement about the TWO ORIGINAL complex curves,
not the existence of an abstract one-point model fibre. -/
theorem OriginalFixedTwoCurvePlumbing.parameterProjection_surjective_to_disk
    (t : P.Parameter) :
    ∃ x : P.TotalPoints, P.parameterProjection x = t.val := by
  let pl := P.fibreData t.val t.property
  let p : pl.CutGlued :=
    pl.inclPlus (pl.plus.seamPoint 0)
  exact ⟨⟨t, p⟩, rfl⟩

/-- On EVERY actual nonzero parameter, the geometric quotient
identifies precisely the original two component points
satisfying the SAME reciprocal plumbing equation z_plus*z_minus=t. -/
theorem OriginalFixedTwoCurvePlumbing.all_fibres_seam_equation
    (t : P.Parameter) (theta : ℝ) :
    let pl := P.fibreData t.val t.property
    pl.plus.originalChart (pl.plus.seamPoint theta).val *
      pl.minus.originalChart
        (pl.minus.seamPoint (t.val.arg-theta)).val = t.val := by
  dsimp only
  exact (P.fibreData t.val t.property).seam_coordinates_product theta

/-- No fibre in this fixed two-original-curve family collapses
distinct original positive cut-surface points. The proof reuses
the separately proved ACTUAL equivalence-generated noncollapse
theorem, not an assumed embedding of model fibres. -/
theorem OriginalFixedTwoCurvePlumbing.all_fibres_plus_nocollapse
    (t : P.Parameter) :
    Function.Injective
      (P.fibreData t.val t.property).inclPlus :=
  (P.fibreData t.val t.property).inclPlus_injective

/-- Likewise there is no spurious collapse on the negative
original compact curve in any admissible sewn fibre. -/
theorem OriginalFixedTwoCurvePlumbing.all_fibres_minus_nocollapse
    (t : P.Parameter) :
    Function.Injective
      (P.fibreData t.val t.property).inclMinus :=
  (P.fibreData t.val t.property).inclMinus_injective

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
