module

public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalCutQuotient
public import RequestProject.Archimedean.WentworthPlumbingParameterPolarSeam
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

/-!
# A TRUE neck-coordinate domain in BOTH original complex-fibre charts

The cut-and-sewn topological quotient was constructed from original
compact complex-fibre points. We now build its neck-coordinate
domain not from an abstract annulus, but from the INTERSECTION
of two ACTUAL original chart targets under the exact plumbing
transition z -> t/z.

A neck coordinate z must satisfy THREE genuine geometric facts:
 z!=0,
 z belongs to the plus original marked chart target,
 t/z belongs to the minus original marked chart target.

Every genuine balanced seam point satisfies all three; no
abstract nonempty chart domain is postulated. On the outer
half ||z|| >= sqrt(||t||), z maps to an ORIGINAL plus cut
point. On the inner half ||z|| <= sqrt(||t||), t/z maps
to an ORIGINAL minus cut point, whose radius is >= sqrt(||t||).

At equality BOTH maps give the EXACT SAME point of the
original two-curve glued QUOTIENT; the proof recovers theta
as the actual Complex.arg(z), applies the exact complex
polar identity, and uses the genuine original reciprocal
transition t/z. This is the overlap law needed for a
holomorphic neck atlas.

The resulting piecewise map from actual punctured neck
coordinates into the original glued carrier is constructed,
not assumed. Continuity, local bijectivity, holomorphic
coordinate charts and a family over varying t are still
independent proof obligations.

SOURCE ONLY, no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance originalNeckPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalNeckMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- The intersection of the TWO ACTUAL existing original
complex-fibre chart targets under the genuinely holomorphic
noncentral plumbing coordinate inversion z -> t/z. -/
def OriginalBalancedCutPlumbing.neckCoordinateSet : Set ℂ :=
  {z | z ≠ 0 ∧
    z ∈ pl.plus.originalChart.target ∧
    pl.t / z ∈ pl.minus.originalChart.target}

/-- Genuine neck coordinates are complex numbers meeting all
three original geometric chart/transition conditions. -/
abbrev OriginalBalancedCutPlumbing.NeckCoordinate :=
  {z : ℂ // z ∈ pl.neckCoordinateSet}

/-- The open-overlap target condition on each original side
is EXPLICIT in a neck coordinate's data; neither target is
replaced by a disk model or supplied local homeomorphism. -/
theorem OriginalBalancedCutPlumbing.neckCoordinate_conditions
    (z : pl.NeckCoordinate) :
    z.val ≠ 0 ∧
      z.val ∈ pl.plus.originalChart.target ∧
      pl.t / z.val ∈ pl.minus.originalChart.target :=
  z.property

/-- The norm of the ACTUAL original plumbing parameter is
precisely the square of the common cut radius exp(a). -/
theorem OriginalBalancedCutPlumbing.norm_parameter_eq_cutRadius_sq :
    ‖pl.t‖ = (Real.exp a)^2 := by
  calc
    ‖pl.t‖ = (balancedRadius pl.t)^2 :=
      (balancedRadius_sq pl.t).symm
    _ = (Real.exp a)^2 := by rw [← pl.hBalanced]

/-- If z is on the INNER half of the actual original plus
chart neck, its reciprocal w=t/z lies on the OUTER half of
the original minus chart neck.  This is the true physical
radius comparison, not an assumed transfer estimate. -/
theorem OriginalBalancedCutPlumbing.reciprocal_radius_ge
    (z : pl.NeckCoordinate)
    (hzInner : ‖z.val‖ ≤ Real.exp a) :
    Real.exp a ≤ ‖pl.t / z.val‖ := by
  have hzPos : 0 < ‖z.val‖ :=
    norm_pos_iff.mpr z.property.1
  have hrPos : 0 < Real.exp a := Real.exp_pos a
  rw [norm_div]
  apply (le_div_iff₀ hzPos).mpr
  calc
    Real.exp a * ‖z.val‖ ≤
      Real.exp a * Real.exp a :=
      mul_le_mul_of_nonneg_left hzInner hrPos.le
    _ = ‖pl.t‖ := by
      rw [pl.norm_parameter_eq_cutRadius_sq]
      ring

/-- For actual z with norm >= r, its inverse image under the
original PLUS compact-fibre chart lies in the original
cut exterior (not the deleted coordinate disk). -/
noncomputable def OriginalBalancedCutPlumbing.plusCutOfOuter
    (z : pl.NeckCoordinate)
    (hOuter : Real.exp a ≤ ‖z.val‖) :
    pl.plus.CutPoint := by
  refine ⟨pl.plus.originalChart.symm z.val, ?_⟩
  intro hSource
  rw [pl.plus.originalChart.right_inv z.property.2.1]
  exact hOuter

/-- For actual z with norm <= r, its reciprocal w=t/z
belongs to the original MINUS cut exterior.  The proof uses
the real inequality from the SAME plumbing parameter t. -/
noncomputable def OriginalBalancedCutPlumbing.minusCutOfInner
    (z : pl.NeckCoordinate)
    (hInner : ‖z.val‖ ≤ Real.exp a) :
    pl.minus.CutPoint := by
  refine ⟨pl.minus.originalChart.symm (pl.t / z.val), ?_⟩
  intro hSource
  rw [pl.minus.originalChart.right_inv z.property.2.2]
  exact pl.reciprocal_radius_ge z hInner

/-- The ORIGINAL plus marked holomorphic chart recovers the
neck coordinate EXACTLY on the retained outer half. -/
theorem OriginalBalancedCutPlumbing.plusCutOfOuter_chart
    (z : pl.NeckCoordinate)
    (hOuter : Real.exp a ≤ ‖z.val‖) :
    pl.plus.originalChart (pl.plusCutOfOuter z hOuter).val = z.val :=
  pl.plus.originalChart.right_inv z.property.2.1

/-- The ORIGINAL minus marked chart recovers the exact
reciprocal t/z on the retained inner half. -/
theorem OriginalBalancedCutPlumbing.minusCutOfInner_chart
    (z : pl.NeckCoordinate)
    (hInner : ‖z.val‖ ≤ Real.exp a) :
    pl.minus.originalChart (pl.minusCutOfInner z hInner).val =
      pl.t / z.val :=
  pl.minus.originalChart.right_inv z.property.2.2

/-- EACH original angular seam point belongs to the ACTUAL
joint chart-target neck coordinate set. Thus the overlap is
concretely nonempty and contains the whole physical seam,
not merely an abstract nonempty `Set`. -/
noncomputable def OriginalBalancedCutPlumbing.neckAtSeam
    (theta : ℝ) : pl.NeckCoordinate := by
  let z : ℂ := circlePoint (Real.exp a) theta
  have hZ : z ≠ 0 := by
    rw [pl.hBalanced]
    exact balanced_circlePoint_ne_zero pl.t pl.ht theta
  have hPlus : z ∈ pl.plus.originalChart.target :=
    pl.plus.seamCoordinate_mem_target theta
  have hMinus :
      pl.t / z ∈ pl.minus.originalChart.target := by
    have hCoord :
        pl.t / z =
        circlePoint (Real.exp a) (pl.t.arg-theta) := by
      rw [pl.hBalanced]
      exact plumbingExchange_balanced_circlePoint pl.t pl.ht theta
    rw [hCoord]
    exact pl.minus.seamCoordinate_mem_target _
  exact ⟨z, hZ, hPlus, hMinus⟩

/-- Every balanced-neck seam coordinate has true physical
radius exp(a), in the ACTUAL original + coordinate chart. -/
theorem OriginalBalancedCutPlumbing.neckAtSeam_norm
    (theta : ℝ) :
    ‖(pl.neckAtSeam theta).val‖ = Real.exp a :=
  circlePoint_norm (Real.exp a) theta (Real.exp_pos _).le

/-- The original complex polar formula identifies EVERY
neck point with physical radius r as a real angular seam point
of the actual complex parameter t.  Choosing theta=arg(z)
is valid because r>0, so z is nonzero. -/
theorem OriginalBalancedCutPlumbing.eq_circlePoint_of_norm_eq
    (z : ℂ) (hz : ‖z‖ = Real.exp a) :
    z = circlePoint (Real.exp a) z.arg := by
  have hPolar := Complex.norm_mul_exp_arg_mul_I z
  change (‖z‖ : ℂ) *
    Complex.exp (Complex.I * (z.arg : ℂ)) = z at hPolar
  rw [hz] at hPolar
  exact hPolar.symm

/-- At the physical balanced seam, the SAME original neck
coordinate z represents BOTH the original plus curve point
and the original minus curve point related by w=t/z.
Its two inverse-chart images coincide IN THE GENUINE CUT
SURFACE QUOTIENT, not as points of unrelated original curves. -/
theorem OriginalBalancedCutPlumbing.neck_seam_glues
    (z : pl.NeckCoordinate)
    (hBalancedNorm : ‖z.val‖ = Real.exp a) :
    pl.inclPlus (pl.plusCutOfOuter z hBalancedNorm.ge) =
    pl.inclMinus (pl.minusCutOfInner z hBalancedNorm.le) := by
  let theta : ℝ := z.val.arg
  have hPlusCoord :
      z.val = circlePoint (Real.exp a) theta :=
    pl.eq_circlePoint_of_norm_eq z.val hBalancedNorm
  have hMinusCoord :
      pl.t / z.val =
        circlePoint (Real.exp a) (pl.t.arg-theta) := by
    rw [hPlusCoord, pl.hBalanced]
    exact plumbingExchange_balanced_circlePoint pl.t pl.ht theta
  have hPlusPoint :
      pl.plusCutOfOuter z hBalancedNorm.ge =
        pl.plus.seamPoint theta := by
    apply Subtype.ext
    change pl.plus.originalChart.symm z.val =
      pl.plus.originalChart.symm
        (circlePoint (Real.exp a) theta)
    rw [hPlusCoord]
  have hMinusPoint :
      pl.minusCutOfInner z hBalancedNorm.le =
        pl.minus.seamPoint (pl.t.arg-theta) := by
    apply Subtype.ext
    change pl.minus.originalChart.symm (pl.t / z.val) =
      pl.minus.originalChart.symm
        (circlePoint (Real.exp a) (pl.t.arg-theta))
    rw [hMinusCoord]
  rw [hPlusPoint, hMinusPoint]
  exact pl.inclPlus_seam_eq_inclMinus theta

/-- A CONSTRUCTED two-sided neck coordinate map into the
ACTUAL quotient of the two ORIGINAL compact-fibre cut surfaces.

The outer half uses the ORIGINAL plus inverse chart; the
inner half uses the ORIGINAL minus inverse chart after the
holomorphic reciprocal transition t/z. At the separating
circle both choices are equal by the PRECEDING proved
quotient seam theorem. This is the genuine future local
analytic neck chart's underlying function, not an
independently supplied candidate homeomorphism. -/
noncomputable def OriginalBalancedCutPlumbing.neckPoint
    (z : pl.NeckCoordinate) : pl.CutGlued :=
  if h : Real.exp a ≤ ‖z.val‖ then
    pl.inclPlus (pl.plusCutOfOuter z h)
  else
    pl.inclMinus (pl.minusCutOfInner z
      (le_of_lt (lt_of_not_ge h)))

/-- On the strictly OUTER physical collar, the constructed
neck coordinate agrees EXACTLY with the ORIGINAL positive
compact-fibre chart inclusion. -/
theorem OriginalBalancedCutPlumbing.neckPoint_outer
    (z : pl.NeckCoordinate)
    (hOuter : Real.exp a ≤ ‖z.val‖) :
    pl.neckPoint z =
      pl.inclPlus (pl.plusCutOfOuter z hOuter) := by
  unfold OriginalBalancedCutPlumbing.neckPoint
  simp [hOuter]

/-- On the strictly INNER physical collar, the constructed
neck coordinate agrees with the ORIGINAL negative cap after
the reciprocal t/z map. No extra Fourier mode inversion
or arbitrary angular homeomorphism is supplied. -/
theorem OriginalBalancedCutPlumbing.neckPoint_inner
    (z : pl.NeckCoordinate)
    (hInner : ‖z.val‖ < Real.exp a) :
    pl.neckPoint z =
      pl.inclMinus (pl.minusCutOfInner z hInner.le) := by
  unfold OriginalBalancedCutPlumbing.neckPoint
  have hNot : ¬ Real.exp a ≤ ‖z.val‖ := not_le.mpr hInner
  simp [hNot]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
