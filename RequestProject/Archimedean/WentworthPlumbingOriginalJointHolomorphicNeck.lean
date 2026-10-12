module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalExplicitNeckAnnulus
public import RequestProject.Archimedean.WentworthPlumbingOriginalEmbeddedSeam
public import Mathlib.Analysis.Calculus.FDeriv.Basic

set_option autoImplicit false

/-!
# A JOINT original (t,z) holomorphic plumbing collar for ONE FIXED CURVE PAIR

The preceding modules constructed a compact Hausdorff cut-and-sewn
point carrier for each noncentral t, starting from one fixed pair
of ORIGINAL projective smooth complex curves and unchanged marked
charts/area data. They also produced the explicit ORIGINAL
two-sided neck annulus at each parameter:
  ||t|| / exp(b_minus) < ||z|| < exp(b_plus).

This file now places ALL those physical necks into ONE OPEN subset
of the actual complex parameter-coordinate product ℂ×ℂ:

 (t,z) with 0<||t||<exp(2*a0),
       ||t||/exp(b_minus)<||z||<exp(b_plus).

Both b_minus and b_plus are the FIXED original compact-curve
auxiliary chart cutoffs, not independently assigned values at t.

Every such pair has z!=0 and belongs to the ACTUAL original
two-chart fibrewise coordinate intersection: both original
chart inverse functions are defined at z and at t/z.

Crucially the original plumbing transition is JOINTLY
COMPLEX-DIFFERENTIABLE in (t,z), since it is the genuine
complex rational function (t,z) -> t/z and z never vanishes.
This is stronger than separate holomorphy at each t.

A parameter-preserving joint neck-point map into the
previously constructed DEPENDENT family of actual cut-and-sewn
point carriers is explicitly defined.

This is an OPEN HOLomorphic collar DOMAIN and source-level
relative-coordinate transition, not yet a holomorphic
manifold or a proper complex-analytic family X -> disk:
the Sigma total carrier still needs an analytic topology,
the neck maps' images must be shown open, and the gluing
with both original uncut core atlases must be proved.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- ONE open subset of ACTUAL ℂ×ℂ encoding all shrinking
original two-marked-curve analytic collars simultaneously.
There is no independently chosen neck radius at each t. -/
def OriginalFixedTwoCurvePlumbing.jointNeckSet :
    Set (ℂ × ℂ) :=
  {tz | P.admissible tz.1 ∧
    ‖tz.1‖ / Real.exp P.minus.b < ‖tz.2‖ ∧
    ‖tz.2‖ < Real.exp P.plus.b}

/-- The joint original parameter-space collar is OPEN
in ℂ×ℂ. This is the first actual two-variable analytic
topology input, unlike the previous indexed family of
disconnected point carriers. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckSet_isOpen :
    IsOpen P.jointNeckSet := by
  have hParam :
      IsOpen {tz : ℂ×ℂ | P.admissible tz.1} :=
    P.admissible_isOpen.preimage continuous_fst
  have hInner :
      IsOpen {tz : ℂ×ℂ |
        ‖tz.1‖ / Real.exp P.minus.b < ‖tz.2‖} :=
    isOpen_lt ((continuous_norm.comp continuous_fst).div_const _)
      (continuous_norm.comp continuous_snd)
  have hOuter :
      IsOpen {tz : ℂ×ℂ |
        ‖tz.2‖ < Real.exp P.plus.b} :=
    isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const
  change IsOpen
    ({tz : ℂ×ℂ | P.admissible tz.1} ∩
      {tz : ℂ×ℂ |
        ‖tz.1‖ / Real.exp P.minus.b < ‖tz.2‖} ∩
      {tz : ℂ×ℂ |
        ‖tz.2‖ < Real.exp P.plus.b})
  exact hParam.inter hInner |>.inter hOuter

/-- A genuine joint complex collar point consists of
its original NONZERO parameter and a complex coordinate
inside BOTH original marked chart domains. -/
abbrev OriginalFixedTwoCurvePlumbing.JointNeckCoordinate :=
  {tz : ℂ×ℂ // tz ∈ P.jointNeckSet}

/-- The complex physical neck coordinate is automatically
nonzero throughout the original punctured family collar.
This guarantees the genuine reciprocal holomorphic change
of coordinates is defined. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_z_ne_zero
    (tz : P.JointNeckCoordinate) :
    tz.val.2 ≠ 0 := by
  have ht : tz.val.1 ≠ 0 := tz.property.1.1
  have hInner : 0 <
      ‖tz.val.1‖ / Real.exp P.minus.b :=
    div_pos (norm_pos_iff.mpr ht) (Real.exp_pos _)
  exact norm_pos_iff.mp
    (hInner.trans tz.property.2.1)

/-- The actual parameter of a joint collar point, as an
element of the PREVIOUSLY CONSTRUCTED single fixed-curve
punctured complex parameter disk. -/
def OriginalFixedTwoCurvePlumbing.jointParameter
    (tz : P.JointNeckCoordinate) : P.Parameter :=
  ⟨tz.val.1, tz.property.1⟩

/-- At any joint collar point, the original z lies in the
actual TWO-ORIGINAL-CURVE chart intersection of the very
same sewn fibre constructed from that parameter t.

This is a derived original-chart membership theorem, NOT
a new hypothesis selecting an arbitrary analytically
parametrized family of abstract annuli. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_mem_fibre
    (tz : P.JointNeckCoordinate) :
    let t := P.jointParameter tz
    let pl := P.fibreData t.val t.property
    tz.val.2 ∈ pl.neckCoordinateSet := by
  dsimp only
  let t := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  have hAnnulus :
      tz.val.2 ∈ pl.uniformNeckAnnulus := by
    change ‖t.val‖ / Real.exp pl.minus.b < ‖tz.val.2‖ ∧
      ‖tz.val.2‖ < Real.exp pl.plus.b
    exact tz.property.2
  exact pl.uniformNeckAnnulus_subset_neck hAnnulus

/-- Genuine noncentral FAMILY plumbing transition:
 (t,z) -> t/z. It is the ORIGINAL same-coordinate function
 z_minus=t/z_plus, now varying jointly with the ACTUAL
 complex deformation parameter rather than separately at
 each fibre. -/
def OriginalFixedTwoCurvePlumbing.jointReciprocal
    (tz : ℂ×ℂ) : ℂ :=
  tz.1 / tz.2

/-- The ORIGINAL reciprocal sewing map is holomorphic
in BOTH complex variables at EVERY joint collar point.
This follows directly from the complex differentiable
quotient law and the genuinely nonzero z proved above.

The local inverse in each fixed nonzero t-fibre has
already been constructed by the original holomorphic
reciprocal involution. -/
theorem OriginalFixedTwoCurvePlumbing.jointReciprocal_differentiableAt
    (tz : P.JointNeckCoordinate) :
    DifferentiableAt ℂ P.jointReciprocal tz.val := by
  unfold OriginalFixedTwoCurvePlumbing.jointReciprocal
  exact (differentiableAt_fst.div differentiableAt_snd
    (P.jointNeck_z_ne_zero tz))

/-- The actual compact-fibre two-sided neck point map
now varies over the SAME original fixed curve-pair
parameter space, and lands in the already constructed
DEPENDENT set-level total family of original sewn fibres.

No externally supplied identification of unrelated
t-dependent compact curves is used, since the original
curve and chart data are definitionally fixed. -/
noncomputable def OriginalFixedTwoCurvePlumbing.jointNeckPoint
    (tz : P.JointNeckCoordinate) : P.TotalPoints := by
  let t : P.Parameter := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  let z : pl.NeckCoordinate :=
    ⟨tz.val.2, P.jointNeck_mem_fibre tz⟩
  exact ⟨t, pl.neckPoint z⟩

/-- This actual global FAMILY neck map is precisely OVER
the original complex deformation parameter t: projecting
any original sewn neck point recovers the SAME t. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_over_parameter
    (tz : P.JointNeckCoordinate) :
    P.parameterProjection (P.jointNeckPoint tz) = tz.val.1 :=
  rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
