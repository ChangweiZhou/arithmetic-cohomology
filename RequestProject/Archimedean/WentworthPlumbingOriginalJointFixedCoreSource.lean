module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalExteriorOpenCore
public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveRecut

set_option autoImplicit false

/-!
# TRUE FIXED ORIGINAL EXTERIOR CORES LIVE INSIDE EVERY SMALLER t-CUT

The first remaining relative-holomorphic-family obstruction was
not neck topology: the joint (t,z) neck is already a source-level
open embedding into the genuine moving-parameter sewn total
space. The obstruction was lifting the ORIGINAL two curve
cores coherently across ALL t.

The key geometric simplification is to keep the FIXED open
exterior of each original marked curve at the initial radius
R0=exp(a0), instead of trying to vary the core boundary with
sqrt(||t||). These open exteriors are genuine open subsets of
the SAME original compact projective complex curves, and they
are independent of t.

For all admissible nonzero t, r(t)=sqrt(||t||)<R0. Thus a
point outside the INITIAL cut disk remains in the exterior
of every smaller disk. The following definitions construct
the true total original positive/negative core maps

  D* × (C_plus minus closed disk R0) -> TotalPreglued -> TotalPoints
  D* × (C_minus minus closed disk R0) -> TotalPreglued -> TotalPoints.

They retain literally the same original complex point
and the same smoothing parameter. The total sewn quotient
is the one already built from the original reciprocal
seam relation, not a separate arbitrary family of charts.

These fixed open exteriors are not required to cover all
moving cuts on their own. The missing annulus
  r(t) <= |z| <= R0
will be covered by the ALREADY constructed joint neck
chart. This is why using fixed cores loses no total-space
points and permits truly jointly analytic (t,u) charts.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance originalFixedCorePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance originalFixedCoreMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The SAME original positive exterior outside the initial
CLOSED disk remains in the true original positive cut for
EVERY smaller noncentral original plumbing parameter. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusExterior_mem_recut
    (t : P.Parameter)
    (p : ComplexRationalPoint P.plus.C σ)
    (hp : p ∈ P.plus.originalExteriorOpen) :
    p ∈ (P.fibreData t.val t.property).plus.cutSet := by
  have hOld : p ∈ P.plus.cutSet :=
    P.plus.originalExteriorOpen_subset_cut hp
  intro hSource
  have hRadius : Real.exp a0 ≤
      ‖P.plus.originalChart p‖ :=
    hOld hSource
  change Real.exp (P.logRadius t.val) ≤
      ‖P.plus.originalChart p‖
  exact (Real.exp_le_exp.mpr
    (P.logRadius_lt_initial t.val t.property).le).trans hRadius

/-- The negative ORIGINAL compact curve's exterior is also
fixed for all the same noncentral parameters, without an
extra independently chosen family of cutoff circles. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusExterior_mem_recut
    (t : P.Parameter)
    (q : ComplexRationalPoint P.minus.C σ)
    (hq : q ∈ P.minus.originalExteriorOpen) :
    q ∈ (P.fibreData t.val t.property).minus.cutSet := by
  have hOld : q ∈ P.minus.cutSet :=
    P.minus.originalExteriorOpen_subset_cut hq
  intro hSource
  have hRadius : Real.exp a0 ≤
      ‖P.minus.originalChart q‖ :=
    hOld hSource
  change Real.exp (P.logRadius t.val) ≤
      ‖P.minus.originalChart q‖
  exact (Real.exp_le_exp.mpr
    (P.logRadius_lt_initial t.val t.property).le).trans hRadius

/-- The ACTUAL complex smoothing parameter and the ORIGINAL
positive compact projective curve's fixed OPEN exterior.
Neither factor depends on the moving balanced radius. -/
abbrev OriginalFixedTwoCurvePlumbing.FixedPlusCore :=
  P.Parameter ×
    {p : ComplexRationalPoint P.plus.C σ //
      p ∈ P.plus.originalExteriorOpen}

/-- The corresponding fixed open exterior on the other
ORIGINAL compact curve, using the SAME real parameter disk. -/
abbrev OriginalFixedTwoCurvePlumbing.FixedMinusCore :=
  P.Parameter ×
    {q : ComplexRationalPoint P.minus.C σ //
      q ∈ P.minus.originalExteriorOpen}

/-- Insert an ACTUAL fixed positive original exterior
point into the parameter-dependent cut prequotient,
with its true cut-membership proof from r(t)<R0. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fixedPlusCoreRaw
    (x : P.FixedPlusCore) : P.TotalPreglued :=
  ⟨x.1,Sum.inl
    ⟨x.2.val,P.fixedPlusExterior_mem_recut x.1 x.2.val x.2.property⟩⟩

/-- Same literal ORIGINAL negative complex-curve point
inserted into the TRUE moving-cut family. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fixedMinusCoreRaw
    (x : P.FixedMinusCore) : P.TotalPreglued :=
  ⟨x.1,Sum.inr
    ⟨x.2.val,P.fixedMinusExterior_mem_recut x.1 x.2.val x.2.property⟩⟩

/-- The original fixed positive exterior mapped to the
SAME global total family via the ACTUAL physical sewing
quotient; no auxiliary copy of a smoothed surface. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fixedPlusCoreIntoTotal
    (x : P.FixedPlusCore) : P.TotalPoints :=
  P.totalSewingProjection (P.fixedPlusCoreRaw x)

/-- The original fixed negative exterior mapped through
that SAME parameter-dependent true sewn quotient. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fixedMinusCoreIntoTotal
    (x : P.FixedMinusCore) : P.TotalPoints :=
  P.totalSewingProjection (P.fixedMinusCoreRaw x)

/-- The ORIGINAL positive family core preserves the
literal COMPLEX smoothing parameter. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCore_parameter
    (x : P.FixedPlusCore) :
    P.parameterProjection (P.fixedPlusCoreIntoTotal x) =
      x.1.val := rfl

/-- Likewise on the original negative fixed compact-curve core. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusCore_parameter
    (x : P.FixedMinusCore) :
    P.parameterProjection (P.fixedMinusCoreIntoTotal x) =
      x.1.val := rfl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
