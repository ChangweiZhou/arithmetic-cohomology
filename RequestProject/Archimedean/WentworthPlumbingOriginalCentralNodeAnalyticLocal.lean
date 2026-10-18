module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointHolomorphicNeck
public import RequestProject.Mumford.NodeCotangentDefect
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# The genuine analytic LOCAL NODE MODEL zw=t for the SAME original marked curves

Unlike a central point-set quotient, the complex-analytic node is
a singular FIBRE of a smooth TWO-COMPLEX-DIMENSIONAL total space.
Its intrinsic local coordinates are (z,w), and the actual family
projection is the multiplication map (z,w) ↦ zw.

Fix the same pair P of original compact projective complex
curves, with their ACTUAL marked coordinate charts and
unchanged outer bounds b_plus,b_minus, and the SAME base
radius exp(a0). Define the open local smoothing region

  Ω = {(z,w) ∈ ℂ² :
        |z| < exp(P.plus.b), |w| < exp(P.minus.b),
        |zw| < exp(2*a0) }.

The local total map is π(z,w)=zw. Its GRAPH in
ℂ³ has equation t=zw, not an externally postulated
one-parameter family of abstract annuli.

The special fibre π⁻¹(0) is EXACTLY the union of the
two coordinate axes, meeting at the UNIQUE point (0,0).
The two actual marked original curves will attach to
those axes by their PREVIOUSLY built original inverse
marked-chart maps, in later source modules.

The old Mumford node algebra is REUSED, not duplicated:
  ArithCoh.Mumford.NodeRing ℂ 0 =
    ℂ[x,y]/(xy), with the proven relation x*y=0.
A later bridge will identify its original two axes and
the polynomial coordinate identities with this analytic
local model.

No GLOBAL extension to t=0 is claimed here. The genuine
gluing into the old noncentral family, the structure
sheaf/local-ring identification, properness and flatness
across zero remain explicit subsequent mathematical gates.

SOURCE ONLY: no Lean compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The exact ACTUAL original-chart local nodal smoothing domain
bounded by the two unchanged outer chart radii and the ORIGINAL
base t-disk, not an independently selected local node radius. -/
def OriginalFixedTwoCurvePlumbing.centralNodeLocalSet : Set (ℂ × ℂ) :=
  {zw |
    ‖zw.1‖ < Real.exp P.plus.b ∧
    ‖zw.2‖ < Real.exp P.minus.b ∧
    ‖zw.1 * zw.2‖ < (Real.exp a0)^2}

/-- The local analytic smoothing chart domain is OPEN in complex
TWO-space, including its full t=0 axes near the original node. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeLocalSet_isOpen :
    IsOpen P.centralNodeLocalSet := by
  have hPlus : IsOpen {zw : ℂ × ℂ | ‖zw.1‖ < Real.exp P.plus.b} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hMinus : IsOpen {zw : ℂ × ℂ | ‖zw.2‖ < Real.exp P.minus.b} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hBase :
      IsOpen {zw : ℂ × ℂ | ‖zw.1 * zw.2‖ < (Real.exp a0)^2} :=
    isOpen_lt
      (continuous_norm.comp (continuous_fst.mul continuous_snd))
      continuous_const
  change IsOpen
    ({zw : ℂ × ℂ | ‖zw.1‖ < Real.exp P.plus.b} ∩
      {zw : ℂ × ℂ | ‖zw.2‖ < Real.exp P.minus.b} ∩
      {zw : ℂ × ℂ | ‖zw.1 * zw.2‖ < (Real.exp a0)^2})
  exact (hPlus.inter hMinus).inter hBase

/-- The genuine local smoothing points have complex coordinates
(z,w) on a neighborhood of the original central marked pair. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralNodeLocal :=
  {zw : ℂ × ℂ // zw ∈ P.centralNodeLocalSet}

/-- The actual local smoothing projection `t=zw`, now defined
INCLUDING t=0, unlike the previous punctured-only total family. -/
def OriginalFixedTwoCurvePlumbing.centralNodeParameter
    (zw : P.CentralNodeLocal) : ℂ :=
  zw.val.1 * zw.val.2

/-- The local node chart uses exactly the same ORIGINAL base disk,
and includes t=0 without ever selecting a branch of sqrt(t). -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeParameter_admissible_disk
    (zw : P.CentralNodeLocal) :
    ‖P.centralNodeParameter zw‖ < (Real.exp a0)^2 :=
  zw.property.2.2

/-- The full local two-variable parameter function is jointly
complex ANALYTIC; the total surface itself is an open subset
of ℂ², even though its central FIBRE will be nodal. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeParameter_analyticOnNhd :
    AnalyticOnNhd ℂ
      (fun zw : ℂ × ℂ => zw.1 * zw.2) P.centralNodeLocalSet := by
  intro zw hzw
  exact analyticAt_fst.mul analyticAt_snd

/-- The origin is a genuine point of the LOCAL original
node smoothing chart, i.e. its proposed central singularity. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeLocal_origin :
    ((0 : ℂ),(0 : ℂ)) ∈ P.centralNodeLocalSet := by
  change (‖(0 : ℂ)‖ < Real.exp P.plus.b ∧
    ‖(0 : ℂ)‖ < Real.exp P.minus.b ∧
    ‖(0 : ℂ) * (0 : ℂ)‖ < (Real.exp a0)^2)
  simp [Real.exp_pos, pow_pos]

/-- The t=0 LOCAL analytic fibre is exactly the union of the
two coordinate axes z=0 or w=0, without a thickened disk
or any spurious identified points. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeFibre_iff_axes
    (zw : P.CentralNodeLocal) :
    P.centralNodeParameter zw = 0 ↔
      zw.val.1 = 0 ∨ zw.val.2 = 0 := by
  change zw.val.1 * zw.val.2 = 0 ↔ _
  exact mul_eq_zero

/-- The local central plus branch is the genuine axis w=0.
The actual marked positive coordinate z is not collapsed. -/
def OriginalFixedTwoCurvePlumbing.centralLocalPlusAxis :
    Set P.CentralNodeLocal :=
  {zw | zw.val.2 = 0}

/-- The local central minus branch is the genuine axis z=0,
retaining the original negative marked coordinate w. -/
def OriginalFixedTwoCurvePlumbing.centralLocalMinusAxis :
    Set P.CentralNodeLocal :=
  {zw | zw.val.1 = 0}

/-- EXACT two-branch description of the local t=0 fibre. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeFibre_eq_axes :
    {zw : P.CentralNodeLocal | P.centralNodeParameter zw = 0} =
      P.centralLocalPlusAxis ∪ P.centralLocalMinusAxis := by
  ext zw
  rw [P.centralNodeFibre_iff_axes]
  exact or_comm

/-- The two LOCAL central branches intersect at the one genuine
coordinate origin and NOWHERE ELSE; this is the point-set
ordinary-double-point property rather than an assertion
based only on a suggestive local equation name. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalAxes_intersection :
    P.centralLocalPlusAxis ∩ P.centralLocalMinusAxis =
      {zw : P.CentralNodeLocal | zw.val = ((0 : ℂ),(0 : ℂ))} := by
  ext zw
  constructor
  · intro hz
    exact Prod.ext hz.2 hz.1
  · intro hz
    have h := congrArg Prod.snd hz
    have h' := congrArg Prod.fst hz
    exact ⟨h,h'⟩

/-- The pre-existing Mumford relative node algebra at t=0
has the SAME fundamental zero-product equation x*y=0.
This is an exact theorem reuse of the ORIGINAL arithmetic-
cohomology nodal-algebra source, not a copied new axiomatization.

Establishing an isomorphism with a SHEAF of convergent local
complex-analytic germs ℂ{z,w}/(zw) is a separate open gate. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeAlgebra_relation :
    ArithCoh.Mumford.nodeX ℂ (0 : ℂ) *
      ArithCoh.Mumford.nodeY ℂ (0 : ℂ) =
      (0 : ArithCoh.Mumford.NodeRing ℂ (0 : ℂ)) := by
  rw [ArithCoh.Mumford.nodeX_mul_nodeY]
  simp

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
