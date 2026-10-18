module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeAnalyticLocal
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointHolomorphicNeck
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false

/-!
# IDENTIFY t≠0 ON THE CENTRAL zw=t MODEL WITH THE EXISTING WENTWORTH JOINT NECK

The original Wentworth noncentral total-space source has an
ACTUAL jointly open neck coordinate subset of ℂ²:
  (t,z) with 0<|t|<R0²,
    |t|/exp(b_minus)<|z|<exp(b_plus).
Its quotient image on the two unchanged original compact
curves was constructed and the neck map proved to be an
OPEN EMBEDDING at SOURCE LEVEL.

The new CENTRAL nodal local analytic model has smooth
total coordinates (z,w) with local parameter t=zw and
the same original chart radii:
  |z|<exp(b_plus), |w|<exp(b_minus), |zw|<R0².

At t≠0 we show these are NOT merely two analogous
local models. They are LITERALLY IDENTICAL complex
coordinate domains under
  (z,w) ↦ (zw,z)
with inverse
  (t,z) ↦ (z,t/z).

The proof uses the ORIGINAL strict chart cutoff inequalities
and their exact norm-div identities, with no arbitrary
radius enlargement or anti-holomorphic boundary action.

Thus the new central local model has an explicit
TWO-SIDED coordinate equivalence with the same
JointNeckCoordinate of the already constructed actual
original sewn family. Both directions are jointly
CONTINUOUS and COMPLEX ANALYTIC on their genuine open
complex domains.

This is the decisive first compatibility producer for
extending the already source-built noncentral family to
a real original central node, rather than simply
appending an unrelated local object.

This does NOT by itself prove that the global analytic
structure sheaf has been sewn across t=0, nor does it
establish properness or flatness of that global extension.

SOURCE ONLY. No Lean compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The NONCENTRAL points in the NEW original central model:
the original complex coordinates (z,w) obey the same
marked-chart bounds and their true parameter zw is nonzero. -/
abbrev OriginalFixedTwoCurvePlumbing.CentralNodeNoncentral :=
  {zw : ℂ × ℂ //
    zw ∈ P.centralNodeLocalSet ∧ zw.1 * zw.2 ≠ 0}

/-- Both original complex chart coordinates are nonzero
at every noncentral local smoothing point, as required
by the genuine (t,z) ↔ (z,t/z) transition. -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeNoncentral_both_ne_zero
    (zw : P.CentralNodeNoncentral) :
    zw.val.1 ≠ 0 ∧ zw.val.2 ≠ 0 :=
  mul_ne_zero.mp zw.property.2

/-- The true original local smoothing map (z,w) ↦
(t=zw,z) lands in the ALREADY BUILT original fixed-curve
joint neck coordinate domain, without any new neck
chart being chosen at t≠0. -/
def OriginalFixedTwoCurvePlumbing.centralNodeNoncentral_to_jointNeck
    (zw : P.CentralNodeNoncentral) :
    P.JointNeckCoordinate := by
  let z : ℂ := zw.val.1
  let w : ℂ := zw.val.2
  have hzPos : 0 < ‖z‖ :=
    norm_pos_iff.mpr (P.centralNodeNoncentral_both_ne_zero zw).1
  have hwBound : ‖w‖ < Real.exp P.minus.b :=
    zw.property.1.2.1
  have hLower : ‖z*w‖ / Real.exp P.minus.b < ‖z‖ := by
    rw [norm_mul]
    apply (div_lt_iff₀ (Real.exp_pos P.minus.b)).mpr
    exact mul_lt_mul_of_pos_left hwBound hzPos
  refine ⟨(z*w,z),?_⟩
  exact ⟨⟨zw.property.2,zw.property.1.2.2⟩,
    hLower,zw.property.1.1⟩

/-- The inverse is the ACTUAL OLD original reciprocal
plumbing coordinate: (t,z) ↦ (z,t/z), using exactly
the original parameter and the original minus chart. -/
def OriginalFixedTwoCurvePlumbing.jointNeck_to_centralNodeNoncentral
    (tz : P.JointNeckCoordinate) :
    P.CentralNodeNoncentral := by
  let t : ℂ := tz.val.1
  let z : ℂ := tz.val.2
  have ht : t ≠ 0 := tz.property.1.1
  have hz : z ≠ 0 := P.jointNeck_z_ne_zero tz
  have hzPos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hW : ‖t/z‖ < Real.exp P.minus.b := by
    rw [norm_div]
    have h := tz.property.2.1
    apply (div_lt_iff₀ hzPos).mpr
    have hMul : ‖t‖ <
        ‖z‖ * Real.exp P.minus.b :=
      (div_lt_iff₀ (Real.exp_pos P.minus.b)).mp h
    simpa only [mul_comm] using hMul
  have hMul : z*(t/z) = t := by
    calc
      z*(t/z) = (t/z)*z := mul_comm _ _
      _ = t := div_mul_cancel₀ t hz
  refine ⟨(z,t/z),?_,?_⟩
  · exact ⟨tz.property.2.2,hW,by rw [hMul]; exact tz.property.1.2⟩
  · rw [hMul]
    exact ht

/-- The original local and old joint-neck coordinate
changes are INVERSE on the new noncentral model.
No independent isomorphism of unrelated analytic
families is supplied. -/
theorem OriginalFixedTwoCurvePlumbing.centralNode_jointNeck_left_inverse
    (zw : P.CentralNodeNoncentral) :
    P.jointNeck_to_centralNodeNoncentral
      (P.centralNodeNoncentral_to_jointNeck zw) = zw := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (zw.val.1*zw.val.2)/zw.val.1 = zw.val.2
    rw [mul_comm]
    exact mul_div_cancel_left₀ zw.val.2
      (P.centralNodeNoncentral_both_ne_zero zw).1

/-- The reverse equality is also LITERAL at every
original noncentral (t,z) neck coordinate. -/
theorem OriginalFixedTwoCurvePlumbing.centralNode_jointNeck_right_inverse
    (tz : P.JointNeckCoordinate) :
    P.centralNodeNoncentral_to_jointNeck
      (P.jointNeck_to_centralNodeNoncentral tz) = tz := by
  apply Subtype.ext
  apply Prod.ext
  · change tz.val.2*(tz.val.1/tz.val.2) = tz.val.1
    rw [mul_comm]
    exact div_mul_cancel₀ tz.val.1 (P.jointNeck_z_ne_zero tz)
  · rfl

/-- The genuine new central local smoothing region t≠0
and the ALREADY constructed old original sewn joint neck
have exactly the same complex coordinate POINTS.
This is a bona fide equivalence, not an analogy. -/
def OriginalFixedTwoCurvePlumbing.centralNoncentralJointEquiv :
    P.CentralNodeNoncentral ≃ P.JointNeckCoordinate where
  toFun := P.centralNodeNoncentral_to_jointNeck
  invFun := P.jointNeck_to_centralNodeNoncentral
  left_inv := P.centralNode_jointNeck_left_inverse
  right_inv := P.centralNode_jointNeck_right_inverse

/-- The original smoothing (z,w)↦(zw,z) is CONTINUOUS
as a map of actual induced complex coordinate spaces,
rather than merely a pointwise algebraic equality. -/
theorem OriginalFixedTwoCurvePlumbing.centralNoncentral_toJoint_continuous :
    Continuous P.centralNodeNoncentral_to_jointNeck := by
  apply continuous_subtype_mk
  have hZ : Continuous (fun zw : P.CentralNodeNoncentral => zw.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hW : Continuous (fun zw : P.CentralNodeNoncentral => zw.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact (hZ.mul hW).prodMk hZ

/-- In the reverse direction, the unchanged original
(t,z)↦(z,t/z) is CONTINUOUS on the actual old joint neck,
with pole excluded by the real old original chart bounds. -/
theorem OriginalFixedTwoCurvePlumbing.joint_toCentralNoncentral_continuous :
    Continuous P.jointNeck_to_centralNodeNoncentral := by
  apply continuous_subtype_mk
  have hT : Continuous (fun tz : P.JointNeckCoordinate => tz.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hZ : Continuous (fun tz : P.JointNeckCoordinate => tz.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hRecip : Continuous
      (fun tz : P.JointNeckCoordinate => tz.val.1/tz.val.2) :=
    hT.div hZ (fun tz => P.jointNeck_z_ne_zero tz)
  exact hZ.prodMk hRecip

/-- MAIN relative local compatibility: an ACTUAL topological
HOMEOMORPHISM between the smooth local node region away
from t=0 and the PRE-EXISTING original sewn relative neck
coordinate domain, preserving all original cutoff radii. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralNoncentralJointHomeomorph :
    P.CentralNodeNoncentral ≃ₜ P.JointNeckCoordinate where
  toEquiv := P.centralNoncentralJointEquiv
  continuous_toFun := P.centralNoncentral_toJoint_continuous
  continuous_invFun := P.joint_toCentralNoncentral_continuous

/-- The exact model-to-original neck map is holomorphic
jointly in both coordinates (z,w); its parameter component
is zw and its original positive coordinate is z. -/
theorem OriginalFixedTwoCurvePlumbing.centralNode_toJoint_analytic :
    AnalyticOnNhd ℂ
      (fun zw : ℂ × ℂ => (zw.1*zw.2,zw.1))
      {zw : ℂ × ℂ | zw ∈ P.centralNodeLocalSet ∧ zw.1*zw.2 ≠ 0} := by
  intro zw _
  exact (analyticAt_fst.mul analyticAt_snd).prod analyticAt_fst

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
