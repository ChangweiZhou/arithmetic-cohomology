module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenChart
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointHolomorphicNeck
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false

/-!
# The ORIGINAL relative plumbing coordinate and parameter map are JOINTLY holomorphic

The original complex two-dimensional parameter-dependent sewn
neck now has a TRUE OpenPartialHomeomorph from the genuine
noncentral sewn total-space topology to an OPEN subset of ℂ×ℂ.
It was CONSTRUCTED from original marked projective-curve
inverse charts and the REAL original t-dependent quotient,
not postulated as a holomorphic family coordinate.

For a genuine point of the neck chart image, its coordinate
is EXACTLY (t,z), where t is the real original noncentral
complex deformation parameter and z is the unchanged positive
marked-chart complex coordinate.

This module proves two necessary relative analytic facts:

1. The relative parameter projection `π: X^× -> ℂ`, when
   expressed through the newly constructed actual JOINT
   neck chart, is literally
        π ∘ neckChart^{-1}(t,z) = t
   on the entire ACTUAL open neck chart target. Since first
   projection ℂ×ℂ→ℂ is complex analytic, the real original
   family parameter is holomorphic on this neck chart.

2. The coordinate exchange between the ORIGINAL plus
   and minus jointly varying marked charts is the
   ACTUAL two-complex-variable map
        (t,z) ↦ (t,t/z),
   defined where t!=0 and z!=0. BOTH components are
   complex analytic, and the map is an involution there.
   This proves holomorphicity in the BASE parameter as
   well as in each individual complex curve fibre.

No `IsManifold` class or global holomorphic family structure
is assumed. This proves LOCAL relative holomorphic inputs;
the unchanged original compact-curve cores must still be
lifted to jointly holomorphic total-family charts and the
central stable nodal t=0 fibre constructed.

SOURCE ONLY, no Lean/lake compilation or CI/axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- On every ACTUAL point in the original joint neck chart
target, the old geometric family parameter is EXACTLY the
first complex coordinate of the constructed local chart.
The proof uses the actual quotient neckPoint image and the
partial-homeomorphism inverse laws on their true source. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_in_jointNeckChart
    (anchor : P.JointNeckCoordinate)
    (w : ℂ × ℂ)
    (hw : w ∈ (P.jointNeckOpenChartAt anchor).target) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.parameterProjection
      ((P.jointNeckOpenChartAt anchor).symm w) = w.1 := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let E := P.jointNeckOpenChartAt anchor
  have hSource : E.symm w ∈ E.source := E.map_target hw
  rw [P.jointNeckOpenChartAt_source anchor] at hSource
  obtain ⟨tz,hVal⟩ := hSource
  have hCoord : tz.val = w := by
    have hRight := E.right_inv hw
    rw [← hVal,P.jointNeckOpenChartAt_apply] at hRight
    exact hRight.symm
  calc
    P.parameterProjection (E.symm w) =
        P.parameterProjection (P.jointNeckPoint tz) := by
          rw [← hVal]
    _ = tz.val.1 := P.jointNeckPoint_over_parameter tz
    _ = w.1 := congrArg Prod.fst hCoord

/-- The original geometric parameter projection is
COMPLEX-ANALYTIC on the ENTIRE actual open target of
each constructed two-dimensional relative neck chart.
This does NOT presume global manifold holomorphicity:
it is derived from explicit pointwise coordinate equality
and analyticity of the true first complex coordinate. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_in_jointNeckChart_analyticOnNhd
    (anchor : P.JointNeckCoordinate) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ =>
        P.parameterProjection
          ((P.jointNeckOpenChartAt anchor).symm w))
      (P.jointNeckOpenChartAt anchor).target := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let E := P.jointNeckOpenChartAt anchor
  have hEq : Set.EqOn
      (fun w : ℂ × ℂ => P.parameterProjection (E.symm w))
      (fun w : ℂ × ℂ => w.1) E.target := by
    intro w hw
    exact P.parameter_in_jointNeckChart anchor w hw
  have hAnalytic :
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => w.1) E.target :=
    analyticOnNhd_fst
  exact AnalyticOnNhd.congr E.open_target hAnalytic hEq.symm

/-- The ACTUAL holomorphic two-variable original separating
plumbing coordinate exchange, retaining the same
complex smoothing parameter: (t,z)↦(t,t/z). -/
def OriginalFixedTwoCurvePlumbing.jointReciprocalPair
    (tz : ℂ × ℂ) : ℂ × ℂ :=
  (tz.1,tz.1/tz.2)

/-- The real original complex plumbing transition is
JOINTLY complex analytic near EVERY point of the actual
relative neck domain, not only in z for fixed t. -/
theorem OriginalFixedTwoCurvePlumbing.jointReciprocalPair_analyticAt
    (tz : P.JointNeckCoordinate) :
    AnalyticAt ℂ P.jointReciprocalPair tz.val := by
  unfold OriginalFixedTwoCurvePlumbing.jointReciprocalPair
  exact analyticAt_fst.prod
    (analyticAt_fst.div analyticAt_snd
      (P.jointNeck_z_ne_zero tz))

/-- Joint complex analyticity of the ORIGINAL reciprocal
coordinate on the entire true open source in ℂ×ℂ. -/
theorem OriginalFixedTwoCurvePlumbing.jointReciprocalPair_analyticOnNhd :
    AnalyticOnNhd ℂ P.jointReciprocalPair P.jointNeckSet := by
  intro tz hz
  exact P.jointReciprocalPair_analyticAt ⟨tz,hz⟩

/-- The literal ORIGINAL two-variable plumbing coordinate
change is involutive wherever t≠0 and z≠0, preserving
the true smoothing parameter and the original complex
curve coordinate relation zw=t. There is no free choice
of angular complex-conjugate gluing. -/
theorem OriginalFixedTwoCurvePlumbing.jointReciprocalPair_involutive
    (tz : ℂ × ℂ) (ht : tz.1 ≠ 0) (hz : tz.2 ≠ 0) :
    P.jointReciprocalPair (P.jointReciprocalPair tz) = tz := by
  apply Prod.ext
  · rfl
  · change tz.1/(tz.1/tz.2) = tz.2
    exact plumbingExchange_involutive tz.1 tz.2 ht hz

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
