module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFullCoreToNodeAnalyticRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedInverseAnalytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition

set_option autoImplicit false

/-!
# BOTH REVERSE REAL NODE→ORIGINAL CHOSEN CORE CHART TRANSITIONS ARE HOLOMORPHIC

The previous source proved the TRUE positive and negative old
compact-curve chosen-core → analytic central node partial chart
transitions jointly complex analytic on their ENTIRE sources.
The formulas were not postulated: for each source point it
constructed the SAME actual original sewn curve and node witness,
including at the central parameter t=0.

A real complex-analytic total atlas needs the OPPOSITE chart
directions on their ENTIRE sources too. Merely knowing the
transition homeomorphisms are continuous does not make
their inverse holomorphic in two complex variables.

We derive the inverse formulas using the old ORIGINAL chosen/
marked complex chart's ALREADY PROVED holomorphic inverse.

For the positive old original curve, if F is the original
chosen-to-marked holomorphic transition, the forward map is
  T_+(t,u)=(F(u),t/F(u)), F(u)≠0.
At every point (z,w) in the ACTUAL opposite chart overlap,
the real partial-homeomorphism inverse laws force
  T_+^{-1}(z,w)=(zw,F^{-1}(z)).
Both component functions are jointly analytic, because
the first is true complex multiplication and F^{-1}
is the old independently proved marked-to-chosen chart.

For the independently fixed negative curve, the true
forward complex formula is
  T_-(t,u)=(t/F(u),F(u)), F(u)≠0.
Its ACTUAL inverse on the entire opposite overlap is
  T_-^{-1}(z,w)=(zw,F^{-1}(w)).
Again the ORIGINAL old marked-to-chosen inverse is analytic,
and the formula includes t=0 without any singular division.

These inverse laws are proved from `Set.EqOn` on the actual
complete forward source, target inclusion and
`OpenPartialHomeomorph.right_inv/left_inv`, not from an
unjustified holomorphic inverse-function assertion.
They discharge the last four node/core ordered relative
chart compatibility cases needed by the corrected global
ℂ² analytic atlas.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- An ACTUAL open partial complex two-variable coordinate map
which equals (t,u)↦(F(u),t/F(u)) throughout its real source has
a jointly analytic inverse (z,w)↦(zw,F.symm(z)) throughout its
actual target, whenever the ORIGINAL one-variable F.symm
is already holomorphic on its true old marked target.

This is proved from complete source and value equalities,
not by assuming the candidate inverse chart analytic. -/
theorem analyticOriginalPlusNodeTransitionInverse
    (F : OpenPartialHomeomorph ℂ ℂ)
    (T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (hSub : T.source ⊆
      {u : ℂ × ℂ | u.2 ∈ F.source ∧ F u.2 ≠ 0})
    (hEq : Set.EqOn T
      (fun u : ℂ × ℂ => (F u.2,u.1/F u.2)) T.source)
    (hFInv : AnalyticOnNhd ℂ F.symm F.target) :
    AnalyticOnNhd ℂ T.symm T.target := by
  let S : Set (ℂ × ℂ) := {u | u.1 ∈ F.target}
  have hTarget : T.target ⊆ S := by
    intro u hu
    let v : ℂ × ℂ := T.symm u
    have hv : v ∈ T.source := T.map_target hu
    have hVSource := hSub hv
    have hValues : u = (F v.2,v.1/F v.2) :=
      (T.right_inv hu).symm.trans (hEq hv)
    change u.1 ∈ F.target
    rw [hValues]
    exact F.map_source hVSource.1
  have hInverseEq : Set.EqOn T.symm
      (fun u : ℂ × ℂ => (u.1*u.2,F.symm u.1)) T.target := by
    intro u hu
    let v : ℂ × ℂ := T.symm u
    have hv : v ∈ T.source := T.map_target hu
    have hVS := hSub hv
    have hValues : u = (F v.2,v.1/F v.2) :=
      (T.right_inv hu).symm.trans (hEq hv)
    have hV1 : v.1 = u.1*u.2 := by
      rw [hValues]
      change v.1 = F v.2 * (v.1 / F v.2)
      rw [mul_comm]
      exact (div_mul_cancel₀ v.1 hVS.2).symm
    have hV2 : v.2 = F.symm u.1 := by
      rw [hValues]
      exact (F.left_inv hVS.1).symm
    change v = (u.1*u.2,F.symm u.1)
    exact Prod.ext hV1 hV2
  have hModel : AnalyticOnNhd ℂ
      (fun u : ℂ × ℂ => (u.1*u.2,F.symm u.1)) S := by
    rintro ⟨z,w⟩ hz
    exact (analyticAt_fst.mul analyticAt_snd).prod
      ((hFInv z hz).comp analyticAt_fst)
  exact AnalyticOnNhd.congr T.symm.open_source
    (hModel.mono hTarget) hInverseEq

/-- The negative original marked chart gives the DIFFERENT
inverse formula (z,w)↦(zw,F.symm(w)); the algebraic parameter
is the SAME original t=zw. This source-wide inverse comparison
is independent of any symmetry between the two old curves. -/
theorem analyticOriginalMinusNodeTransitionInverse
    (F : OpenPartialHomeomorph ℂ ℂ)
    (T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (hSub : T.source ⊆
      {u : ℂ × ℂ | u.2 ∈ F.source ∧ F u.2 ≠ 0})
    (hEq : Set.EqOn T
      (fun u : ℂ × ℂ => (u.1/F u.2,F u.2)) T.source)
    (hFInv : AnalyticOnNhd ℂ F.symm F.target) :
    AnalyticOnNhd ℂ T.symm T.target := by
  let S : Set (ℂ × ℂ) := {u | u.2 ∈ F.target}
  have hTarget : T.target ⊆ S := by
    intro u hu
    let v : ℂ × ℂ := T.symm u
    have hv : v ∈ T.source := T.map_target hu
    have hVS := hSub hv
    have hValues : u = (v.1/F v.2,F v.2) :=
      (T.right_inv hu).symm.trans (hEq hv)
    change u.2 ∈ F.target
    rw [hValues]
    exact F.map_source hVS.1
  have hInverseEq : Set.EqOn T.symm
      (fun u : ℂ × ℂ => (u.1*u.2,F.symm u.2)) T.target := by
    intro u hu
    let v : ℂ × ℂ := T.symm u
    have hv : v ∈ T.source := T.map_target hu
    have hVS := hSub hv
    have hValues : u = (v.1/F v.2,F v.2) :=
      (T.right_inv hu).symm.trans (hEq hv)
    have hV1 : v.1 = u.1*u.2 := by
      rw [hValues]
      change v.1 = (v.1/F v.2) * F v.2
      exact (div_mul_cancel₀ v.1 hVS.2).symm
    have hV2 : v.2 = F.symm u.2 := by
      rw [hValues]
      exact (F.left_inv hVS.1).symm
    change v = (u.1*u.2,F.symm u.2)
    exact Prod.ext hV1 hV2
  have hModel : AnalyticOnNhd ℂ
      (fun u : ℂ × ℂ => (u.1*u.2,F.symm u.2)) S := by
    rintro ⟨z,w⟩ hw
    exact (analyticAt_fst.mul analyticAt_snd).prod
      ((hFInv w hw).comp analyticAt_snd)
  exact AnalyticOnNhd.congr T.symm.open_source
    (hModel.mono hTarget) hInverseEq

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance coreNodeInversePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance coreNodeInverseMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance coreNodeInverseTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- TRUE central node→original positive chosen-core relative
chart transition is jointly COMPLEX ANALYTIC on its
ENTIRE real original physical sewn-family overlap. -/
theorem OriginalFixedTwoCurvePlumbing.node_to_extendedPlusRelative_analytic_repaired
    (anchor : P.ExtendedPlusCore) :
    let T := P.centralExtendedNodeOpenChart_repaired.symm.trans
      (P.extendedPlusRelativeChartAt_repaired anchor)
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.extendedPlusRelativeChartAt_repaired anchor).symm.trans
      P.centralExtendedNodeOpenChart_repaired
  obtain ⟨hSub,hEq⟩ :=
    P.extendedPlusRelative_to_node_comparison_repaired anchor
  have hFInv : AnalyticOnNhd ℂ F.symm F.target :=
    P.plus.originalMarked_to_chosen_analyticOnNhd anchor.2.val
  change AnalyticOnNhd ℂ T.symm T.target
  exact analyticOriginalPlusNodeTransitionInverse
    F T hSub hEq hFInv

/-- TRUE central node→original negative chosen-core relative
chart transition is jointly COMPLEX ANALYTIC in both
original coordinates (z,w) at and near t=0, not just
on a separately chosen model annulus. -/
theorem OriginalFixedTwoCurvePlumbing.node_to_extendedMinusRelative_analytic_repaired
    (anchor : P.ExtendedMinusCore) :
    let T := P.centralExtendedNodeOpenChart_repaired.symm.trans
      (P.extendedMinusRelativeChartAt_repaired anchor)
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.extendedMinusRelativeChartAt_repaired anchor).symm.trans
      P.centralExtendedNodeOpenChart_repaired
  obtain ⟨hSub,hEq⟩ :=
    P.extendedMinusRelative_to_node_comparison_repaired anchor
  have hFInv : AnalyticOnNhd ℂ F.symm F.target :=
    P.minus.originalMarked_to_chosen_analyticOnNhd anchor.2.val
  change AnalyticOnNhd ℂ T.symm T.target
  exact analyticOriginalMinusNodeTransitionInverse
    F T hSub hEq hFInv

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
