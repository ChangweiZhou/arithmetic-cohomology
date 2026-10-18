module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldAtlasLiftRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChartRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# REPAIRED holomorphic overlap between original zw=t node and OLD sewn neck

The old original noncentral family is now SOURCE-PROVED to
embed OPENLY in the extended unpunctured family, with its
whole old holomorphic atlas transported unchanged.
Independently, the new t=0 node local model Ω⊂C² is a REAL
OPEN EMBEDDING with a genuine inverse chart on the
extended family, and the local parameter is t=zw.

Holomorphic gluing at the central node requires more than
knowing two coordinate formulas are separately analytic.
We must prove that ACTUAL transition maps of the REAL
lifted partial homeomorphisms agree with the original
complex formulas ON THEIR ENTIRE OVERLAP SOURCES.

Let E : ExtendedPoints ⇀ C² be the new central node chart,
and let N : ExtendedPoints ⇀ C² be the old original JOINT
neck chart lifted through the actual open old-family inclusion.

From any point u of E.symm.trans N, the genuine new
node chart inverse supplies an ACTUAL local (z,w)
point representing the SAME extended original sewn point.
The N source forces that point to have zw≠0; its
noncentral original image is exactly the already
constructed real joint neck point. Hence the
transition is exactly

  E.symm.trans N : (z,w) ↦ (zw,z),

on the ENTIRE real source, and is jointly complex analytic.

In the opposite direction, the actual original
old neck inverse of (t,z) yields the SAME old original
noncentral neck point. The original homeomorphism
`(t,z)↦(z,t/z)` gives the unique local node
coordinate representative. The new chart
returns exactly that pair. Thus

  N.symm.trans E : (t,z) ↦ (z,t/z)

on its ENTIRE source; z≠0 is proved from its
real original neck source, not assumed as
a free analytic compatibility predicate.

This closes the KEY relative mixed neck/central
analytic gluing case, without a new abstract
smooth-family model. Remaining global analytic
compatibility involves the two extended original
fixed-core charts across t=0 and proper flatness.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance mixedExtendedOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance mixedExtendedFamilyTopology :
    TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores

/-- The already constructed old original JOINT neck chart,
lifted without changing a SINGLE physical compact-curve
point or coordinate, through the genuine open inclusion
of the old noncentral family in its central extension. -/
noncomputable def OriginalFixedTwoCurvePlumbing.oldJointNeckChartExtended_repaired
    (base : P.JointNeckCoordinate) :
    OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ) :=
  (P.jointNeckOpenChartAt base).lift_openEmbedding
    P.oldIntoExtended_isOpenEmbedding_repaired

/-- Every ACTUAL central-node to lifted-original-neck
chart transition has its source inside zw≠0. The new
local complex point is forced noncentral because the
old original neck chart is supported entirely inside
the literal old noncentral total-space image. -/
theorem OriginalFixedTwoCurvePlumbing.central_to_oldNeck_source_nonzero_repaired
    (base : P.JointNeckCoordinate) :
    let E := P.centralExtendedNodeOpenChart_repaired
    let N := P.oldJointNeckChartExtended_repaired base
    (E.symm.trans N).source ⊆
      {u : ℂ × ℂ | u.1*u.2 ≠ 0} := by
  let E := P.centralExtendedNodeOpenChart_repaired
  let N := P.oldJointNeckChartExtended_repaired base
  intro u hu
  have huE : E.symm u ∈ E.source := E.map_target hu.1
  rw [P.centralExtendedNodeOpenChart_repaired_source] at huE
  obtain ⟨zw,hZw⟩ := huE
  have hCoord : zw.val = u := by
    have hRight := E.right_inv hu.1
    rw [← hZw,P.centralExtendedNodeOpenChart_repaired_apply] at hRight
    exact hRight
  have hOld : E.symm u ∈ Set.range P.oldIntoExtended := by
    have hNeckSource := hu.2
    change E.symm u ∈
      ((P.jointNeckOpenChartAt base).lift_openEmbedding
        P.oldIntoExtended_isOpenEmbedding_repaired).source at hNeckSource
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hNeckSource
    obtain ⟨old,hOld,hImage⟩ := hNeckSource
    exact ⟨old,hImage⟩
  have hNZ : P.centralNodeParameter zw ≠ 0 := by
    intro h0
    obtain ⟨old,hOldImage⟩ := hOld
    have hCentral := P.centralLocal_zero_eq ⟨zw,h0⟩
    rw [hZw] at hCentral
    rw [← hOldImage] at hCentral
    exact Sum.inl_ne_inr hCentral
  rw [← hCoord] 
  exact hNZ

/-- On the ACTUAL complete source of the central
node chart to the ORIGINAL lifted joint neck chart,
the transition is exactly the complex map
(z,w)↦(t=zw,z), not merely an analogous formula. -/
theorem OriginalFixedTwoCurvePlumbing.central_to_oldNeck_actualEqOn_repaired
    (base : P.JointNeckCoordinate) :
    let E := P.centralExtendedNodeOpenChart_repaired
    let N := P.oldJointNeckChartExtended_repaired base
    Set.EqOn (E.symm.trans N)
      (fun u : ℂ × ℂ => (u.1*u.2,u.1))
      (E.symm.trans N).source := by
  let E := P.centralExtendedNodeOpenChart_repaired
  let N := P.oldJointNeckChartExtended_repaired base
  intro u hu
  have huE : E.symm u ∈ E.source := E.map_target hu.1
  rw [P.centralExtendedNodeOpenChart_repaired_source] at huE
  obtain ⟨zw,hZw⟩ := huE
  have hCoord : zw.val = u := by
    have hRight := E.right_inv hu.1
    rw [← hZw,P.centralExtendedNodeOpenChart_repaired_apply] at hRight
    exact hRight
  have hNZ : P.centralNodeParameter zw ≠ 0 := by
    have hSourceNonzero :=
      P.central_to_oldNeck_source_nonzero_repaired base hu
    rwa [← hCoord] at hSourceNonzero
  let zwn : P.CentralNodeNoncentral :=
    ⟨zw.val,zw.property,hNZ⟩
  have hOld :
      P.centralLocalIntoExtended zw =
        P.oldIntoExtended (P.centralNoncentralIntoOld zwn) :=
    P.centralLocalIntoExtended_nonzero zw hNZ
  change N (E.symm u) = (u.1*u.2,u.1)
  rw [← hZw,hOld]
  change
    ((P.jointNeckOpenChartAt base).lift_openEmbedding
      P.oldIntoExtended_isOpenEmbedding_repaired)
      (P.oldIntoExtended (P.centralNoncentralIntoOld zwn)) =
      (u.1*u.2,u.1)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rw [P.centralNoncentralIntoOld_chart base zwn]
  rw [← hCoord]
  rfl

/-- The genuine ORIGINAL central local -> old sewn joint
neck transition is complex-analytic on its ENTIRE
actual partial-homeomorphism source. -/
theorem OriginalFixedTwoCurvePlumbing.central_to_oldNeck_analytic_repaired
    (base : P.JointNeckCoordinate) :
    let T := P.centralExtendedNodeOpenChart_repaired.symm.trans
      (P.oldJointNeckChartExtended_repaired base)
    AnalyticOnNhd ℂ T T.source := by
  let T := P.centralExtendedNodeOpenChart_repaired.symm.trans
    P.oldJointNeckChartExtended_repaired base
  have hEq := P.central_to_oldNeck_actualEqOn_repaired base
  have hModel : AnalyticOnNhd ℂ
      (fun u : ℂ × ℂ => (u.1*u.2,u.1)) T.source :=
    fun _ _ => (analyticAt_fst.mul analyticAt_snd).prod
      analyticAt_fst
  exact AnalyticOnNhd.congr T.open_source hModel hEq

/-- The exact OLD sewn-neck to CENTRAL actual node-chart
transition has no point at z=0, since its entire
old sewn inverse coordinate comes from a genuine
noncentral original joint neck. -/
theorem OriginalFixedTwoCurvePlumbing.oldNeck_to_central_source_z_ne_zero_repaired
    (base : P.JointNeckCoordinate) :
    let N := P.oldJointNeckChartExtended_repaired base
    let E := P.centralExtendedNodeOpenChart_repaired
    (N.symm.trans E).source ⊆
      {u : ℂ × ℂ | u.2 ≠ 0} := by
  let N := P.oldJointNeckChartExtended_repaired base
  let E := P.centralExtendedNodeOpenChart_repaired
  intro u hu
  have hOldTarget : u ∈
      (P.jointNeckOpenChartAt base).target := by
    simpa only [OpenPartialHomeomorph.lift_openEmbedding_target]
      using hu.1
  have hOldSource :
      (P.jointNeckOpenChartAt base).symm u ∈
      (P.jointNeckOpenChartAt base).source :=
    (P.jointNeckOpenChartAt base).map_target hOldTarget
  rw [P.jointNeckOpenChartAt_source] at hOldSource
  obtain ⟨tz,hTz⟩ := hOldSource
  have huCoord : tz.val = u := by
    have hRight :=
      (P.jointNeckOpenChartAt base).right_inv hOldTarget
    rw [← hTz,P.jointNeckOpenChartAt_apply] at hRight
    exact hRight
  rw [← huCoord]
  exact P.jointNeck_z_ne_zero tz

/-- The REAL OLD joint-neck to central new local analytic
chart returns EXACTLY (t,z)↦(z,t/z) on its ENTIRE
actual source, using the identical old global sewn
point and the local model-to-old gluing homeomorphism. -/
theorem OriginalFixedTwoCurvePlumbing.oldNeck_to_central_actualEqOn_repaired
    (base : P.JointNeckCoordinate) :
    let N := P.oldJointNeckChartExtended_repaired base
    let E := P.centralExtendedNodeOpenChart_repaired
    Set.EqOn (N.symm.trans E)
      (fun u : ℂ × ℂ => (u.2,u.1/u.2))
      (N.symm.trans E).source := by
  let N := P.oldJointNeckChartExtended_repaired base
  let E := P.centralExtendedNodeOpenChart_repaired
  intro u hu
  have hOldTarget : u ∈
      (P.jointNeckOpenChartAt base).target := by
    simpa only [OpenPartialHomeomorph.lift_openEmbedding_target]
      using hu.1
  have hOldSource :
      (P.jointNeckOpenChartAt base).symm u ∈
      (P.jointNeckOpenChartAt base).source :=
    (P.jointNeckOpenChartAt base).map_target hOldTarget
  rw [P.jointNeckOpenChartAt_source] at hOldSource
  obtain ⟨tz,hTz⟩ := hOldSource
  have huCoord : tz.val = u := by
    have hRight :=
      (P.jointNeckOpenChartAt base).right_inv hOldTarget
    rw [← hTz,P.jointNeckOpenChartAt_apply] at hRight
    exact hRight
  let zwn : P.CentralNodeNoncentral :=
    P.jointNeck_to_centralNodeNoncentral tz
  let zw : P.CentralNodeLocal :=
    ⟨zwn.val,zwn.property.1⟩
  have hNeckPoint :
      P.centralNoncentralIntoOld zwn =
        P.jointNeckPoint tz := by
    unfold OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld
    rw [P.centralNode_jointNeck_right_inverse]
  have hLocal :
      P.centralLocalIntoExtended zw =
        P.oldIntoExtended (P.jointNeckPoint tz) := by
    rw [P.centralLocalIntoExtended_nonzero zw zwn.property.2]
    exact congrArg P.oldIntoExtended hNeckPoint
  have hLiftInv :
      N.symm u =
        P.oldIntoExtended
          ((P.jointNeckOpenChartAt base).symm u) := by
    change
      (((P.jointNeckOpenChartAt base).lift_openEmbedding
        P.oldIntoExtended_isOpenEmbedding_repaired).symm) u =
        P.oldIntoExtended
          ((P.jointNeckOpenChartAt base).symm u)
    rfl
  have hOriginalInv :
      (P.jointNeckOpenChartAt base).symm u =
        P.jointNeckPoint tz :=
    hTz.symm
  change E (N.symm u) = (u.2,u.1/u.2)
  rw [hLiftInv,hOriginalInv,← hLocal,
    P.centralExtendedNodeOpenChart_repaired_apply]
  rw [← huCoord]
  rfl

/-- The ACTUAL reverse original neck-to-central chart
transition is jointly complex-analytic over the
whole true overlap, with nonzero z obtained from
the old original real neck coordinate source. -/
theorem OriginalFixedTwoCurvePlumbing.oldNeck_to_central_analytic_repaired
    (base : P.JointNeckCoordinate) :
    let T := (P.oldJointNeckChartExtended_repaired base).symm.trans
      P.centralExtendedNodeOpenChart_repaired
    AnalyticOnNhd ℂ T T.source := by
  let T := (P.oldJointNeckChartExtended_repaired base).symm.trans
    P.centralExtendedNodeOpenChart_repaired
  have hSub := P.oldNeck_to_central_source_z_ne_zero_repaired base
  have hEq := P.oldNeck_to_central_actualEqOn_repaired base
  have hModel : AnalyticOnNhd ℂ
      (fun u : ℂ × ℂ => (u.2,u.1/u.2))
      {u : ℂ × ℂ | u.2 ≠ 0} := by
    intro u hu
    exact analyticAt_snd.prod
      (analyticAt_fst.div analyticAt_snd hu)
  exact AnalyticOnNhd.congr T.open_source
    (hModel.mono hSub) hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
