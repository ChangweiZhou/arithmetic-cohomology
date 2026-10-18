module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedGlobalChartedSpaceRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreChartsRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodePlusCoreOverlapIff
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeMinusCoreOverlapIff

set_option autoImplicit false

/-!
# EXTRACT ACTUAL ORIGINAL CORE/NODE SAME-POINT WITNESSES FROM EVERY CHART TRANSITION SOURCE

The repaired five-source Wentworth total family now carries
actual open partial ℂ² charts over the FULL complex parameter
disk on BOTH unchanged original projective compact curve
exteriors, and the genuine original zw=t node chart.

It is not enough to write formulas between abstract coordinate
planes: on EVERY point of a TRUE relative chart transition source
the two chart inverses must identify the SAME original sewn
projective curve point, including at the central fibre t=0.

For an arbitrary point u in the relative chosen-plus-core → node
transition source, the old chosen-core chart's actual open-lift
source supplies a real ORIGINAL full-core point x=(t,p), with u
literally (t,oldChosenChart(p)). The source of the actual node
chart independently supplies a literal node coordinate zw in Ω
whose physical attachment is the SAME sewn total point.

The PREVIOUS exact ORIGINAL geometric overlap iff then forces
|z|>R0 and x=(zw,oldPlusMarkedChart.symm z). This gives a
genuine POINT-LEVEL WITNESS on the ENTIRE partial-homeomorphism
transition source, rather than only on selected test annuli.

The negative compact curve is treated independently, with the
true |w|>R0 overlap and SAME old negative marked inverse chart.

These two fully sourced overlap lemmas are the only missing real
geometry needed to promote original two-variable scalar
node↔chosen-core formulas into complete holomorphic
partial-homeomorphism transitions.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance mixedFullPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance mixedFullMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance mixedFullTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- EVERY positive original relative chosen-core → central-node
chart transition point has ACTUAL old curve and node-coordinate
witnesses naming the SAME sewn total point, with its chosen
coordinate (t,oldChosen(p)) and the exact original |z|>R0
marked-to-node overlap. -/
theorem OriginalFixedTwoCurvePlumbing.plusExtendedRelativeNode_witness_repaired
    (anchor : P.ExtendedPlusCore)
    (u : ℂ × ℂ)
    (hu : u ∈
      ((P.extendedPlusRelativeChartAt_repaired anchor).symm.trans
        P.centralExtendedNodeOpenChart_repaired).source) :
    ∃ (x : P.ExtendedPlusCore)
      (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePlusCoreDomain}),
      x.2.val ∈
        (complexFibreGlobalChartAt P.plus.C σ
          P.plus.hSmooth anchor.2.val).source ∧
      u = (x.1.val,
        complexFibreGlobalChartAt P.plus.C σ
          P.plus.hSmooth anchor.2.val x.2.val) ∧
      (P.extendedPlusRelativeChartAt_repaired anchor).symm u =
        P.centralLocalIntoExtended v.val ∧
      x = P.nodePlusCoreCoordinates v := by
  let E := P.extendedPlusRelativeChartAt_repaired anchor
  let N := P.centralExtendedNodeOpenChart_repaired
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  have hTarget : u ∈ E.target := hu.1
  have hOnNode : E.symm u ∈ N.source := hu.2
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  have hESource : E.symm u ∈ E.source := E.map_target hTarget
  change E.symm u ∈
    ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired).source at hESource
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hESource
  obtain ⟨x,hxSource,hxSewn⟩ := hESource
  have hCoreSource : x.2 ∈ (eCore.trans old).source := hxSource.2
  have hOld : x.2.val ∈ old.source := by
    rw [OpenPartialHomeomorph.trans_source] at hCoreSource
    simpa [eCore,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hCoreSource.2
  have hValue : u = (x.1.val,old x.2.val) := by
    have hEval :=
      P.extendedPlusRelativeChartAt_value_repaired anchor x hOld
    have hRight : E (P.extendedPlusCoreIntoTotal x) = u := by
      rw [← hxSewn]
      exact E.right_inv hTarget
    exact hRight.symm.trans hEval
  rw [P.centralExtendedNodeOpenChart_repaired_source] at hOnNode
  obtain ⟨zw,hNodeSewn⟩ := hOnNode
  have hSame : P.extendedPlusCoreIntoTotal x =
      P.centralLocalIntoExtended zw := hxSewn.symm.trans hNodeSewn.symm
  obtain ⟨hR,hCoreEq⟩ :=
    (P.extendedPlusNode_overlap_iff x zw).mp hSame
  refine ⟨x,⟨zw,hR⟩,hOld,hValue,?_,hCoreEq⟩
  exact hNodeSewn.symm

/-- EVERY original negative full-disk chosen-core → node
transition point has REAL same-sewn-point witnesses with
the OLD negative curve point, same true complex t and
negative marked overlap |w|>R0 including at t=0. -/
theorem OriginalFixedTwoCurvePlumbing.minusExtendedRelativeNode_witness_repaired
    (anchor : P.ExtendedMinusCore)
    (u : ℂ × ℂ)
    (hu : u ∈
      ((P.extendedMinusRelativeChartAt_repaired anchor).symm.trans
        P.centralExtendedNodeOpenChart_repaired).source) :
    ∃ (x : P.ExtendedMinusCore)
      (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeMinusCoreDomain}),
      x.2.val ∈
        (complexFibreGlobalChartAt P.minus.C σ
          P.minus.hSmooth anchor.2.val).source ∧
      u = (x.1.val,
        complexFibreGlobalChartAt P.minus.C σ
          P.minus.hSmooth anchor.2.val x.2.val) ∧
      (P.extendedMinusRelativeChartAt_repaired anchor).symm u =
        P.centralLocalIntoExtended v.val ∧
      x = P.nodeMinusCoreCoordinates v := by
  let E := P.extendedMinusRelativeChartAt_repaired anchor
  let N := P.centralExtendedNodeOpenChart_repaired
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  have hTarget : u ∈ E.target := hu.1
  have hOnNode : E.symm u ∈ N.source := hu.2
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  have hESource : E.symm u ∈ E.source := E.map_target hTarget
  change E.symm u ∈
    ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired).source at hESource
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hESource
  obtain ⟨x,hxSource,hxSewn⟩ := hESource
  have hCoreSource : x.2 ∈ (eCore.trans old).source := hxSource.2
  have hOld : x.2.val ∈ old.source := by
    rw [OpenPartialHomeomorph.trans_source] at hCoreSource
    simpa [eCore,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hCoreSource.2
  have hValue : u = (x.1.val,old x.2.val) := by
    have hEval :=
      P.extendedMinusRelativeChartAt_value_repaired anchor x hOld
    have hRight : E (P.extendedMinusCoreIntoTotal x) = u := by
      rw [← hxSewn]
      exact E.right_inv hTarget
    exact hRight.symm.trans hEval
  rw [P.centralExtendedNodeOpenChart_repaired_source] at hOnNode
  obtain ⟨zw,hNodeSewn⟩ := hOnNode
  have hSame : P.extendedMinusCoreIntoTotal x =
      P.centralLocalIntoExtended zw := hxSewn.symm.trans hNodeSewn.symm
  obtain ⟨hR,hCoreEq⟩ :=
    (P.extendedMinusNode_overlap_iff x zw).mp hSame
  refine ⟨x,⟨zw,hR⟩,hOld,hValue,?_,hCoreEq⟩
  exact hNodeSewn.symm

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
