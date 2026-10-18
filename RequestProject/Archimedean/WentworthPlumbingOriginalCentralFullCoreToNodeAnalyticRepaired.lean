module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFullCoreNodeTransitionWitnessesRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedAnalyticFormulas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition

set_option autoImplicit false

/-!
# BOTH TRUE ORIGINAL FULL-CORE→CENTRAL NODE ℂ² TRANSITIONS ARE HOLOMORPHIC

The CORRECTED original t=0 family now has real relative ℂ²
charts on the entire unchanged original compact projective
positive and negative curve exteriors, plus an actual local
zw=t node partial homeomorphism. Each was proved an open
embedding in the SAME repaired five-source total topology.

The previous new source extracted ACTUAL original curve-point
and central smoothing-coordinate witnesses from EVERY point
in the REAL positive/negative chosen-core→node partial chart
transition source. The old physical sewing quotient forced the
exact original positive overlap |z|>R0 and negative overlap
|w|>R0, including the t=0 branches.

Let F_± be the ALREADY PROVED complex analytic original
chosen-to-marked partial coordinate transition on each
old compact curve:
  F_+ = oldChosenPlus.symm.trans oldMarkedPlus,
  F_- = oldChosenMinus.symm.trans oldMarkedMinus.

For the actual positive chosen-core chart coordinate (t,u),
the true node coordinate pair is LITERALLY
  (z,w) = (F_+(u), t / F_+(u)).
For the negative chosen-core coordinate it is LITERALLY
  (z,w) = (t / F_-(u), F_-(u)).

We prove on the ENTIRE actual partial-homeomorphism
transition source:
  (i) membership of u in the ORIGINAL chosen-to-marked
      chart source;
  (ii) nonzero F_+(u) or F_-(u) from the TRUE old fixed
       exterior annular radius |z|>R0 / |w|>R0;
  (iii) exact equality of REAL sewn chart values with
        the above two-variable complex functions.

Since the original F_± are already holomorphic on their
source, these coordinate formulas are jointly analytic
in BOTH t and u by analyticAt_fst, analyticAt_snd,
analyticAt.div and analyticAt.prod. The actual original
core→node transitions are therefore holomorphic on
their FULL true source by AnalyticOnNhd.congr.

No analytic-family gluing axiom, free local-ring
comparison or unrelated chart model is introduced.
The reverse node→core transitions are the next
mathematical proof obligations.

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

local instance coreNodeForwardPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance coreNodeForwardMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance coreNodeForwardTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- On the true positive original chosen-core→node
relative chart's ENTIRE source, the transition is
LITERALLY (t,u)↦(F_+(u),t/F_+(u)), with the old
marked coordinate F_+(u)≠0 proved from real sewing. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusRelative_to_node_comparison_repaired
    (anchor : P.ExtendedPlusCore) :
    let old := complexFibreGlobalChartAt P.plus.C σ
      P.plus.hSmooth anchor.2.val
    let F := old.symm.trans P.plus.originalChart
    let E := P.extendedPlusRelativeChartAt_repaired anchor
    let N := P.centralExtendedNodeOpenChart_repaired
    let T := E.symm.trans N
    T.source ⊆
      {u : ℂ × ℂ | u.2 ∈ F.source ∧ F u.2 ≠ 0} ∧
    Set.EqOn T (fun u : ℂ × ℂ => (F u.2,u.1/F u.2))
      T.source := by
  let old := complexFibreGlobalChartAt P.plus.C σ
    P.plus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  let E := P.extendedPlusRelativeChartAt_repaired anchor
  let N := P.centralExtendedNodeOpenChart_repaired
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    E.symm.trans N
  have hSource : T.source ⊆
      {u : ℂ × ℂ | u.2 ∈ F.source ∧ F u.2 ≠ 0} := by
    intro u hu
    obtain ⟨x,v,hOld,hU,hNode,hX⟩ :=
      P.plusExtendedRelativeNode_witness_repaired anchor u hu
    have hMarkedSource :
        x.2.val ∈ P.plus.originalChart.source := by
      rw [hX]
      exact (P.nodePlusCoreCoordinates_mem_overlap v).1
    have hTarget : u.2 ∈ old.target := by
      rw [hU]
      exact old.map_source hOld
    have hInv : old.symm u.2 = x.2.val := by
      rw [hU]
      exact old.left_inv hOld
    have hFval : F u.2 = v.val.val.1 := by
      change P.plus.originalChart (old.symm u.2) = _
      rw [hInv,hX]
      exact P.nodePlusCoreCoordinates_marked v
    refine ⟨⟨hTarget,by rw [hInv]; exact hMarkedSource⟩,?_⟩
    rw [hFval]
    exact P.nodePlusCore_z_ne_zero v
  have hEq : Set.EqOn T
      (fun u : ℂ × ℂ => (F u.2,u.1/F u.2)) T.source := by
    intro u hu
    obtain ⟨x,v,hOld,hU,hNode,hX⟩ :=
      P.plusExtendedRelativeNode_witness_repaired anchor u hu
    have hActual : N (E.symm u) = v.val.val := by
      rw [hNode]
      exact P.centralExtendedNodeOpenChart_repaired_apply v.val
    have hInv : old.symm u.2 = x.2.val := by
      rw [hU]
      exact old.left_inv hOld
    have hF : F u.2 = v.val.val.1 := by
      change P.plus.originalChart (old.symm u.2) = _
      rw [hInv,hX]
      exact P.nodePlusCoreCoordinates_marked v
    have hT : u.1 = v.val.val.1 * v.val.val.2 := by
      rw [hU,hX]
      rfl
    change N (E.symm u) = (F u.2,u.1/F u.2)
    rw [hActual,hF,hT]
    apply Prod.ext
    · rfl
    · change v.val.val.2 =
        (v.val.val.1 * v.val.val.2) / v.val.val.1
      rw [mul_comm]
      exact (mul_div_cancel_left₀ _ (P.nodePlusCore_z_ne_zero v)).symm
  exact ⟨hSource,hEq⟩

/-- WHOLE REAL ORIGINAL POSITIVE chosen-core→new node
partial chart transition is jointly COMPLEX ANALYTIC,
including the central t=0 branch of the same old curve. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusRelative_to_node_analytic_repaired
    (anchor : P.ExtendedPlusCore) :
    let T := (P.extendedPlusRelativeChartAt_repaired anchor).symm.trans
      P.centralExtendedNodeOpenChart_repaired
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt P.plus.C σ
    P.plus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.extendedPlusRelativeChartAt_repaired anchor).symm.trans
      P.centralExtendedNodeOpenChart_repaired
  let S : Set (ℂ × ℂ) :=
    {u | u.2 ∈ F.source ∧ F u.2 ≠ 0}
  obtain ⟨hSub,hEq⟩ :=
    P.extendedPlusRelative_to_node_comparison_repaired anchor
  have hF : AnalyticOnNhd ℂ F F.source :=
    P.plus.originalChosen_to_marked_analyticOnNhd anchor.2.val
  have hModel : AnalyticOnNhd ℂ
      (fun u : ℂ × ℂ => (F u.2,u.1/F u.2)) S := by
    rintro ⟨t,u⟩ ⟨hu,hNZ⟩
    have hZ : AnalyticAt ℂ
        (fun v : ℂ × ℂ => F v.2) (t,u) :=
      (hF u hu).comp analyticAt_snd
    exact hZ.prod (analyticAt_fst.div hZ hNZ)
  exact AnalyticOnNhd.congr T.open_source
    (hModel.mono hSub) hEq

/-- The entire REAL negative chosen-core→new node chart
transition has exactly the actual two-variable original
reciprocal formula (t,u)↦(t/F_-(u),F_-(u)), with
F_-(u) nonzero from the negative fixed exterior. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusRelative_to_node_comparison_repaired
    (anchor : P.ExtendedMinusCore) :
    let old := complexFibreGlobalChartAt P.minus.C σ
      P.minus.hSmooth anchor.2.val
    let F := old.symm.trans P.minus.originalChart
    let E := P.extendedMinusRelativeChartAt_repaired anchor
    let N := P.centralExtendedNodeOpenChart_repaired
    let T := E.symm.trans N
    T.source ⊆
      {u : ℂ × ℂ | u.2 ∈ F.source ∧ F u.2 ≠ 0} ∧
    Set.EqOn T (fun u : ℂ × ℂ => (u.1/F u.2,F u.2))
      T.source := by
  let old := complexFibreGlobalChartAt P.minus.C σ
    P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let E := P.extendedMinusRelativeChartAt_repaired anchor
  let N := P.centralExtendedNodeOpenChart_repaired
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    E.symm.trans N
  have hSource : T.source ⊆
      {u : ℂ × ℂ | u.2 ∈ F.source ∧ F u.2 ≠ 0} := by
    intro u hu
    obtain ⟨x,v,hOld,hU,hNode,hX⟩ :=
      P.minusExtendedRelativeNode_witness_repaired anchor u hu
    have hMarkedSource :
        x.2.val ∈ P.minus.originalChart.source := by
      rw [hX]
      exact (P.nodeMinusCoreCoordinates_mem_overlap v).1
    have hTarget : u.2 ∈ old.target := by
      rw [hU]
      exact old.map_source hOld
    have hInv : old.symm u.2 = x.2.val := by
      rw [hU]
      exact old.left_inv hOld
    have hFval : F u.2 = v.val.val.2 := by
      change P.minus.originalChart (old.symm u.2) = _
      rw [hInv,hX]
      exact P.nodeMinusCoreCoordinates_marked v
    refine ⟨⟨hTarget,by rw [hInv]; exact hMarkedSource⟩,?_⟩
    rw [hFval]
    exact P.nodeMinusCore_w_ne_zero v
  have hEq : Set.EqOn T
      (fun u : ℂ × ℂ => (u.1/F u.2,F u.2)) T.source := by
    intro u hu
    obtain ⟨x,v,hOld,hU,hNode,hX⟩ :=
      P.minusExtendedRelativeNode_witness_repaired anchor u hu
    have hActual : N (E.symm u) = v.val.val := by
      rw [hNode]
      exact P.centralExtendedNodeOpenChart_repaired_apply v.val
    have hInv : old.symm u.2 = x.2.val := by
      rw [hU]
      exact old.left_inv hOld
    have hF : F u.2 = v.val.val.2 := by
      change P.minus.originalChart (old.symm u.2) = _
      rw [hInv,hX]
      exact P.nodeMinusCoreCoordinates_marked v
    have hT : u.1 = v.val.val.1 * v.val.val.2 := by
      rw [hU,hX]
      rfl
    change N (E.symm u) = (u.1/F u.2,F u.2)
    rw [hActual,hF,hT]
    apply Prod.ext
    · change v.val.val.1 =
        (v.val.val.1 * v.val.val.2) / v.val.val.2
      exact (mul_div_cancel_left₀ _ (P.nodeMinusCore_w_ne_zero v)).symm
    · rfl
  exact ⟨hSource,hEq⟩

/-- WHOLE REAL ORIGINAL NEGATIVE chosen-core→node
transition is jointly COMPLEX ANALYTIC, using the
unchanged negative marked chart and true t/w reciprocal. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusRelative_to_node_analytic_repaired
    (anchor : P.ExtendedMinusCore) :
    let T := (P.extendedMinusRelativeChartAt_repaired anchor).symm.trans
      P.centralExtendedNodeOpenChart_repaired
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt P.minus.C σ
    P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    (P.extendedMinusRelativeChartAt_repaired anchor).symm.trans
      P.centralExtendedNodeOpenChart_repaired
  let S : Set (ℂ × ℂ) :=
    {u | u.2 ∈ F.source ∧ F u.2 ≠ 0}
  obtain ⟨hSub,hEq⟩ :=
    P.extendedMinusRelative_to_node_comparison_repaired anchor
  have hF : AnalyticOnNhd ℂ F F.source :=
    P.minus.originalChosen_to_marked_analyticOnNhd anchor.2.val
  have hModel : AnalyticOnNhd ℂ
      (fun u : ℂ × ℂ => (u.1/F u.2,F u.2)) S := by
    rintro ⟨t,u⟩ ⟨hu,hNZ⟩
    have hW : AnalyticAt ℂ
        (fun v : ℂ × ℂ => F v.2) (t,u) :=
      (hF u hu).comp analyticAt_snd
    exact (analyticAt_fst.div hW hNZ).prod hW
  exact AnalyticOnNhd.congr T.open_source
    (hModel.mono hSub) hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
