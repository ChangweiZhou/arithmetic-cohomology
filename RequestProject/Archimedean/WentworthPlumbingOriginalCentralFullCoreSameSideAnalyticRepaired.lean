module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreChartsRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# BOTH ORIGINAL FULL-DISK CORE CHART FAMILIES: ACTUAL SAME-SIDE HOLOMORPHICITY

In the CORRECTED unpunctured five-source family the unchanged
original projective-curve fixed exteriors have genuine source-level
OPEN EMBEDDINGS over the ENTIRE complex base disk, including t=0.
Their chosen relative coordinate charts are exactly
  (t,p)↦(t, originalChosenChart_p(p))
on the SAME old compact complex-fibre point spaces.

For any pair of positive original relative charts, the complete
partial-homeomorphism transition is literally the product of
the IDENTITY transition in complex t with the ORIGINAL existing
chosen-to-chosen curve chart transition. The original latter map
was independently proved jointly holomorphic on its source;
the former is the actual complex identity. Mathlib's literal
lift_openEmbedding_trans and product transition lemmas give exact
whole-source analytic compatibility of the two REAL total charts.

The negative original compact curve is handled separately with
its own old chosen charts; no spurious identification of positive
and negative original projective curves occurs at t=0.

These are SOURCE-CANDIDATE analytic transitions of the intended
CORRECTED five-source relative family (not legacy topology).
The node/core mixed overlaps and global IsManifold remain separate
required source theorems.

No Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance jointCoreAnalyticPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointCoreAnalyticMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance jointCoreAnalyticFamilyTopology :
    TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores

/-- ALL transitions of two actual positive original
relative charts in the SAME original sewn total family
are COMPLEX ANALYTIC in BOTH true coordinates (t,u).
There is no arbitrary analytic family compatibility input. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusRelativeCharts_analytic_repaired
    (p q : P.ExtendedPlusCore) :
    let T := (P.extendedPlusRelativeChartAt_repaired p).symm.trans
      (P.extendedPlusRelativeChartAt_repaired q)
    AnalyticOnNhd ℂ T T.source := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨p.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨p.2⟩
  let eCore : OpenPartialHomeomorph
      {u : ComplexRationalPoint P.plus.C σ //
        u ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let oldP := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth p.2.val
  let oldQ := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth q.2.val
  let ET : OpenPartialHomeomorph ℂ ℂ := eT.symm.trans eT
  let EC : OpenPartialHomeomorph ℂ ℂ :=
    (eCore.trans oldP).symm.trans (eCore.trans oldQ)
  have hETId : Set.EqOn ET (fun z : ℂ => z) ET.source := by
    intro z hz
    change eT (eT.symm z) = z
    exact eT.right_inv hz.1
  have hET : AnalyticOnNhd ℂ ET ET.source :=
    analyticTransition_originalParameterSelf ET hETId
  have hEC : AnalyticOnNhd ℂ EC EC.source :=
    analyticTransition_restrictOriginalOpen eCore oldP oldQ
      (complexFibreGlobalChartAt_transition_analyticOnNhd
        P.plus.C σ P.plus.hSmooth p.2.val q.2.val)
  change AnalyticOnNhd ℂ
    (((eT.prod (eCore.trans oldP)).lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.extendedPlusCore_isOpenEmbedding_repaired))
    (((eT.prod (eCore.trans oldP)).lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.extendedPlusCore_isOpenEmbedding_repaired)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
    OpenPartialHomeomorph.prod_symm_trans_prod]
  exact analyticTransition_originalProd ET EC hET hEC

/-- The original NEGATIVE compact curve's fixed-core
chosen relative charts are likewise jointly complex
analytic in (t,u) on their entire ACTUAL sewn overlap.
This is proved from its own original chosen charts and
not by identifying the positive/negative original curves. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusRelativeCharts_analytic_repaired
    (p q : P.ExtendedMinusCore) :
    let T := (P.extendedMinusRelativeChartAt_repaired p).symm.trans
      (P.extendedMinusRelativeChartAt_repaired q)
    AnalyticOnNhd ℂ T T.source := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨p.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨p.2⟩
  let eCore : OpenPartialHomeomorph
      {u : ComplexRationalPoint P.minus.C σ //
        u ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let oldP := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth p.2.val
  let oldQ := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth q.2.val
  let ET : OpenPartialHomeomorph ℂ ℂ := eT.symm.trans eT
  let EC : OpenPartialHomeomorph ℂ ℂ :=
    (eCore.trans oldP).symm.trans (eCore.trans oldQ)
  have hETId : Set.EqOn ET (fun z : ℂ => z) ET.source := by
    intro z hz
    change eT (eT.symm z) = z
    exact eT.right_inv hz.1
  have hET : AnalyticOnNhd ℂ ET ET.source :=
    analyticTransition_originalParameterSelf ET hETId
  have hEC : AnalyticOnNhd ℂ EC EC.source :=
    analyticTransition_restrictOriginalOpen eCore oldP oldQ
      (complexFibreGlobalChartAt_transition_analyticOnNhd
        P.minus.C σ P.minus.hSmooth p.2.val q.2.val)
  change AnalyticOnNhd ℂ
    (((eT.prod (eCore.trans oldP)).lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.extendedMinusCore_isOpenEmbedding_repaired))
    (((eT.prod (eCore.trans oldP)).lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.extendedMinusCore_isOpenEmbedding_repaired)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
    OpenPartialHomeomorph.prod_symm_trans_prod]
  exact analyticTransition_originalProd ET EC hET hEC


end ArithCoh.Archimedean.WentworthPlumbingSeam
end
