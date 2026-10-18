module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointGlobalChartedSpace
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreCoreAnalyticTransitions
public import RequestProject.Archimedean.ComplexFibreGlobalTransitions
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# JOINTLY holomorphic relative transitions of unchanged ORIGINAL SAME-SIDE cores

The preceding module constructs REAL two-complex-dimensional
relative original core charts on the actual sewn total family:
  (t,p) ↦ (t,originalChosenChart_p(p)),
from a SINGLE fixed positive or negative compact projective
complex curve with no t-dependent reselection of charts.

For TWO such positive relative core charts their genuine
transition is the literal PRODUCT
  (originalParameterIdentity) ×
  (oldOriginalChosenChart_p^{-1}∘oldOriginalChosenChart_q).
The second factor's entire analytic overlap was ALREADY
proved in the arithmetic-cohomology complex-fibre source,
and its restriction to the fixed original exterior was
proved in WentworthPlumbingOriginalCoreCoreAnalyticTransitions.
The first factor is the actual holomorphic complex identity.

Mathlib's `lift_openEmbedding_trans` and
`prod_symm_trans_prod` identify the full sewn relative
transition with this specific product map, not just with
a pointwise guessed scalar formula. Elementary
`AnalyticAt.prod`, `analyticAt_fst`, and
`analyticAt_snd` transfer holomorphicity to ℂ×ℂ.

Exactly the same argument works for two NEGATIVE original
core charts, whose underlying original curve is fixed
but different from the positive original curve.

These two whole-source analytic theorems close the SAME-SIDE
relative complex chart compatibility gates. The mixed
plus/neck and minus/neck TWO-variable transitions still
require their original (t,z) coordinate comparisons.
Do not infer a global `IsManifold` from these two cases.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- A literal PRODUCT of two genuine analytic partial
homeomorphism coordinate functions is JOINTLY COMPLEX
ANALYTIC on the FULL product of their true open sources.

This is the analytic ℂ² input that prevents a false
upgrade from separate continuity or real smoothness. -/
theorem analyticTransition_originalProd
    (A B : OpenPartialHomeomorph ℂ ℂ)
    (hA : AnalyticOnNhd ℂ A A.source)
    (hB : AnalyticOnNhd ℂ B B.source) :
    AnalyticOnNhd ℂ (A.prod B) (A.prod B).source := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change AnalyticAt ℂ
    (fun x : ℂ × ℂ => (A x.1,B x.2)) (t,z)
  exact ((hA t ht).comp analyticAt_fst).prod
    ((hB z hz).comp analyticAt_snd)

/-- Actual original open punctured-disk coordinate
`t↦t` has analytic self-transition on its true
punctured complex-domain open partial chart. -/
theorem analyticTransition_originalParameterSelf
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hId : Set.EqOn e (fun z : ℂ => z) e.source) :
    AnalyticOnNhd ℂ e e.source := by
  have hAnalytic : AnalyticOnNhd ℂ
      (fun z : ℂ => z) e.source :=
    fun _ _ => analyticAt_id
  exact AnalyticOnNhd.congr e.open_source hAnalytic hId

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
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- ALL transitions of two actual positive original
relative charts in the SAME original sewn total family
are COMPLEX ANALYTIC in BOTH true coordinates (t,u).
There is no arbitrary analytic family compatibility input. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRelativeCharts_analytic
    (p q : P.FixedPlusCore) :
    let T := (P.fixedPlusRelativeChartAt p).symm.trans
      (P.fixedPlusRelativeChartAt q)
    AnalyticOnNhd ℂ T T.source := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t},P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨p.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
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
      P.fixedPlusCoreIntoTotal_isOpenEmbedding).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.fixedPlusCoreIntoTotal_isOpenEmbedding))
    (((eT.prod (eCore.trans oldP)).lift_openEmbedding
      P.fixedPlusCoreIntoTotal_isOpenEmbedding).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.fixedPlusCoreIntoTotal_isOpenEmbedding)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
    OpenPartialHomeomorph.prod_symm_trans_prod]
  exact analyticTransition_originalProd ET EC hET hEC

/-- The original NEGATIVE compact curve's fixed-core
chosen relative charts are likewise jointly complex
analytic in (t,u) on their entire ACTUAL sewn overlap.
This is proved from its own original chosen charts and
not by identifying the positive/negative original curves. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusRelativeCharts_analytic
    (p q : P.FixedMinusCore) :
    let T := (P.fixedMinusRelativeChartAt p).symm.trans
      (P.fixedMinusRelativeChartAt q)
    AnalyticOnNhd ℂ T T.source := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t},P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨p.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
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
      P.fixedMinusCoreIntoTotal_isOpenEmbedding).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.fixedMinusCoreIntoTotal_isOpenEmbedding))
    (((eT.prod (eCore.trans oldP)).lift_openEmbedding
      P.fixedMinusCoreIntoTotal_isOpenEmbedding).symm.trans
      ((eT.prod (eCore.trans oldQ)).lift_openEmbedding
        P.fixedMinusCoreIntoTotal_isOpenEmbedding)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans,
    OpenPartialHomeomorph.prod_symm_trans_prod]
  exact analyticTransition_originalProd ET EC hET hEC

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
