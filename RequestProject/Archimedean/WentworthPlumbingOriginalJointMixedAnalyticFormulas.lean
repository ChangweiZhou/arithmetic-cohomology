module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedCoreNeckCoordinates
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreNeckAnalyticComposition
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition

set_option autoImplicit false

/-!
# TRUE JOINTLY complex-analytic original fixed-core / relative neck scalar formulas

The real original parameter-dependent sewn quotient has now
been shown to admit a covering ChartedSpace ℂ² with THREE
families of genuinely constructed original geometry charts:
  fixed old plus core, fixed old minus core and the true
  holomorphic (t,z) reciprocal neck.

The previous source proved on ACTUAL same-point overlap
witnesses that the plus neck coordinate is the unchanged
old plus marked coordinate z_+, whereas on the negative
side it is the holomorphic reciprocal z=t/z_-.

The analytic issue is complex TWO-VARIABLE regularity,
not separate holomorphicity in z for fixed t.

Let F:ℂ⇀ℂ be the original marked-from-chosen partial
chart transition for one of the ORIGINAL compact curves,
whose genuine entire-source complex analyticity was
already proved in ComplexFibreGlobalTransitions and
OriginalCoreNeckAnalyticComposition. Then:
  positive chosen-to-neck:
    (t,u) ↦ (t,F(u));
  negative chosen-to-neck:
    (t,u) ↦ (t,t/F(u)).
For the reverse change let G:ℂ⇀ℂ be the ORIGINAL
chosen-from-marked inverse transition:
  positive neck-to-chosen:
    (t,z) ↦ (t,G(z));
  negative neck-to-chosen:
    (t,z) ↦ (t,G(t/z)).

The following source proves all FOUR maps are jointly
COMPLEX ANALYTIC on the natural original chart target
domains, excluding exactly the true inverse pole F(u)=0
or z=0 as appropriate. Proofs use actual analytic
first/second coordinate projections and `AnalyticAt.prod`,
`AnalyticAt.div` and `AnalyticAt.comp`.

IMPORTANT: The analytic formulae are now source-level
producers and their ACTUAL pointwise sewn-coordinate
identities are independently source-proved, but we have
not yet proved their EqOn on EVERY point of the lifted
full mixed `OpenPartialHomeomorph` source. That exact
domain comparison is the next G1C-3B analytic leaf;
do not label the global total family IsManifold yet.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance actualMixedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance actualMixedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The TRUE ORIGINAL marked positive coordinate, composed
with any original chosen holomorphic chart, yields a
JOINTLY analytic relative map (t,u)→(t,F(u)).
The first complex parameter is unchanged. -/
theorem OriginalFixedTwoCurvePlumbing.plusChosen_jointNeckFormula_analytic
    (p : ComplexRationalPoint P.plus.C σ) :
    let old := complexFibreGlobalChartAt P.plus.C σ P.plus.hSmooth p
    let F := old.symm.trans P.plus.originalChart
    AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => (x.1,F x.2))
      {x | x.2 ∈ F.source} := by
  let old := complexFibreGlobalChartAt P.plus.C σ P.plus.hSmooth p
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  have hF : AnalyticOnNhd ℂ F F.source :=
    P.plus.originalChosen_to_marked_analyticOnNhd p
  rintro ⟨t,u⟩ hu
  change AnalyticAt ℂ
    (fun x : ℂ × ℂ => (x.1,F x.2)) (t,u)
  exact analyticAt_fst.prod
    ((hF u hu).comp analyticAt_snd)

/-- The ORIGINAL negative chosen-to-neck joint
two-dimensional transition is
  (t,u)↦(t,t/F(u)),
NOT the one-variable map with t silently fixed.
It is analytic where the genuine old marked
coordinate F(u) is nonzero. -/
theorem OriginalFixedTwoCurvePlumbing.minusChosen_jointNeckFormula_analytic
    (p : ComplexRationalPoint P.minus.C σ) :
    let old := complexFibreGlobalChartAt P.minus.C σ P.minus.hSmooth p
    let F := old.symm.trans P.minus.originalChart
    AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => (x.1,x.1/F x.2))
      {x | x.2 ∈ F.source ∧ F x.2 ≠ 0} := by
  let old := complexFibreGlobalChartAt P.minus.C σ P.minus.hSmooth p
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  have hF : AnalyticOnNhd ℂ F F.source :=
    P.minus.originalChosen_to_marked_analyticOnNhd p
  rintro ⟨t,u⟩ ⟨hSource,hNonzero⟩
  change AnalyticAt ℂ
    (fun x : ℂ × ℂ => (x.1,x.1/F x.2)) (t,u)
  exact analyticAt_fst.prod
    (analyticAt_fst.div
      ((hF u hSource).comp analyticAt_snd)
      hNonzero)

/-- On the ORIGINAL positive marked neck the inverse
relative coordinate is (t,z)↦(t,G(z)), with G the true
old original marked-to-chosen analytic transition,
and therefore is jointly analytic on its actual source. -/
theorem OriginalFixedTwoCurvePlumbing.plusNeck_jointChosenFormula_analytic
    (p : ComplexRationalPoint P.plus.C σ) :
    let old := complexFibreGlobalChartAt P.plus.C σ P.plus.hSmooth p
    let G := P.plus.originalChart.symm.trans old
    AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => (x.1,G x.2))
      {x | x.2 ∈ G.source} := by
  let old := complexFibreGlobalChartAt P.plus.C σ P.plus.hSmooth p
  let G : OpenPartialHomeomorph ℂ ℂ :=
    P.plus.originalChart.symm.trans old
  have hG : AnalyticOnNhd ℂ G G.source :=
    P.plus.originalMarked_to_chosen_analyticOnNhd p
  rintro ⟨t,z⟩ hz
  change AnalyticAt ℂ
    (fun x : ℂ × ℂ => (x.1,G x.2)) (t,z)
  exact analyticAt_fst.prod
    ((hG z hz).comp analyticAt_snd)

/-- On the ORIGINAL negative marked neck the inverse
relative coordinate is (t,z)↦(t,G(t/z)), where G is
the original negative marked-to-chosen analytic chart
transition. The map is JOINTLY complex analytic,
including its true dependence on the complex
smoothing parameter t and original reciprocal z. -/
theorem OriginalFixedTwoCurvePlumbing.minusNeck_jointChosenFormula_analytic
    (p : ComplexRationalPoint P.minus.C σ) :
    let old := complexFibreGlobalChartAt P.minus.C σ P.minus.hSmooth p
    let G := P.minus.originalChart.symm.trans old
    AnalyticOnNhd ℂ
      (fun x : ℂ × ℂ => (x.1,G (x.1/x.2)))
      {x | x.2 ≠ 0 ∧ x.1/x.2 ∈ G.source} := by
  let old := complexFibreGlobalChartAt P.minus.C σ P.minus.hSmooth p
  let G : OpenPartialHomeomorph ℂ ℂ :=
    P.minus.originalChart.symm.trans old
  have hG : AnalyticOnNhd ℂ G G.source :=
    P.minus.originalMarked_to_chosen_analyticOnNhd p
  rintro ⟨t,z⟩ ⟨hzNonzero,hSource⟩
  have hRecip : AnalyticAt ℂ
      (fun x : ℂ × ℂ => x.1/x.2) (t,z) :=
    analyticAt_fst.div analyticAt_snd hzNonzero
  have hSecond : AnalyticAt ℂ
      (fun x : ℂ × ℂ => G (x.1/x.2)) (t,z) :=
    (hG (t/z) hSource).comp hRecip
  change AnalyticAt ℂ
    (fun x : ℂ × ℂ => (x.1,G (x.1/x.2))) (t,z)
  exact analyticAt_fst.prod hSecond

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
