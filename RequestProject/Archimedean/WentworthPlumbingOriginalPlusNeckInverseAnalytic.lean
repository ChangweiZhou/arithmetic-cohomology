module

public import RequestProject.Archimedean.WentworthPlumbingOriginalPlusCoreNeckAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreNeckAnalyticComposition
public import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false

/-!
# The REVERSE genuine positive-core / sewn-neck holomorphic transition

A source-only analytic theorem for the original positive core ->
neck transition is not sufficient for full Riemann-surface
compatibility: the reverse transition, with the ACTUAL
OpenPartialHomeomorph inverse and target domain, is separate.

The preceding original-positive source now proves the exact
mathematical comparison on the ENTIRE genuine sewn transition
source:
  T.source ⊆ R.source,
  T = R on T.source,
where T is the ACTUAL sewn chosen-positive-core-to-neck
partial homeomorphism and R is the ORIGINAL unchanged
chosen-to-marked partial chart transition on the original
compact curve.

The original complex-fibre project ALSO proves that R.symm
is analytic on R.target. The following elementary but
important transfer theorem now PROVES, rather than assumes,
that:
  T.target ⊆ R.target,
  T.symm = R.symm on T.target.

The proof uses only exact source inclusion, value equality
and both real partial-homeomorphism inverse laws. Therefore
the analytic original inverse comparison descends to
the ACTUAL sewn reverse transition N.symm.trans Core.

This closes BOTH positive mixed chart directions at
SOURCE-CANDIDATE level, without complex inverse-function
axioms or a fake prescribed holomorphic sewing atlas.

The negative original-core reciprocal case and universal
pairwise atlas assembly remain open.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- EXACT reverse analytic-compatibility transfer: if two
genuine partial homeomorphisms agree on T's original open
source, and that source lies in R's open source, the inverse
maps agree on T's genuine target. Hence an independently
proved ORIGINAL analytic inverse R.symm supplies analytic
regularity of T.symm, with no differentiability assumption
on T.symm itself. -/
theorem analyticTransition_reverse_of_source_eqOn
    (T R : OpenPartialHomeomorph ℂ ℂ)
    (hSub : T.source ⊆ R.source)
    (hEq : Set.EqOn T R T.source)
    (hOriginalInverse : AnalyticOnNhd ℂ R.symm R.target) :
    AnalyticOnNhd ℂ T.symm T.target := by
  have hTarget : T.target ⊆ R.target := by
    intro y hy
    let x : ℂ := T.symm y
    have hx : x ∈ T.source := T.map_target hy
    have hrx : x ∈ R.source := hSub hx
    have hTR : T x = R x := hEq hx
    have hRy : R x = y :=
      hTR.symm.trans (T.right_inv hy)
    rw [← hRy]
    exact R.map_source hrx
  have hInverseEq : Set.EqOn T.symm R.symm T.target := by
    intro y hy
    let x : ℂ := T.symm y
    have hx : x ∈ T.source := T.map_target hy
    have hrx : x ∈ R.source := hSub hx
    have hTR : T x = R x := hEq hx
    have hRy : R x = y :=
      hTR.symm.trans (T.right_inv hy)
    have hRinv : R.symm y = x := by
      rw [← hRy]
      exact R.left_inv hrx
    exact hRinv.symm
  exact AnalyticOnNhd.congr T.symm.open_source
    (hOriginalInverse.mono hTarget) hInverseEq

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a : ℝ}
  (pl : OriginalBalancedCutPlumbing σ a)

local instance reversePositiveOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance reversePositiveOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance reversePositiveSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The ACTUAL original sewn-neck-to-positive-core transition
is complex analytic on its ENTIRE original open target.
This is proved by transporting the existing ORIGINAL
marked-to-chosen analytic inverse through the actual
pointwise equality of original/swen coordinates, not
by presupposing the desired global IsManifold structure. -/
theorem OriginalBalancedCutPlumbing.neck_to_plusCore_analyticOnNhd
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    let T := pl.originalNeckOpenChart.symm.trans
      pl.plusOriginalCoreChartAt p
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  let R : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.plus.originalChart
  let T : OpenPartialHomeomorph ℂ ℂ :=
    (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  obtain ⟨hSource,hSame⟩ :=
    pl.plusCore_to_neck_originalComparison p
  have hOriginalInverse :
      AnalyticOnNhd ℂ R.symm R.target := by
    change AnalyticOnNhd ℂ
      (pl.plus.originalChart.symm.trans old)
      (pl.plus.originalChart.symm.trans old).source
    exact pl.plus.originalMarked_to_chosen_analyticOnNhd p.val
  change AnalyticOnNhd ℂ T.symm T.target
  exact analyticTransition_reverse_of_source_eqOn
    T R hSource hSame hOriginalInverse

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
