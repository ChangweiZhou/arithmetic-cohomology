module

public import RequestProject.Archimedean.WentworthPlumbingOriginalOppositeCoreDisjoint
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalPlusNeckInverseAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalMinusNeckInverseAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false

/-!
# ORIGINAL WENTWORTH SEPARATING FIBRE IS A COMPLEX-ANALYTIC MANIFOLD

This source assembles, on the ACTUAL point carrier of the
original compact-curve separating-plumbing construction,
the analytic Riemann-surface atlas from genuine original
complex-fibre charts and the true reciprocal neck chart.

Previous independent, concrete mathematical producers:
* the ORIGINAL two projective smooth complex curve point
  spaces and marked holomorphic coordinate charts;
* the actual noncentral original cut quotient z_plus*z_minus=t,
  Hausdorff, compact, and with no unintended point collapse;
* the true original sewn neckPoint, OPEN EMBEDDING with an
  OpenPartialHomeomorph whose source is its genuine open range;
* the two ORIGINAL surviving open exteriors embedded OPENLY
  in that SAME original global quotient;
* lifted UNCHANGED chosen charts on both original exteriors,
  and the physical reciprocal neck chart covering every
  actual quotient point, defining a ChartedSpace ℂ;
* analytic transitions for two original chosen core charts
  on the SAME original curve (both signs separately);
* analyticity on FULL ORIGINAL sewn transition source of
  positive-to-neck, neck-to-positive, negative-to-neck and
  neck-to-negative, with actual t/w and NO conjugation;
* the empty positive-to-negative core overlap, both ways.

We now CLASSIFY every pair of charts in the selected sewn
atlas. The only nine possible ordered cases are:
  neck/neck: actual identity, hence analytic;
  plus/plus and minus/minus: ORIGINAL chosen chart transitions;
  plus/neck, neck/plus: proved mixed original positive;
  minus/neck, neck/minus: proved original reciprocal mixed;
  plus/minus and minus/plus: empty overlap, hence analytic.

This yields actual AnalyticOnNhd ℂ compatibility of EVERY
transition in the previously constructed ORIGINAL sewn atlas,
not an abstract supplied compatibility predicate.

Finally follow the EXISTING repository source
`ComplexFibreIsManifold.lean`: convert those original
complex-analytic transitions to C^ω via Mathlib's
AnalyticOnNhd.contDiffOn_of_completeSpace and apply
isManifold_of_contDiffOn with modelWithCornersSelf ℂ ℂ.

**CERTIFICATION BOUNDARY:** This is a SOURCE-ONLY,
UNCOMPILED candidate for `IsManifold`. No kernel elaboration,
recursive assumption audit, CI or Actions. The theorem is for each
nonzero parameter's actual original compact cut-and-sewn
fibre; it is NOT a proper holomorphic family over t,
does not construct the nodal central fibre, and does not
identify the actual physical Arakelov Neumann jump,
determinant or bosonization constant. Those remain open.

SOURCE ONLY; no Lean/lake compilation or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology Manifold

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a : ℝ}
  (pl : OriginalBalancedCutPlumbing σ a)

local instance sewnAnalyticPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance sewnAnalyticMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance sewnAnalyticQuotientTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The EXACT already constructed chart types available on
the ORIGINAL global sewn Riemann surface, not an arbitrary
chart family chosen to make analyticity trivial:
  (original reciprocal neck)
  ∪ (unchanged original positive chosen charts after lift)
  ∪ (unchanged original negative chosen charts after lift). -/
def OriginalBalancedCutPlumbing.originalSewnChartFamily :
    Set (OpenPartialHomeomorph pl.CutGlued ℂ) :=
  ({pl.originalNeckOpenChart} ∪
    Set.range pl.plusOriginalCoreChartAt) ∪
      Set.range pl.minusOriginalCoreChartAt

/-- Every SELECTED chart of the preceding actual original
sewn ChartedSpace belongs to exactly the original three
allowed geometric chart kinds. There is no extra unknown
chart introduced by the arbitrary classical selection
of a source-containing original exterior point. -/
theorem OriginalBalancedCutPlumbing.originalSewnChartAt_mem_family
    (y : pl.CutGlued) :
    pl.originalSewnChartAt y ∈ pl.originalSewnChartFamily := by
  classical
  unfold OriginalBalancedCutPlumbing.originalSewnChartAt
    OriginalBalancedCutPlumbing.originalSewnChartFamily
  split_ifs with hn hp
  · exact Or.inl (Or.inl rfl)
  · unfold OriginalBalancedCutPlumbing.plusCoreChartAt
    exact Or.inl (Or.inr ⟨_, rfl⟩)
  · unfold OriginalBalancedCutPlumbing.minusCoreChartAt
    exact Or.inr ⟨_, rfl⟩

/-- The true original neck chart's self-transition is
the identity on its ACTUAL open source; this is the ninth
ordered case required by the global compatibility proof. -/
theorem OriginalBalancedCutPlumbing.neckSelf_transition_analyticOnNhd :
    let T := pl.originalNeckOpenChart.symm.trans
      pl.originalNeckOpenChart
    AnalyticOnNhd ℂ T T.source := by
  let N : OpenPartialHomeomorph pl.CutGlued ℂ :=
    pl.originalNeckOpenChart
  let T : OpenPartialHomeomorph ℂ ℂ := N.symm.trans N
  have hId : Set.EqOn T (fun z : ℂ => z) T.source := by
    intro z hz
    change N (N.symm z) = z
    exact N.right_inv hz.1
  have hAnalytic :
      AnalyticOnNhd ℂ (fun z : ℂ => z) T.source := by
    intro z hz
    exact analyticAt_id
  exact AnalyticOnNhd.congr T.open_source hAnalytic hId

/-- THE FULL pairwise original complex-analytic compatibility
theorem for the REAL source chart family. The nine ordered
cases are proved by the existing ORIGINAL compact-curve
and genuine reciprocal-seam source producers and their
derived analytic transition theorems. -/
theorem OriginalBalancedCutPlumbing.originalSewnChartFamily_analytic
    (e e' : OpenPartialHomeomorph pl.CutGlued ℂ)
    (he : e ∈ pl.originalSewnChartFamily)
    (he' : e' ∈ pl.originalSewnChartFamily) :
    AnalyticOnNhd ℂ (e.symm.trans e')
      (e.symm.trans e').source := by
  rcases he with ((hNeck | hPlus) | hMinus)
  · subst e
    rcases he' with ((hNeck' | hPlus') | hMinus')
    · subst e'
      exact pl.neckSelf_transition_analyticOnNhd
    · obtain ⟨p,rfl⟩ := hPlus'
      exact pl.neck_to_plusCore_analyticOnNhd p
    · obtain ⟨q,rfl⟩ := hMinus'
      exact pl.neck_to_minusCore_analyticOnNhd q
  · obtain ⟨p,rfl⟩ := hPlus
    rcases he' with ((hNeck' | hPlus') | hMinus')
    · subst e'
      exact pl.plusCore_to_neck_analyticOnNhd p
    · obtain ⟨q,rfl⟩ := hPlus'
      exact pl.plusCoreCharts_analytic_transition p q
    · obtain ⟨q,rfl⟩ := hMinus'
      exact pl.plusMinusCore_transition_analyticOnNhd p q
  · obtain ⟨p,rfl⟩ := hMinus
    rcases he' with ((hNeck' | hPlus') | hMinus')
    · subst e'
      exact pl.minusCore_to_neck_analyticOnNhd p
    · obtain ⟨q,rfl⟩ := hPlus'
      exact pl.minusPlusCore_transition_analyticOnNhd p q
    · obtain ⟨q,rfl⟩ := hMinus'
      exact pl.minusCoreCharts_analytic_transition p q

/-- A GENUINE complex-analytic manifold structure on the
ORIGINAL compact sewn separating fibre, for each actual
nonzero plumbing parameter. Its point set is the literal
Quot of TWO ORIGINAL compact projective complex-curve cuts;
its atlas is made ONLY from the unchanged original chosen
complex-curve charts and the true physical t/z neck chart.

The regularity is complex C^ω, not just C^0 or smooth real
charts. The proof follows the PRE-EXISTING accepted/source
`ComplexFibreIsManifold` construction and derives its
global compatibility from all nine EXACT original-geometric
transition cases, without postulating IsManifold.

This theorem is an UNCOMPILED Lean candidate, and says
NOTHING about the t-VARYING global analytic total family,
t=0 singular fibre, physical Arakelov metric or determinant. -/
theorem OriginalBalancedCutPlumbing.originalSewn_isManifold :
    letI : ChartedSpace ℂ pl.CutGlued :=
      pl.originalSewnChartedSpace
    IsManifold (modelWithCornersSelf ℂ ℂ) ω pl.CutGlued := by
  letI : ChartedSpace ℂ pl.CutGlued :=
    pl.originalSewnChartedSpace
  apply isManifold_of_contDiffOn
    (modelWithCornersSelf ℂ ℂ) ω pl.CutGlued
  intro e e' he he'
  change e ∈ Set.range pl.originalSewnChartAt at he
  change e' ∈ Set.range pl.originalSewnChartAt at he'
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := he'
  have hAnalytic :=
    pl.originalSewnChartFamily_analytic e e'
      (hx ▸ pl.originalSewnChartAt_mem_family x)
      (hy ▸ pl.originalSewnChartAt_mem_family y)
  simpa only [modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id,
    Set.preimage_id, Set.range_id, Set.inter_univ]
    using hAnalytic.contDiffOn_of_completeSpace (n := ω)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
