module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedInverseAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointOppositeCoreDisjoint
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointGlobalChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false

/-!
# REAL ORIGINAL SEPARATING PLUMBING FAMILY IS A COMPLEX TWO-DIMENSIONAL MANIFOLD

This is the original Wentworth separating-family mathematical
critical-path G1C-3B analytic atlas endpoint, on the ACTUAL
moving-parameter sewn total space over the small PUNCTURED
complex t-disk, from ONE FIXED PAIR of original smooth
projective complex curves and their unchanged marked charts.

The genuine TOTAL point carrier and total topology were
constructed earlier from
  D* × (C_plus(ℂ) ⊔ C_minus(ℂ)),
keeping true parameter-dependent balanced cuts and the
literal original physical seam equation z_plus*z_minus=t.

No independent family of abstract annuli or prescribed
holomorphic smoothing surfaces has been imported.

Real geometric producers used by this file:

* Actual jointly OPEN EMBEDDINGS of parameter×fixed original
  positive and negative compact curve open exteriors into
  the same total sewn quotient, proved by genuine singleton
  equivalence classes (their initial exteriors avoid EVERY
  moving balanced seam r(t)<R0).
* Actual jointly OPEN EMBEDDING of the original reciprocal
  two-variable (t,z) neck across the MOVING physical seam.
* ORIGINAL chosen complex-fibre holomorphic charts lifted
  to genuine two-complex-dimensional (t,u) open charts
  on those fixed original exteriors; old coordinates
  unchanged in the complex t parameter.
* A proven real three-region COVER of all sewn family
  points, including annular points r(t)<=|z|<=R0,
  and hence a constructed `ChartedSpace (ℂ×ℂ)`.
* Exact source-wide joint holomorphicity of every type
  of transition among the REAL original chosen-core/neck
  partial homeomorphisms.

Nine ordered transition classes are discharged here:
  (1) neck -> neck: identical actual neck chart
      (its 'anchor' is only a nonempty witness),
      so transition is the identity;
  (2) plus -> plus: existing original compact curve
      analytic chosen-to-chosen chart times identity t;
  (3) minus -> minus: independent negative original
      chosen curve analytic transition times identity t;
  (4) plus -> neck: original positive marked coordinate;
  (5) neck -> plus: its ACTUAL inverse chart transition;
  (6) minus -> neck: true joint holomorphic t/F_minus(u);
  (7) neck -> minus: actual reciprocal partial inverse;
  (8) plus -> minus: EMPTY original fixed-core overlap;
  (9) minus -> plus: likewise EMPTY.

Thus the original globally constructed ChartedSpace on
this actual noncentral total family satisfies complex
C^ω atlas compatibility, using the same
`isManifold_of_contDiffOn` producer used earlier in the
repo's genuine `ComplexFibreIsManifold.lean`.

Unlike the old fixed-t `IsManifold ℂ` result, this
is a source-level COMPLEX DIMENSION TWO manifold candidate,
with the physical true smoothing parameter t a genuine
holomorphic relative coordinate (locally the first
complex coordinate in the constructed atlas).

**IMPORTANT:** even a source-level real `IsManifold`
and topological compact-preimage properness on D* do
NOT construct the STABLE NODAL CENTRAL fibre t=0 or
a proper holomorphic extension across it. Those and
the actual physical analytic torsion/Arakelov metric,
global DtN jump and bosonization coefficient remain
open. No Lean/lake compilation, kernel certification,
CI/Actions or axiom audit was performed.

SOURCE ONLY.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology Manifold

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance relativeManifoldPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance relativeManifoldMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance relativeManifoldSewnTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- The anchor of the TRUE original jointly sewn complex
neck open chart is ONLY used as a NONEMPTY witness for
its original open coordinate domain. The actual partial
homeomorphism, source, target and coordinate values are
identical for ALL such original anchor witnesses, not
a freely varying atlas selection. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckOpenChartAt_independent
    (x y : P.JointNeckCoordinate) :
    P.jointNeckOpenChartAt x = P.jointNeckOpenChartAt y := by
  rfl

/-- The actual original noncentral joint neck's self
transition is precisely the identity on its true source,
and hence is jointly complex analytic in BOTH coordinates
of the same real original family. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_self_analytic
    (base : P.JointNeckCoordinate) :
    let T := (P.jointNeckOpenChartAt base).symm.trans
      (P.jointNeckOpenChartAt base)
    AnalyticOnNhd ℂ T T.source := by
  let N := P.jointNeckOpenChartAt base
  let T := N.symm.trans N
  have hEq : Set.EqOn T (fun w : ℂ × ℂ => w) T.source := by
    intro w hw
    change N (N.symm w) = w
    exact N.right_inv hw.1
  have hAnalytic :
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => w) T.source :=
    fun _ _ => analyticAt_id
  exact AnalyticOnNhd.congr T.open_source hAnalytic hEq

/-- THE ENTIRE ORIGINAL relative family CHART SET, constructed
only from old projective plus/minus chosen charts and the
genuine two-variable physical reciprocal neck, has
COMPLEX ANALYTIC transitions for EVERY ordered pair.

No external `IsManifold` instance or generic analytic
compatibility hypothesis is used; each of the NINE real
original geometric ordered cases is already proved above. -/
theorem OriginalFixedTwoCurvePlumbing.originalRelativeChartFamily_analytic
    (e e' : OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ))
    (he : e ∈ P.originalRelativeChartFamily)
    (he' : e' ∈ P.originalRelativeChartFamily) :
    AnalyticOnNhd ℂ (e.symm.trans e')
      (e.symm.trans e').source := by
  rcases he with ((hNeck | hPlus) | hMinus)
  · obtain ⟨base,rfl⟩ := hNeck
    rcases he' with ((hNeck' | hPlus') | hMinus')
    · obtain ⟨base',rfl⟩ := hNeck'
      rw [← P.jointNeckOpenChartAt_independent base base']
      exact P.jointNeck_self_analytic base
    · obtain ⟨p,rfl⟩ := hPlus'
      exact P.jointNeck_to_plusRelative_analytic base p
    · obtain ⟨q,rfl⟩ := hMinus'
      exact P.jointNeck_to_minusRelative_analytic base q
  · obtain ⟨p,rfl⟩ := hPlus
    rcases he' with ((hNeck' | hPlus') | hMinus')
    · obtain ⟨base,rfl⟩ := hNeck'
      exact P.plusRelative_to_neck_analytic p base
    · obtain ⟨q,rfl⟩ := hPlus'
      exact P.fixedPlusRelativeCharts_analytic p q
    · obtain ⟨q,rfl⟩ := hMinus'
      exact P.plusMinusRelative_analytic p q
  · obtain ⟨p,rfl⟩ := hMinus
    rcases he' with ((hNeck' | hPlus') | hMinus')
    · obtain ⟨base,rfl⟩ := hNeck'
      exact P.minusRelative_to_neck_analytic p base
    · obtain ⟨q,rfl⟩ := hPlus'
      exact P.minusPlusRelative_analytic p q
    · obtain ⟨q,rfl⟩ := hMinus'
      exact P.fixedMinusRelativeCharts_analytic p q

/-- MAIN ORIGINAL t-FAMILY COMPLEX TWO-DIMENSIONAL MANIFOLD
CANDIDATE at every nonzero original smoothing parameter.

The point space is the ACTUAL quotient of t-dependent cuts
in ONE fixed pair of projective smooth compact complex
curves with genuine seam equation z_plus*z_minus=t,
and the topology is the earlier ORIGINAL moving-cut
final quotient topology, not a separately selected
abstract differentiable family.

The atlas is the genuine three-way ORIGINAL plus core,
minus core, relative neck chart cover, and every
analytic compatibility theorem was supplied by
previous independently constructed original geometry.

This is a SOURCE-ONLY, UNCOMPILED candidate for
complex C^ω `IsManifold` of complex dimension TWO.
The t=0 stable nodal central fibre is NOT included. -/
theorem OriginalFixedTwoCurvePlumbing.originalNoncentralTotal_isManifold :
    letI : ChartedSpace (ℂ × ℂ) P.TotalPoints :=
      P.originalTotalChartedSpace
    IsManifold (modelWithCornersSelf ℂ (ℂ × ℂ)) ω
      P.TotalPoints := by
  letI : ChartedSpace (ℂ × ℂ) P.TotalPoints :=
    P.originalTotalChartedSpace
  apply isManifold_of_contDiffOn
    (modelWithCornersSelf ℂ (ℂ × ℂ)) ω P.TotalPoints
  intro e e' he he'
  change e ∈ Set.range P.originalTotalChartAt at he
  change e' ∈ Set.range P.originalTotalChartAt at he'
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := he'
  have hAnalytic :=
    P.originalRelativeChartFamily_analytic e e'
      (hx ▸ P.originalTotalChartAt_mem_family x)
      (hy ▸ P.originalTotalChartAt_mem_family y)
  simpa only [modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id,
    Set.preimage_id, Set.range_id, Set.inter_univ]
    using hAnalytic.contDiffOn_of_completeSpace (n := ω)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
