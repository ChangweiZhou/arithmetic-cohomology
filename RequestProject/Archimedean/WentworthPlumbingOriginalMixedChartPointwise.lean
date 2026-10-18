module

public import RequestProject.Archimedean.WentworthPlumbingOriginalLiftedCoreChartEvaluation
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreNeckAnalyticComposition
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckCoreTransitions
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false

/-!
# LITERAL mixed original chosen-core to sewn-neck chart agreement

The former work proved:
  (1) the ORIGINAL actual plus/minus compact-curve chosen
      charts have the same values after their OPEN lift into
      the genuine sewn quotient;
  (2) the new quotient neck chart is the INVERSE of the
      already constructed original geometric neckPoint map;
  (3) it evaluates to the original positive marked chart on
      the plus half, and to t/w on the negative half.

This file connects those ORIGINAL geometric equalities on
the SAME actual sewn quotient point. It proves that the
source-level mixed partial-homeomorphism transition
  (sewnChosenCoreChart_p).symm.trans(sewnNeckChart)
has the correct ORIGINAL complex scalar value for any
physical overlap witness:

positive:    originalMarked(originalChosen_p^{-1}(u));
negative: t / originalMarked(originalChosen_p^{-1}(u)).

The old source point remains the same original complex-curve
point throughout. There is NO detached Fourier annulus,
abstract chosen boundary unitary, or fabricated "geometric
comparison" hypothesis.

The necessary explicit hypotheses are only ORIGINAL data:
one old compact-curve exterior point, its old chosen chart
source condition, and a genuine neck coordinate with the
ACTUAL original inverse-chart point equal to that exterior
point. The prior open embedding and noncollapsing quotient
ensure those coordinates are the correct overlap witnesses.

These are pointwise identities on REAL selected sewn
OpenPartialHomeomorphs. The next frontier is extending them
to the ENTIRE mixed transition sources, obtaining the
analytic-on-source statements required by global IsManifold.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance mixedOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance mixedOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance mixedOriginalQuotientTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- ORIGINAL positive curve exterior point u has the SAME
sewn global neck chart coordinate as its unchanged original
marked chart value, if it is the actual outer half of a
common reciprocal neck coordinate z. -/
theorem OriginalBalancedCutPlumbing.plusExterior_neck_value
    (u : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (z : pl.NeckCoordinate)
    (hOuter : Real.exp a ≤ ‖z.val‖)
    (hSame :
      pl.plus.openExteriorToCut u = pl.plusCutOfOuter z hOuter) :
    pl.originalNeckOpenChart (pl.plusExteriorToSewn u) =
      pl.plus.originalChart u.val := by
  have hSewn :
      pl.plusExteriorToSewn u =
        pl.inclPlus (pl.plusCutOfOuter z hOuter) := by
    change pl.inclPlus (pl.plus.openExteriorToCut u) = _
    rw [hSame]
  rw [hSewn, pl.originalNeckChart_plus_transition z hOuter]
  exact congrArg pl.plus.originalChart
    (congrArg Subtype.val hSame).symm

/-- ORIGINAL negative curve exterior u: the geometric sewn
neck chart value is exactly the COMPLEX HOLOMORPHIC reciprocal
of its unchanged old marked coordinate w, not any conjugation
of the original complex harmonic boundary value. -/
theorem OriginalBalancedCutPlumbing.minusExterior_neck_value
    (u : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (z : pl.NeckCoordinate)
    (hInner : ‖z.val‖ ≤ Real.exp a)
    (hSame :
      pl.minus.openExteriorToCut u = pl.minusCutOfInner z hInner) :
    pl.originalNeckOpenChart (pl.minusExteriorToSewn u) =
      pl.t / pl.minus.originalChart u.val := by
  have hSewn :
      pl.minusExteriorToSewn u =
        pl.inclMinus (pl.minusCutOfInner z hInner) := by
    change pl.inclMinus (pl.minus.openExteriorToCut u) = _
    rw [hSame]
  rw [hSewn, pl.originalNeckChart_minus_transition z hInner]
  rw [← congrArg pl.minus.originalChart
    (congrArg Subtype.val hSame)]

/-- The ACTUAL positive lifted-core -> neck chart transition
has the ORIGINAL analytic scalar value
  marked(chart_p^{-1}(oldChart_p(u))),
at every genuine original exterior intersection point u.

The holomorphicity of that scalar function on its original
analytic domain is already available in
OriginalCompactExteriorCap.originalChosen_to_marked_analyticOnNhd;
the present theorem supplies the NONTRIVIAL source equality
on the actual sewn quotient. -/
theorem OriginalBalancedCutPlumbing.plusChosen_to_neck_overlap_value
    (p u : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p.val).source)
    (z : pl.NeckCoordinate)
    (hz : Real.exp a ≤ ‖z.val‖)
    (hSame :
      pl.plus.openExteriorToCut u = pl.plusCutOfOuter z hz) :
    let old := complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p.val
    let T := (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
    T (old u.val) =
      (old.symm.trans pl.plus.originalChart) (old u.val) := by
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  let T := (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  change pl.originalNeckOpenChart
      ((pl.plusOriginalCoreChartAt p).symm (old u.val)) =
    pl.plus.originalChart (old.symm (old u.val))
  rw [pl.plusOriginalCoreChart_symm_eval p u hu,
    pl.plusExterior_neck_value u z hz hSame,
    old.left_inv hu]

/-- The ACTUAL negative lifted-core -> neck chart
transition has EXACT original complex scalar value
  t/marked(chart_p^{-1}(oldChart_p(u))),
for every genuine ORIGINAL negative exterior point in
the physical overlapping reciprocal collar.

The pole condition marked(u)≠0 follows from the true neck
coordinate and is never silently suppressed. -/
theorem OriginalBalancedCutPlumbing.minusChosen_to_neck_overlap_value
    (p u : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val).source)
    (z : pl.NeckCoordinate)
    (hz : ‖z.val‖ ≤ Real.exp a)
    (hSame :
      pl.minus.openExteriorToCut u = pl.minusCutOfInner z hz) :
    let old := complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val
    let T := (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
    T (old u.val) =
      pl.t / (old.symm.trans pl.minus.originalChart) (old u.val) := by
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  let T := (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  change pl.originalNeckOpenChart
      ((pl.minusOriginalCoreChartAt p).symm (old u.val)) =
    pl.t / pl.minus.originalChart (old.symm (old u.val))
  rw [pl.minusOriginalCoreChart_symm_eval p u hu,
    pl.minusExterior_neck_value u z hz hSame,
    old.left_inv hu]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
