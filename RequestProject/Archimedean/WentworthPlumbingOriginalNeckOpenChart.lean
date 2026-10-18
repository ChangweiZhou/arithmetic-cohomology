module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckAnalyticOverlap
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false

/-!
# The ACTUAL sewn original-curve neck as an OPEN PARTIAL HOMEOMORPHISM

The original compact two-curve sewn quotient has previously been
proved source-level compact, Hausdorff and noncollapsing under
its precise physical seam relation z_plus*z_minus=t.

The earlier neckPoint : NeckCoordinate -> CutGlued was first
constructed as the literal piecewise ORIGINAL inverse marked
curve chart using the true reciprocal coordinate t/z. Its
continuity and injectivity were proved separately.

The immediately preceding new source now proves it is OPEN
by identifying its image with the quotient of saturated OPEN
original plus/minus cut-curve chart slices. Thus the inverse
coordinate function is automatically continuous on an OPEN
subset of the actual quotient.

This file constructs the resulting ORIGINAL COMPLEX NECK
CHART as a genuine Mathlib OpenPartialHomeomorph
   CutGlued ⇀ ℂ
by composing the inverse of this independently proved
original neck open embedding with the standard open-subtype
inclusion NeckCoordinate -> ℂ.

This object has the ACTUAL sewn topological quotient as its
source space. It is not a standalone abstract annulus chart,
nor does it declare a new charted-space instance and thereby
assume a global atlas. The latter still needs coverage by
the original surviving core charts and all analytic transitions.

SOURCE ONLY — no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance actualOpenNeckChartPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance actualOpenNeckChartMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- The original neck coordinate subtype is NONEMPTY:
an ACTUAL physical inverse-chart seam point exists on the
balanced circle, rather than a free inhabited collar model. -/
theorem OriginalBalancedCutPlumbing.neckCoordinate_nonempty :
    Nonempty pl.NeckCoordinate :=
  ⟨pl.neckAtSeam 0⟩

/-- The ACTUAL coordinate chart on the physically sewn
two-original-curve topological quotient, obtained only AFTER
proving the ORIGINAL neckPoint is a continuous OPEN embedding.

The resulting chart is a Mathlib OpenPartialHomeomorph from
the sewn quotient to the usual complex coordinate plane,
with genuine open source and target guaranteed by the
proved geometric quotient topology and original chart target. -/
noncomputable def OriginalBalancedCutPlumbing.originalNeckOpenChart :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    OpenPartialHomeomorph pl.CutGlued ℂ := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  letI : Nonempty pl.NeckCoordinate := pl.neckCoordinate_nonempty
  let s : TopologicalSpace.Opens ℂ :=
    ⟨pl.neckCoordinateSet, pl.neckCoordinateSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(pl.neckAtSeam 0).val,(pl.neckAtSeam 0).property⟩⟩
  let E : OpenPartialHomeomorph pl.NeckCoordinate pl.CutGlued :=
    pl.neckPoint_isOpenEmbedding.toOpenPartialHomeomorph
      pl.neckPoint
  exact E.symm.trans (s.openPartialHomeomorphSubtypeCoe hs)

/-- The genuine neck chart's source is EXACTLY the open
image of the ORIGINAL neckPoint map on the sewn quotient.
Thus every image point of the physical collar is genuinely
covered by this chart, and no extra source is introduced. -/
theorem OriginalBalancedCutPlumbing.originalNeckOpenChart_source_eq_range :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    pl.originalNeckOpenChart.source =
      Set.range pl.neckPoint := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  letI : Nonempty pl.NeckCoordinate := pl.neckCoordinate_nonempty
  let s : TopologicalSpace.Opens ℂ :=
    ⟨pl.neckCoordinateSet, pl.neckCoordinateSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(pl.neckAtSeam 0).val,(pl.neckAtSeam 0).property⟩⟩
  let E : OpenPartialHomeomorph pl.NeckCoordinate pl.CutGlued :=
    pl.neckPoint_isOpenEmbedding.toOpenPartialHomeomorph
      pl.neckPoint
  change (E.symm.trans
    (s.openPartialHomeomorphSubtypeCoe hs)).source =
      Set.range pl.neckPoint
  rw [OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
    Set.preimage_univ, Set.inter_univ]
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target
    pl.neckPoint pl.neckPoint_isOpenEmbedding

/-- The resulting ACTUAL original Riemann-surface neck chart
has an open source directly in the ORIGINAL cut quotient,
not just a domain open in an auxiliary annulus. -/
theorem OriginalBalancedCutPlumbing.originalNeckOpenChart_source_isOpen :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    IsOpen pl.originalNeckOpenChart.source := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.originalNeckOpenChart.open_source

/-- Its physical complex coordinate target is also open,
as required for a true Riemann-surface coordinate chart. -/
theorem OriginalBalancedCutPlumbing.originalNeckOpenChart_target_isOpen :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    IsOpen pl.originalNeckOpenChart.target := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.originalNeckOpenChart.open_target

/-- The chart's underlying inverse is continuous on its
target by the ACTUAL constructed open partial homeomorphism,
with no independent analytic inverse given as a premise. -/
theorem OriginalBalancedCutPlumbing.originalNeckOpenChart_inverse_continuousOn :
    letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
    ContinuousOn pl.originalNeckOpenChart.symm
      pl.originalNeckOpenChart.target := by
  letI : TopologicalSpace pl.CutGlued := pl.gluedTopology
  exact pl.originalNeckOpenChart.continuousOn_symm

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
