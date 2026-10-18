module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldFamilyOpenEmbeddingRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointGlobalIsManifold
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# REVALIDATE THE ENTIRE OLD ORIGINAL NONCENTRAL ATLAS IN THE REPAIRED TOPOLOGY

The original separating plumbing construction already
established a SOURCE-CANDIDATE globally covering
`ChartedSpace (ℂ×ℂ)` on the old noncentral sewn family,
using the same two compact projective curves and
their unchanged chosen charts plus the physical
joint reciprocal neck. Its nine ordered real
chart-transition classes were proved jointly complex
analytic by actual old curve-point witnesses.

The CORRECTED five-source `oldIntoExtended_isOpenEmbedding_repaired`
shows the SAME old noncentral family is a TRUE open
subspace of the ONE unpunctured central smoothing
total topology. Therefore ALL old chosen global
chart transitions can be REUSED by Mathlib's literal
`OpenPartialHomeomorph.lift_openEmbedding`; no old
complex structure needs to be reconstructed.

At each actual old sewn family point y, define the
relative chart on the full extended original family:
   extendedOldChartAt(y) =
       lift_openEmbedding(originalTotalChartAt(y)).
Its source contains the SAME original point included
into the extended family and is a genuine open set.

For ANY two such lifted charts, the coordinate
transition is IDENTICAL to the earlier original
noncentral holomorphic chart transition, including
its complete open source. This is an exact
`lift_openEmbedding_trans` equality, not just
a germ or hypothesized compatibility condition.

All old-to-old analytic compatibility therefore
persists across the newly adjoined original central
node. The only missing atlas cases now involve the
NEW node-local zw=t chart and the unchanged original
fixed-core maps over the full disk.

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

local instance oldLiftedTotalTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance oldLiftedExtendedTopology :
    TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores

/-- Actual OLD original global sewn relative chart,
lifted into the extended unpunctured family through
the proved OPEN original noncentral inclusion.
The coordinates are the SAME original (t,u) pairs. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedOldChartAt_repaired
    (y : P.TotalPoints) :
    OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ) :=
  (P.originalTotalChartAt y).lift_openEmbedding
    P.oldIntoExtended_isOpenEmbedding_repaired

/-- Every point of the OLD noncentral family remains
in the true open source of its unchanged chosen
chart after it is included in the unpunctured
extended original total family. -/
theorem OriginalFixedTwoCurvePlumbing.extendedOldChartAt_repaired_mem_source
    (y : P.TotalPoints) :
    P.oldIntoExtended y ∈
      (P.extendedOldChartAt_repaired y).source := by
  change P.oldIntoExtended y ∈
    ((P.originalTotalChartAt y).lift_openEmbedding
      P.oldIntoExtended_isOpenEmbedding_repaired).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨y,P.originalTotalChartAt_mem_source y,rfl⟩

/-- The relative old source family is literally an
OPEN region in the new t=0-extended total topology,
not a disconnected summand or merely an image set. -/
theorem OriginalFixedTwoCurvePlumbing.oldNoncentral_image_isOpen_repaired :
    IsOpen (Set.range P.oldIntoExtended) :=
  P.oldIntoExtended_isOpenEmbedding_repaired.isOpen_range

/-- Any TWO actual old source-selected sewn total charts
have the SAME exact coordinate transition after
being lifted to the enlarged original family.
Their transition is jointly complex analytic on
its ENTIRE source by the earlier noncentral
source-level `originalRelativeChartFamily_analytic`.

No t=0 inverse function or arbitrary holomorphic
compatibility is assumed; this is a literal
original open-embedding transport identity. -/
theorem OriginalFixedTwoCurvePlumbing.extendedOldCharts_analytic_repaired
    (p q : P.TotalPoints) :
    let T := (P.extendedOldChartAt_repaired p).symm.trans
      (P.extendedOldChartAt_repaired q)
    AnalyticOnNhd ℂ T T.source := by
  let E : OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ) :=
    P.originalTotalChartAt p
  let F : OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ) :=
    P.originalTotalChartAt q
  have hE := P.originalTotalChartAt_mem_family p
  have hF := P.originalTotalChartAt_mem_family q
  have hOriginal :
      AnalyticOnNhd ℂ (E.symm.trans F)
        (E.symm.trans F).source :=
    P.originalRelativeChartFamily_analytic E F hE hF
  change AnalyticOnNhd ℂ
    (((E.lift_openEmbedding
      P.oldIntoExtended_isOpenEmbedding_repaired).symm.trans
      (F.lift_openEmbedding
        P.oldIntoExtended_isOpenEmbedding_repaired)))
    (((E.lift_openEmbedding
      P.oldIntoExtended_isOpenEmbedding_repaired).symm.trans
      (F.lift_openEmbedding
        P.oldIntoExtended_isOpenEmbedding_repaired))).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
  exact hOriginal

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
