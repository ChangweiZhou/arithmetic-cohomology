module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFullCoreOppositeAnalyticRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChartRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCoreNodeCover
public import Mathlib.Geometry.Manifold.ChartedSpace

set_option autoImplicit false

/-!
# ONE SOURCE-CONSTRUCTED ℂ² CHARTED SPACE ON THE REAL ORIGINAL EXTENDED t=0 FAMILY

The previous corrected five-source topology includes the old original
noncentral sewn family, the actual central full-curve marked Quot,
the analytic zw=t node Ω, and BOTH entire original t-varying fixed
projective curve exterior products. Its three REAL chart regions are:

  1. ORIGINAL plus fixed exterior × the FULL complex parameter disk;
  2. ORIGINAL minus fixed exterior × the FULL complex parameter disk;
  3. ORIGINAL complex analytic node Ω, with t=zw INCLUDING t=0.

Each original chart region was proved an OPEN EMBEDDING specifically
in the CORRECTED topology, and genuinely chosen analytic relative
OpenPartialHomeomorphs were constructed at their old curve anchors.

The earlier original `extended_three_way_cover` gives a literal
COVER of the same original full point carrier by those THREE regions,
including every point of the old central marked two-curve quotient
and all nonzero physical sewn original surfaces.

This file selects, for every actual extended original sewn point,
a source-containing complex two-dimensional chart from that SAME
three-way geometry. It constructs a Mathlib `ChartedSpace (ℂ×ℂ)`
without an arbitrary atlas hypothesis and classifies all chosen
charts as node, old positive chosen core, or old negative chosen core.

This gives a REAL original global topological charted space on the
corrected family, NOT YET a complex analytic `IsManifold`.
Analytic compatibility of the four mixed original node↔chosen core
transitions must still be proved. Core/core positive and negative
and cross-core cases already have source-level analytic results.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology Manifold

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullChartedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullChartedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance fullChartedTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- The actual original extended-family point outside the
central node chart and outside the original positive
full-disk curve exterior MUST lie in the negative original
full-disk exterior, by the independently proved true
three-way covering of the extended old/central Quot carrier. -/
theorem OriginalFixedTwoCurvePlumbing.extended_minus_of_not_node_not_plus
    (y : P.ExtendedPoints)
    (hn : y ∉ Set.range P.centralLocalIntoExtended)
    (hp : y ∉ Set.range P.extendedPlusCoreIntoTotal) :
    y ∈ Set.range P.extendedMinusCoreIntoTotal := by
  have hCover : y ∈
      Set.range P.extendedPlusCoreIntoTotal ∪
      Set.range P.extendedMinusCoreIntoTotal ∪
        Set.range P.centralLocalIntoExtended := by
    rw [P.extended_three_way_cover]
    trivial
  rcases hCover with (hPlus | hMinus) | hNode
  · exact False.elim (hp hPlus)
  · exact hMinus
  · exact False.elim (hn hNode)

/-- One LITERAL REAL original source-containing local chart
at every actual extended t-family point. Choose the TRUE
analytic zw=t node chart where its physical image contains y,
otherwise the unchanged original positive/negative full-disk
projective-curve chosen chart at an actual original core point. -/
noncomputable def OriginalFixedTwoCurvePlumbing.originalExtendedChartAt_repaired
    (y : P.ExtendedPoints) :
    OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ) := by
  classical
  exact if hn : y ∈ Set.range P.centralLocalIntoExtended then
    P.centralExtendedNodeOpenChart_repaired
  else if hp : y ∈ Set.range P.extendedPlusCoreIntoTotal then
    P.extendedPlusRelativeChartAt_repaired (Classical.choose hp)
  else
    P.extendedMinusRelativeChartAt_repaired
      (Classical.choose (P.extended_minus_of_not_node_not_plus y hn hp))

/-- Each real original extended-family point belongs to the
ACTUAL source of its own selected corrected-topology ℂ² chart,
even when its true smoothing parameter is complex zero. -/
theorem OriginalFixedTwoCurvePlumbing.originalExtendedChartAt_mem_source_repaired
    (y : P.ExtendedPoints) :
    y ∈ (P.originalExtendedChartAt_repaired y).source := by
  classical
  unfold OriginalFixedTwoCurvePlumbing.originalExtendedChartAt_repaired
  split_ifs with hn hp
  · rw [P.centralExtendedNodeOpenChart_repaired_source]
    exact hn
  · have hy :
        P.extendedPlusCoreIntoTotal (Classical.choose hp) = y :=
      Classical.choose_spec hp
    rw [← hy]
    exact P.extendedPlusRelativeChartAt_mem_source_repaired
      (Classical.choose hp)
  · let hm : y ∈ Set.range P.extendedMinusCoreIntoTotal :=
      P.extended_minus_of_not_node_not_plus y hn hp
    have hy :
        P.extendedMinusCoreIntoTotal (Classical.choose hm) = y :=
      Classical.choose_spec hm
    rw [← hy]
    exact P.extendedMinusRelativeChartAt_mem_source_repaired
      (Classical.choose hm)

/-- Actual global TWO-complex-dimensional CHARTED SPACE
on the corrected ORIGINAL unpunctured relative family
point carrier. The atlas consists ONLY of independently
constructed true original marked-node and old projective
chosen-curve coordinate maps, and is SOURCE-COVERING
by a previously proved real original geometric theorem. -/
noncomputable def OriginalFixedTwoCurvePlumbing.originalExtendedChartedSpace_repaired :
    ChartedSpace (ℂ × ℂ) P.ExtendedPoints where
  atlas := Set.range P.originalExtendedChartAt_repaired
  chartAt := P.originalExtendedChartAt_repaired
  mem_chart_source := P.originalExtendedChartAt_mem_source_repaired
  chart_mem_atlas := fun y => Set.mem_range_self y

/-- The entire ORIGINAL full extended relative candidate
chart family, constructed from the true central Ω node
and the unchanged old plus/minus original curve charts. -/
def OriginalFixedTwoCurvePlumbing.originalExtendedRelativeChartFamily_repaired :
    Set (OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ)) :=
  ({P.centralExtendedNodeOpenChart_repaired} ∪
      Set.range P.extendedPlusRelativeChartAt_repaired) ∪
    Set.range P.extendedMinusRelativeChartAt_repaired

/-- EVERY source-selected actual corrected relative chart
belongs to this exact real original projective curve/node
chart family; no external compatibility input is supplied. -/
theorem OriginalFixedTwoCurvePlumbing.originalExtendedChartAt_mem_family_repaired
    (y : P.ExtendedPoints) :
    P.originalExtendedChartAt_repaired y ∈
      P.originalExtendedRelativeChartFamily_repaired := by
  classical
  unfold OriginalFixedTwoCurvePlumbing.originalExtendedChartAt_repaired
    OriginalFixedTwoCurvePlumbing.originalExtendedRelativeChartFamily_repaired
  split_ifs with hn hp
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ⟨Classical.choose hp,rfl⟩)
  · exact Or.inr ⟨Classical.choose
      (P.extended_minus_of_not_node_not_plus y hn hp),rfl⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
