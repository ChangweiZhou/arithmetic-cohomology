module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalLiftedCoreCharts
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# Literal value/inverse laws of the two ORIGINAL core charts after physical sewing

The analytic holomorphic transition of the original chosen
curve charts was already proved in the existing arithmetic
cohomology project and has now been transported along the
ACTUAL open positive/negative exterior inclusions.

The next mathematical obstacle is pointwise identification
of the lifted sewn charts with their unchanged source curve
charts. The present module proves these evaluations DIRECTLY
from the original open-partial-homeomorphism restriction
and lift_openEmbedding_apply. At any original exterior point
u in the source of a chosen original chart p,

  (sewnCoreChart_p)(originalExteriorToSewn(u))
             = (originalChosenChart_p)(u),

and its inverse sends the SAME original chosen coordinate
back to the SAME original exterior sewn point. Both directions
are proved separately for the independently original positive
and negative compact complex curves.

This prevents a spurious atlas argument where the chosen
charts are only abstractly isomorphic, but their actual
coordinate functions on the sewn quotient are never shown
to equal the original ones. These exact equations are the
bridge needed for the mixed original-core ↔ neck analytic
transition in the next source module.

SOURCE ONLY. No Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a : ℝ}
  (pl : OriginalBalancedCutPlumbing σ a)

local instance originalLiftedEvalPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance originalLiftedEvalMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance originalLiftedEvalQuotientTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- ORIGINAL positive chosen chart, evaluated after genuine
sewing, has exactly the SAME value it had on the unchanged
projective complex-fibre point. Not merely an equality
of chart transition germs or arbitrary representatives. -/
theorem OriginalBalancedCutPlumbing.plusOriginalCoreChart_eval
    (p u : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p.val).source) :
    pl.plusOriginalCoreChartAt p (pl.plusExteriorToSewn u) =
      complexFibreGlobalChartAt
        pl.plus.C σ pl.plus.hSmooth p.val u.val := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.plus.C σ) :=
    ⟨pl.plus.originalExteriorOpen,
      pl.plus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  change ((e.trans old).lift_openEmbedding
      pl.plusExterior_isOpenEmbedding)
      (pl.plusExteriorToSewn u) = old u.val
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rw [OpenPartialHomeomorph.trans_apply]
  rfl

/-- The original positive exterior point is INSIDE the
source of the lifted sewn original chart whenever it
belongs to the corresponding ORIGINAL chosen chart source.
This gives the correct hypothesis for the inverse law. -/
theorem OriginalBalancedCutPlumbing.plusOriginalCoreChart_mem_source
    (p u : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p.val).source) :
    pl.plusExteriorToSewn u ∈
      (pl.plusOriginalCoreChartAt p).source := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.plus.C σ) :=
    ⟨pl.plus.originalExteriorOpen,
      pl.plus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  have hE : u ∈ e.source := by
    simp [e]
  have hTrans : u ∈ (e.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hE, by simpa only
      [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hu⟩
  change pl.plusExteriorToSewn u ∈
    ((e.trans old).lift_openEmbedding
      pl.plusExterior_isOpenEmbedding).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨u,hTrans,rfl⟩

/-- The inverse of the actual positive sewn chosen core chart
takes the old chosen coordinate BACK to precisely its old
original projective-curve exterior point in the sewn quotient. -/
theorem OriginalBalancedCutPlumbing.plusOriginalCoreChart_symm_eval
    (p u : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p.val).source) :
    (pl.plusOriginalCoreChartAt p).symm
      (complexFibreGlobalChartAt
        pl.plus.C σ pl.plus.hSmooth p.val u.val) =
      pl.plusExteriorToSewn u := by
  rw [← pl.plusOriginalCoreChart_eval p u hu]
  exact (pl.plusOriginalCoreChartAt p).left_inv
    (pl.plusOriginalCoreChart_mem_source p u hu)

/-- The independently ORIGINAL negative chosen chart also
evaluates to the SAME original chosen coordinate after
lifting into the physical sewn compact-curve quotient. -/
theorem OriginalBalancedCutPlumbing.minusOriginalCoreChart_eval
    (p u : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val).source) :
    pl.minusOriginalCoreChartAt p (pl.minusExteriorToSewn u) =
      complexFibreGlobalChartAt
        pl.minus.C σ pl.minus.hSmooth p.val u.val := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  change ((e.trans old).lift_openEmbedding
      pl.minusExterior_isOpenEmbedding)
      (pl.minusExteriorToSewn u) = old u.val
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rw [OpenPartialHomeomorph.trans_apply]
  rfl

/-- The original negative exterior point's actual sewn
image lies in the source of its unchanged lifted original
chosen chart whenever it lies in the OLD source. -/
theorem OriginalBalancedCutPlumbing.minusOriginalCoreChart_mem_source
    (p u : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val).source) :
    pl.minusExteriorToSewn u ∈
      (pl.minusOriginalCoreChartAt p).source := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  have hE : u ∈ e.source := by simp [e]
  have hTrans : u ∈ (e.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hE, by simpa only
      [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hu⟩
  change pl.minusExteriorToSewn u ∈
    ((e.trans old).lift_openEmbedding
      pl.minusExterior_isOpenEmbedding).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨u,hTrans,rfl⟩

/-- The negative sewn chart inverse also returns the SAME
original compact negative curve point. This law is required
to identify the true negative-core-to-neck transition with
its holomorphic reciprocal coordinate t/w. -/
theorem OriginalBalancedCutPlumbing.minusOriginalCoreChart_symm_eval
    (p u : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (hu : u.val ∈ (complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val).source) :
    (pl.minusOriginalCoreChartAt p).symm
      (complexFibreGlobalChartAt
        pl.minus.C σ pl.minus.hSmooth p.val u.val) =
      pl.minusExteriorToSewn u := by
  rw [← pl.minusOriginalCoreChart_eval p u hu]
  exact (pl.minusOriginalCoreChartAt p).left_inv
    (pl.minusOriginalCoreChart_mem_source p u hu)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
