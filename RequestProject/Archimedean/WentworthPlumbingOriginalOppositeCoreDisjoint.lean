module

public import RequestProject.Archimedean.WentworthPlumbingOriginalMinusNeckInverseAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalOpenCoreNeckCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalLiftedCoreCharts

set_option autoImplicit false

/-!
# NO spurious analytic overlap between the two ORIGINAL exterior open cores

The original separating plumbing is not a general gluing of
two entire original compact curves with large overlap.
The positive/negative closed CUT surfaces intersect only
along their genuine physical balanced seam z_plus z_minus=t.
After removing that seam, the surviving original complex
curve EXTERIOR OPEN CORES are disjoint in the genuine sewn
quotient.

This source proves the corresponding essential complex atlas
fact rather than assuming it:
  - the global positive and negative original open cores
    have EMPTY intersection;
  - every lifted original positive chosen chart is supported
    inside the positive core;
  - every lifted original negative chosen chart is supported
    inside the negative core;
  - consequently the actual positive-to-negative chosen-chart
    OpenPartialHomeomorph transition has EMPTY SOURCE;
  - its reverse has EMPTY SOURCE as well;
  - both transitions are analytically compatible vacuously.

This is the last chart-type pair needed for the real
original sewn atlas after same-core, neck-core and
neck-neck compatibility. There is no invented analyticity
assumption or detached model surface.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a : ℝ}
  (pl : OriginalBalancedCutPlumbing σ a)

local instance disjointOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance disjointOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance disjointOriginalSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The original positive and negative exterior OPEN CORES
are DISJOINT in the actual sewn quotient. Every quotient
point comes from one of the original cut surfaces, and
membership in both core complements would deny both. -/
theorem OriginalBalancedCutPlumbing.plusCore_disjoint_minusCore :
    Disjoint pl.plusCore pl.minusCore := by
  apply Set.disjoint_left.mpr
  intro y hp hm
  have hCover : y ∈
      Set.range pl.inclPlus ∪ Set.range pl.inclMinus := by
    rw [pl.originalCuts_cover]
    trivial
  rcases hCover with hPlus | hMinus
  · exact hm hPlus
  · exact hp hMinus

/-- The ACTUAL sewn image of a previously constructed
positive chosen ORIGINAL core chart's source is contained
in the real global open positive exterior core. -/
theorem OriginalBalancedCutPlumbing.plusOriginalCoreChart_source_subset_core
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    (pl.plusOriginalCoreChartAt p).source ⊆ pl.plusCore := by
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
  intro y hy
  change y ∈
    ((e.trans old).lift_openEmbedding
      pl.plusExterior_isOpenEmbedding).source at hy
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
  obtain ⟨u,hu,huY⟩ := hy
  rw [← huY]
  exact pl.plusExterior_image_mem_plusCore u

/-- The corresponding original NEGATIVE chosen chart's
whole source stays inside the genuine negative exterior
open core and cannot reach a positive-core chart source. -/
theorem OriginalBalancedCutPlumbing.minusOriginalCoreChart_source_subset_core
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    (pl.minusOriginalCoreChartAt q).source ⊆ pl.minusCore := by
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨q⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth q.val
  intro y hy
  change y ∈
    ((e.trans old).lift_openEmbedding
      pl.minusExterior_isOpenEmbedding).source at hy
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
  obtain ⟨u,hu,huY⟩ := hy
  rw [← huY]
  have hRange :
      pl.minusExteriorToSewn u ∈ Set.range pl.minusExteriorToSewn :=
    Set.mem_range_self u
  rw [pl.minusExterior_range_eq_minusCore] at hRange
  exact hRange

/-- There is NO direct holomorphic atlas overlap between
a chosen positive-original open exterior chart and a chosen
negative-original open exterior chart. Their actual partial
homeomorphism transition source is the EMPTY complex set. -/
theorem OriginalBalancedCutPlumbing.plusMinusCore_transition_source_empty
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    ((pl.plusOriginalCoreChartAt p).symm.trans
      (pl.minusOriginalCoreChartAt q)).source = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have hzPlus : z ∈ (pl.plusOriginalCoreChartAt p).target :=
    hz.1
  have hSewnPlus :
      (pl.plusOriginalCoreChartAt p).symm z ∈
        (pl.plusOriginalCoreChartAt p).source :=
    (pl.plusOriginalCoreChartAt p).map_target hzPlus
  have hSewnMinus :
      (pl.plusOriginalCoreChartAt p).symm z ∈
        (pl.minusOriginalCoreChartAt q).source :=
    hz.2
  exact (Set.disjoint_left.mp pl.plusCore_disjoint_minusCore)
    (pl.plusOriginalCoreChart_source_subset_core p hSewnPlus)
    (pl.minusOriginalCoreChart_source_subset_core q hSewnMinus)

/-- The reverse source is also empty because the actual
positive/negative original exterior cores have no common
point in the original geometrically sewn quotient. -/
theorem OriginalBalancedCutPlumbing.minusPlusCore_transition_source_empty
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    ((pl.minusOriginalCoreChartAt q).symm.trans
      (pl.plusOriginalCoreChartAt p)).source = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have hzMinus : z ∈ (pl.minusOriginalCoreChartAt q).target :=
    hz.1
  have hSewnMinus :
      (pl.minusOriginalCoreChartAt q).symm z ∈
        (pl.minusOriginalCoreChartAt q).source :=
    (pl.minusOriginalCoreChartAt q).map_target hzMinus
  have hSewnPlus :
      (pl.minusOriginalCoreChartAt q).symm z ∈
        (pl.plusOriginalCoreChartAt p).source :=
    hz.2
  exact (Set.disjoint_left.mp pl.plusCore_disjoint_minusCore)
    (pl.plusOriginalCoreChart_source_subset_core p hSewnPlus)
    (pl.minusOriginalCoreChart_source_subset_core q hSewnMinus)

/-- Positive-to-negative compact original-curve chart
compatibility is an ACTUAL vacuous analytic condition,
since its complete source has just been proved EMPTY. -/
theorem OriginalBalancedCutPlumbing.plusMinusCore_transition_analyticOnNhd
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    let T := (pl.plusOriginalCoreChartAt p).symm.trans
      (pl.minusOriginalCoreChartAt q)
    AnalyticOnNhd ℂ T T.source := by
  intro z hz
  have hEmpty := pl.plusMinusCore_transition_source_empty p q
  rw [hEmpty] at hz
  exact (Set.not_mem_empty z hz).elim

/-- Negative-to-positive compact original-curve chart
compatibility is also analytic, exactly because its source
is EMPTY, not because the two original curves have an
independent globally holomorphic coordinate identification. -/
theorem OriginalBalancedCutPlumbing.minusPlusCore_transition_analyticOnNhd
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    let T := (pl.minusOriginalCoreChartAt q).symm.trans
      (pl.plusOriginalCoreChartAt p)
    AnalyticOnNhd ℂ T T.source := by
  intro z hz
  have hEmpty := pl.minusPlusCore_transition_source_empty q p
  rw [hEmpty] at hz
  exact (Set.not_mem_empty z hz).elim

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
