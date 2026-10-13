module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFullCoreSameSideAnalyticRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedMinusCoreOpenEmbedding

set_option autoImplicit false

/-!
# BOTH CROSS-CORE ANALYTIC TRANSITIONS ARE EMPTY IN THE REPAIRED t=0 FAMILY

The actual old plus and minus fixed projective complex curves remain
distinct outside their marked original closed coordinate disks.
Both of their FULL COMPLEX BASE-DISK products now embed OPENLY in
the same corrected five-source total family through t=0.

The independently proved physical cross-component noncollapse says
these full-disk core images are DISJOINT even at the central node:
only the two original marked centers are equated, and both are
outside the unchanged original fixed open exteriors.

The source of any real chosen positive relative chart lies in the
positive full-disk core image; likewise every negative chosen chart
source lies in the negative full-disk core. Thus both cross-component
relative chosen coordinate transitions have EMPTY actual ℂ²
partial-homeomorphism source. Their analytic compatibility is
proved on the empty domain, without inventing a holomorphic
identification of unrelated original curves.

These results are for the CORRECTED FIVE-SOURCE family, not
the historical legacy three-source topology.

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

local instance correctedOppositePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance correctedOppositeMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance correctedOppositeTotalTopology :
    TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores

/-- The source of every relative chosen positive ORIGINAL
core chart lies inside the actual original fixed positive
exterior image, without using any t-dependent chart choices. -/
theorem OriginalFixedTwoCurvePlumbing.plusRelativeChart_source_subset_core_repaired
    (p : P.ExtendedPlusCore) :
    (P.extendedPlusRelativeChartAt_repaired p).source ⊆
      Set.range P.extendedPlusCoreIntoTotal := by
  intro y hy
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨p.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨p.2⟩
  let eOld : OpenPartialHomeomorph
      {u : ComplexRationalPoint P.plus.C σ //
        u ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth p.2.val
  change y ∈
    ((eT.prod (eOld.trans old)).lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired).source at hy
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
  obtain ⟨v,hv,hMap⟩ := hy
  exact ⟨v,hMap⟩

/-- The source of every negative ORIGINAL relative core
chart lies in the genuine negative fixed exterior
image of the SAME sewn total family. -/
theorem OriginalFixedTwoCurvePlumbing.minusRelativeChart_source_subset_core_repaired
    (q : P.ExtendedMinusCore) :
    (P.extendedMinusRelativeChartAt_repaired q).source ⊆
      Set.range P.extendedMinusCoreIntoTotal := by
  intro y hy
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨q.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨q.2⟩
  let eOld : OpenPartialHomeomorph
      {u : ComplexRationalPoint P.minus.C σ //
        u ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth q.2.val
  change y ∈
    ((eT.prod (eOld.trans old)).lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired).source at hy
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
  obtain ⟨v,hv,hMap⟩ := hy
  exact ⟨v,hMap⟩

/-- The transition from ANY fixed positive original
relative chosen core chart to ANY negative relative
original chosen chart has EMPTY source in ℂ×ℂ.
Their geometrically distinct fixed compact exteriors
are not identified by real physical sewing away from seam. -/
theorem OriginalFixedTwoCurvePlumbing.plusMinusRelative_transition_empty_repaired
    (p : P.ExtendedPlusCore) (q : P.ExtendedMinusCore) :
    ((P.extendedPlusRelativeChartAt_repaired p).symm.trans
       (P.extendedMinusRelativeChartAt_repaired q)).source = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have hS : (P.extendedPlusRelativeChartAt_repaired p).symm z ∈
      (P.extendedPlusRelativeChartAt_repaired p).source :=
    (P.extendedPlusRelativeChartAt_repaired p).map_target hz.1
  have hS' : (P.extendedPlusRelativeChartAt_repaired p).symm z ∈
      (P.extendedMinusRelativeChartAt_repaired q).source := hz.2
  exact (Set.disjoint_left.mp P.extendedFullCores_disjoint)
    (P.plusRelativeChart_source_subset_core_repaired p hS)
    (P.minusRelativeChart_source_subset_core_repaired q hS')

/-- The original negative-to-positive relative chosen
chart transition also has no point in its complex source. -/
theorem OriginalFixedTwoCurvePlumbing.minusPlusRelative_transition_empty_repaired
    (q : P.ExtendedMinusCore) (p : P.ExtendedPlusCore) :
    ((P.extendedMinusRelativeChartAt_repaired q).symm.trans
       (P.extendedPlusRelativeChartAt_repaired p)).source = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have hS : (P.extendedMinusRelativeChartAt_repaired q).symm z ∈
      (P.extendedMinusRelativeChartAt_repaired q).source :=
    (P.extendedMinusRelativeChartAt_repaired q).map_target hz.1
  have hS' : (P.extendedMinusRelativeChartAt_repaired q).symm z ∈
      (P.extendedPlusRelativeChartAt_repaired p).source := hz.2
  exact (Set.disjoint_left.mp P.extendedFullCores_disjoint)
    (P.plusRelativeChart_source_subset_core_repaired p hS')
    (P.minusRelativeChart_source_subset_core_repaired q hS)

/-- The whole positive-to-negative relative transition
is complex analytic (vacuously) on its genuinely EMPTY source. -/
theorem OriginalFixedTwoCurvePlumbing.plusMinusRelative_analytic_repaired
    (p : P.ExtendedPlusCore) (q : P.ExtendedMinusCore) :
    let T := (P.extendedPlusRelativeChartAt_repaired p).symm.trans
      (P.extendedMinusRelativeChartAt_repaired q)
    AnalyticOnNhd ℂ T T.source := by
  intro z hz
  rw [P.plusMinusRelative_transition_empty_repaired p q] at hz
  exact (Set.not_mem_empty z hz).elim

/-- The reverse actual cross-core relative transition is
also analytically compatible, since its full source is empty. -/
theorem OriginalFixedTwoCurvePlumbing.minusPlusRelative_analytic_repaired
    (q : P.ExtendedMinusCore) (p : P.ExtendedPlusCore) :
    let T := (P.extendedMinusRelativeChartAt_repaired q).symm.trans
      (P.extendedPlusRelativeChartAt_repaired p)
    AnalyticOnNhd ℂ T T.source := by
  intro z hz
  rw [P.minusPlusRelative_transition_empty_repaired q p] at hz
  exact (Set.not_mem_empty z hz).elim


end ArithCoh.Archimedean.WentworthPlumbingSeam
end
