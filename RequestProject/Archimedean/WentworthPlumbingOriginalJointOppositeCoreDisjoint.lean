module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreSaturation
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointGlobalChartedSpace

set_option autoImplicit false

/-!
# True original positive/negative FIXED relative core charts have NO overlap

The previous original relative family source constructed
genuine OPEN two-complex-dimensional chosen core charts
on each fixed original compact curve, and inherited their
same-side analytic transitions from the previously proved
ORIGINAL complex-fibre analytic atlas.

The two original exterior cores must NOT be identified
away from the physical moving boundary. In fact, the
fixed original exterior outside the initial disk of radius
R0 is disjoint from every physical seam of radius
r(t)<R0 on BOTH original components.

The source-level `fixedPlusCoreRaw_unique` theorem shows
that the actual total sewn quotient class of a fixed
positive original exterior point has EXACTLY one real
pre-sewing representative, which is positive. Therefore
it cannot equal any fixed negative original exterior
class. This gives disjoint OPEN images of the two
fixed-core relative family embeddings.

Every lifted positive relative chosen chart's ENTIRE
source is inside the positive fixed-core open image,
and every negative relative chosen chart's ENTIRE
source lies inside the negative fixed-core image.
Thus the two cross-component transitions have literally
EMPTY complex source, both orientations.

Their full analyticity is therefore proved VACUOUSLY
on the empty source; no false comparison between the
unrelated two original compact complex curves is made.

The genuine mixed ORIGINAL-core/JOINT-neck transitions
are still the remaining two-variable analytic theorem.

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

local instance jointOppositePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointOppositeMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance jointOppositeTotalTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- The actual fixed positive ORIGINAL exterior product
and negative ORIGINAL exterior product have DISJOINT
images in the SAME original t-varying total sewn family.
This is a consequence of the TRUE physical seam relation
and singleton original exterior equivalence classes. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusMinusCore_disjoint :
    Disjoint (Set.range P.fixedPlusCoreIntoTotal)
      (Set.range P.fixedMinusCoreIntoTotal) := by
  apply Set.disjoint_left.mpr
  intro y ⟨x,hx⟩ ⟨z,hz⟩
  have heq :
      P.fixedPlusCoreIntoTotal x =
        P.fixedMinusCoreIntoTotal z :=
    hx.trans hz.symm
  have hRaw :
      P.fixedPlusCoreRaw x = P.fixedMinusCoreRaw z :=
    P.fixedPlusCoreRaw_unique x
      (P.fixedMinusCoreRaw z) heq
  have hSum :
      (Sum.inl x.2.val :
        ComplexRationalPoint P.plus.C σ ⊕
          ComplexRationalPoint P.minus.C σ) =
      Sum.inr z.2.val :=
    congrArg
      (fun q : P.FixedAmbient => q.2)
      (congrArg P.totalRawFixedCoordinates hRaw)
  exact Sum.inl_ne_inr hSum

/-- The source of every relative chosen positive ORIGINAL
core chart lies inside the actual original fixed positive
exterior image, without using any t-dependent chart choices. -/
theorem OriginalFixedTwoCurvePlumbing.plusRelativeChart_source_subset_core
    (p : P.FixedPlusCore) :
    (P.fixedPlusRelativeChartAt p).source ⊆
      Set.range P.fixedPlusCoreIntoTotal := by
  intro y hy
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t},P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨p.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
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
      P.fixedPlusCoreIntoTotal_isOpenEmbedding).source at hy
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
  obtain ⟨v,hv,hMap⟩ := hy
  exact ⟨v,hMap⟩

/-- The source of every negative ORIGINAL relative core
chart lies in the genuine negative fixed exterior
image of the SAME sewn total family. -/
theorem OriginalFixedTwoCurvePlumbing.minusRelativeChart_source_subset_core
    (q : P.FixedMinusCore) :
    (P.fixedMinusRelativeChartAt q).source ⊆
      Set.range P.fixedMinusCoreIntoTotal := by
  intro y hy
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t},P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨q.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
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
      P.fixedMinusCoreIntoTotal_isOpenEmbedding).source at hy
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
  obtain ⟨v,hv,hMap⟩ := hy
  exact ⟨v,hMap⟩

/-- The transition from ANY fixed positive original
relative chosen core chart to ANY negative relative
original chosen chart has EMPTY source in ℂ×ℂ.
Their geometrically distinct fixed compact exteriors
are not identified by real physical sewing away from seam. -/
theorem OriginalFixedTwoCurvePlumbing.plusMinusRelative_transition_empty
    (p : P.FixedPlusCore) (q : P.FixedMinusCore) :
    ((P.fixedPlusRelativeChartAt p).symm.trans
       (P.fixedMinusRelativeChartAt q)).source = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have hS : (P.fixedPlusRelativeChartAt p).symm z ∈
      (P.fixedPlusRelativeChartAt p).source :=
    (P.fixedPlusRelativeChartAt p).map_target hz.1
  have hS' : (P.fixedPlusRelativeChartAt p).symm z ∈
      (P.fixedMinusRelativeChartAt q).source := hz.2
  exact (Set.disjoint_left.mp P.fixedPlusMinusCore_disjoint)
    (P.plusRelativeChart_source_subset_core p hS)
    (P.minusRelativeChart_source_subset_core q hS')

/-- The original negative-to-positive relative chosen
chart transition also has no point in its complex source. -/
theorem OriginalFixedTwoCurvePlumbing.minusPlusRelative_transition_empty
    (q : P.FixedMinusCore) (p : P.FixedPlusCore) :
    ((P.fixedMinusRelativeChartAt q).symm.trans
       (P.fixedPlusRelativeChartAt p)).source = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  have hS : (P.fixedMinusRelativeChartAt q).symm z ∈
      (P.fixedMinusRelativeChartAt q).source :=
    (P.fixedMinusRelativeChartAt q).map_target hz.1
  have hS' : (P.fixedMinusRelativeChartAt q).symm z ∈
      (P.fixedPlusRelativeChartAt p).source := hz.2
  exact (Set.disjoint_left.mp P.fixedPlusMinusCore_disjoint)
    (P.plusRelativeChart_source_subset_core p hS')
    (P.minusRelativeChart_source_subset_core q hS)

/-- The whole positive-to-negative relative transition
is complex analytic (vacuously) on its genuinely EMPTY source. -/
theorem OriginalFixedTwoCurvePlumbing.plusMinusRelative_analytic
    (p : P.FixedPlusCore) (q : P.FixedMinusCore) :
    let T := (P.fixedPlusRelativeChartAt p).symm.trans
      (P.fixedMinusRelativeChartAt q)
    AnalyticOnNhd ℂ T T.source := by
  intro z hz
  rw [P.plusMinusRelative_transition_empty p q] at hz
  exact (Set.not_mem_empty z hz).elim

/-- The reverse actual cross-core relative transition is
also analytically compatible, since its full source is empty. -/
theorem OriginalFixedTwoCurvePlumbing.minusPlusRelative_analytic
    (q : P.FixedMinusCore) (p : P.FixedPlusCore) :
    let T := (P.fixedMinusRelativeChartAt q).symm.trans
      (P.fixedPlusRelativeChartAt p)
    AnalyticOnNhd ℂ T T.source := by
  intro z hz
  rw [P.minusPlusRelative_transition_empty q p] at hz
  exact (Set.not_mem_empty z hz).elim

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
