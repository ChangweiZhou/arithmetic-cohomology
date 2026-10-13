module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreNeckCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreCharts
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenChart
public import Mathlib.Geometry.Manifold.ChartedSpace

set_option autoImplicit false

/-!
# GLOBAL TWO-COMPLEX-DIMENSIONAL CHARTED SPACE ON THE ACTUAL ORIGINAL t-FAMILY

The original Wentworth separating-plumbing family over the
PUNCTURED complex parameter disk has a JOINT total topology
constructed from one fixed pair of original compact projective
complex curves and the ACTUAL physical seam relation z_+z_-=t.

The previous sources established three REAL open embeddings
into that SAME total topology, all without assuming a
holomorphic family:
  1. parameter×unchanged original plus fixed exterior;
  2. parameter×unchanged original minus fixed exterior;
  3. the literal (t,z) joint reciprocal holomorphic neck.

The previous lemma proves these actual open regions COVER
EVERY total sewn family point, including all annuli between
the moving physical cut radius sqrt(||t||) and the INITIAL
fixed chart cutoff.

We also constructed ACTUAL Mathlib OpenPartialHomeomorphs
to ℂ×ℂ for each:
  - old original positive chosen holomorphic chart at a
    genuine positive exterior point, product with unchanged t;
  - the corresponding original negative chosen chart;
  - the true t-dependent reciprocal neck chart, whose
    coordinate is exactly (t,z).

This file chooses one real source-containing chart at
EVERY point of the ACTUAL sewn total point carrier and
constructs a Mathlib `ChartedSpace (ℂ×ℂ) TotalPoints`
from this proven open three-way original cover.

No arbitrary abstract family charts, extra compact curves
or preassigned analytic atlas data enter this construction.

**CRITICAL certification distinction:** a covering
ChartedSpace ℂ² is NOT YET a holomorphic total-space
IsManifold. Pairwise HOLomorphic compatibility of the
real chosen original-core relative charts and true joint
neck must still be proved; so must the central nodal t=0
fibre. The continuous properness statement over t!=0
is separately source-proved.

SOURCE ONLY: uncompiled proof candidates, no Lean/lake
compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance jointAtlasPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointAtlasMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance jointAtlasSewnTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- If an actual sewn total point is neither a genuine
joint reciprocal-neck image nor an unchanged original
positive fixed-core image, the proved ORIGINAL geometric
three-way cover forces it into the fixed NEGATIVE
original exterior core of the SAME total family. -/
theorem OriginalFixedTwoCurvePlumbing.jointMinusCore_of_not_neck_not_plus
    (y : P.TotalPoints)
    (hn : y ∉ Set.range P.jointNeckPoint)
    (hp : y ∉ Set.range P.fixedPlusCoreIntoTotal) :
    y ∈ Set.range P.fixedMinusCoreIntoTotal := by
  have hCover :
      y ∈ Set.range P.fixedPlusCoreIntoTotal ∪
        Set.range P.fixedMinusCoreIntoTotal ∪
          Set.range P.jointNeckPoint := by
    rw [P.true_joint_core_neck_cover]
    trivial
  rcases hCover with (hPlus|hMinus)|hNeck
  · exact False.elim (hp hPlus)
  · exact hMinus
  · exact False.elim (hn hNeck)

/-- ONE genuinely original two-complex-dimensional local
chart at every point of the ACTUAL total-family quotient:
the true joint neck chart on its open image, otherwise
the unchanged chosen plus original-core chart on the
fixed positive exterior, otherwise the corresponding
chosen minus original-core chart on the fixed negative
exterior.

The choice is a local chart selector on already PROVED
open-cover regions, NOT an independent abstract global
holomorphic atlas assumption. -/
noncomputable def OriginalFixedTwoCurvePlumbing.originalTotalChartAt
    (y : P.TotalPoints) :
    OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ) := by
  classical
  exact if hn : y ∈ Set.range P.jointNeckPoint then
    P.jointNeckOpenChartAt (Classical.choose hn)
  else if hp : y ∈ Set.range P.fixedPlusCoreIntoTotal then
    P.fixedPlusRelativeChartAt (Classical.choose hp)
  else
    P.fixedMinusRelativeChartAt
      (Classical.choose
        (P.jointMinusCore_of_not_neck_not_plus y hn hp))

/-- EVERY real original sewn family point lies in the
source of its SELECTED actual two-complex-dimensional
original-curve/reciprocal-neck chart. This is derived
from the real three-way cover and the independent
chosen-original-curve and neck chart source lemmas,
not added as a field in the original plumbing input. -/
theorem OriginalFixedTwoCurvePlumbing.originalTotalChartAt_mem_source
    (y : P.TotalPoints) :
    y ∈ (P.originalTotalChartAt y).source := by
  classical
  unfold OriginalFixedTwoCurvePlumbing.originalTotalChartAt
  split_ifs with hn hp
  · rw [P.jointNeckOpenChartAt_source]
    exact hn
  · have hx :
        P.fixedPlusCoreIntoTotal (Classical.choose hp) = y :=
      Classical.choose_spec hp
    rw [← hx]
    exact P.fixedPlusRelativeChartAt_mem_source
      (Classical.choose hp)
  · let hm : y ∈ Set.range P.fixedMinusCoreIntoTotal :=
      P.jointMinusCore_of_not_neck_not_plus y hn hp
    have hx :
        P.fixedMinusCoreIntoTotal (Classical.choose hm) = y :=
      Classical.choose_spec hm
    rw [← hx]
    exact P.fixedMinusRelativeChartAt_mem_source
      (Classical.choose hm)

/-- A GLOBAL topological `ChartedSpace (ℂ×ℂ)` on the
ACTUAL original parameter-dependent sewn family.
The atlas includes ONLY already constructed original
chosen positive/negative relative core charts and the
literal joint t/z neck chart; its coverage is proved.

This is a SOURCE-ONLY prerequisite, NOT a global complex
IsManifold nor a proper holomorphic t-morphism. -/
noncomputable def OriginalFixedTwoCurvePlumbing.originalTotalChartedSpace :
    ChartedSpace (ℂ × ℂ) P.TotalPoints where
  atlas := Set.range P.originalTotalChartAt
  chartAt := P.originalTotalChartAt
  mem_chart_source := P.originalTotalChartAt_mem_source
  chart_mem_atlas := fun y => Set.mem_range_self y

/-- The complete original two-variable source chart
family is exactly the union of the true joint neck and
unchanged two ORIGINAL chosen-core relative charts.
This explicit family will be used, rather than an
arbitrary analytic structure, to check relative
holomorphic atlas compatibility in the next round. -/
def OriginalFixedTwoCurvePlumbing.originalRelativeChartFamily :
    Set (OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ)) :=
  (Set.range P.jointNeckOpenChartAt ∪
     Set.range P.fixedPlusRelativeChartAt) ∪
       Set.range P.fixedMinusRelativeChartAt

/-- Every selected chart in the GLOBAL original total
ChartedSpace comes from one of the REAL three original
relative geometry chart families, so pairwise analytic
compatibility reduces to exactly nine ordered cases. -/
theorem OriginalFixedTwoCurvePlumbing.originalTotalChartAt_mem_family
    (y : P.TotalPoints) :
    P.originalTotalChartAt y ∈
      P.originalRelativeChartFamily := by
  classical
  unfold OriginalFixedTwoCurvePlumbing.originalTotalChartAt
    OriginalFixedTwoCurvePlumbing.originalRelativeChartFamily
  split_ifs with hn hp
  · exact Or.inl (Or.inl ⟨Classical.choose hn,rfl⟩)
  · exact Or.inl (Or.inr ⟨Classical.choose hp,rfl⟩)
  · exact Or.inr
      ⟨Classical.choose
        (P.jointMinusCore_of_not_neck_not_plus y hn hp),rfl⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
