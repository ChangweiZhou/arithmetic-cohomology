module

public import RequestProject.Archimedean.WentworthPlumbingOriginalLiftedCoreCharts
public import RequestProject.Archimedean.WentworthPlumbingOriginalOpenCoreNeckCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenChart
public import Mathlib.Geometry.Manifold.ChartedSpace

set_option autoImplicit false

/-!
# A GLOBAL CHARTED SPACE on the ACTUAL sewn original two-curve compact quotient

Earlier original-geometry source producers have now constructed:
(1) the ACTUAL compact Hausdorff sewn cut point carrier from
    the two ORIGINAL projective smooth arithmetic-curve fibres;
(2) its physical seam equivalence z_plus*z_minus=t and
    a true original reciprocal two-sided neck OPEN chart;
(3) each original surviving exterior as an OPEN EMBEDDING
    into the very same quotient, rather than a closed cut map;
(4) the existing ORIGINAL compact complex-fibre chosen charts
    lifted along the corresponding genuine open core embeddings;
(5) a proved OPEN three-way cover by the ORIGINAL plus core,
    ORIGINAL minus core, and the original two-sided neck image.

This module assembles a global Mathlib `ChartedSpace ℂ`
structure on the unchanged ORIGINAL cut-and-sewn quotient
using ONLY those previously constructed genuine open charts.

At every sewn point y, choose:
- the original physical neck chart if y lies in its open range;
- otherwise an existing original positive compact-curve
  chosen chart at the uniquely mapped core point when y is
  in the positive exterior;
- otherwise the analogous original negative compact-curve
  chosen chart (the proved three-way open cover makes this
  case exhaustive).

We prove y belongs to the source of its selected ORIGINAL
chart; hence the selected charts genuinely cover the ACTUAL
compact Hausdorff quotient, with no supplied global atlas.

IMPORTANT: ChartedSpace is NOT an IsManifold assertion.
The remaining analytic compatibility gate is to prove
ALL original-plus/original-minus/neck chart transition maps
are holomorphic on their actual overlaps, including overlaps
between different original chosen core charts, and then
construct the joint total-space analytic structure in t.
The source-level original complex-fibre transition analyticity
and the explicit physical reciprocal t/z are available
prerequisites, but the global glued IsManifold statement
is not claimed in this file.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance sewnChartedPlusPointTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance sewnChartedMinusPointTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance sewnChartedQuotientTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- At a point of the ACTUAL sewn original positive open core,
select the ALREADY CONSTRUCTED lifted original curve chosen chart
whose original exterior-open point maps to that exact quotient
point, using the proved original positive-core SURJECTIVITY. -/
noncomputable def OriginalBalancedCutPlumbing.plusCoreChartAt
    (y : pl.CutGlued) (hy : y ∈ pl.plusCore) :
    OpenPartialHomeomorph pl.CutGlued ℂ := by
  classical
  let h : y ∈ Set.range pl.plusExteriorToSewn :=
    pl.plusCore_mem_image y hy
  let p := Classical.choose h
  exact pl.plusOriginalCoreChartAt p

/-- At every original positive core point y, the lifted
unchanged original complex-fibre chart selected there
contains y in its genuine sewn quotient chart source. -/
theorem OriginalBalancedCutPlumbing.plusCoreChartAt_mem_source
    (y : pl.CutGlued) (hy : y ∈ pl.plusCore) :
    y ∈ (pl.plusCoreChartAt y hy).source := by
  classical
  let h : y ∈ Set.range pl.plusExteriorToSewn :=
    pl.plusCore_mem_image y hy
  let p := Classical.choose h
  have hp : pl.plusExteriorToSewn p = y :=
    Classical.choose_spec h
  change y ∈ (pl.plusOriginalCoreChartAt p).source
  rw [← hp]
  exact pl.plusOriginalCoreChartAt_mem_source p

/-- The corresponding ORIGINAL negative core's chosen chart,
selected from its actual original negative compact curve. -/
noncomputable def OriginalBalancedCutPlumbing.minusCoreChartAt
    (y : pl.CutGlued) (hy : y ∈ pl.minusCore) :
    OpenPartialHomeomorph pl.CutGlued ℂ := by
  classical
  let h : y ∈ Set.range pl.minusExteriorToSewn := by
    rw [pl.minusExterior_range_eq_minusCore]
    exact hy
  let q := Classical.choose h
  exact pl.minusOriginalCoreChartAt q

/-- Every sewn original negative core point is in the
genuine source of its unchanged lifted original compact
complex-fibre chosen chart. -/
theorem OriginalBalancedCutPlumbing.minusCoreChartAt_mem_source
    (y : pl.CutGlued) (hy : y ∈ pl.minusCore) :
    y ∈ (pl.minusCoreChartAt y hy).source := by
  classical
  let h : y ∈ Set.range pl.minusExteriorToSewn := by
    rw [pl.minusExterior_range_eq_minusCore]
    exact hy
  let q := Classical.choose h
  have hq : pl.minusExteriorToSewn q = y :=
    Classical.choose_spec h
  change y ∈ (pl.minusOriginalCoreChartAt q).source
  rw [← hq]
  exact pl.minusOriginalCoreChartAt_mem_source q

/-- The already proved original three-way open cover means
every point not covered by neck or positive core is genuinely
in the original negative core. No atlas coverage input is
postulated as a separate parameter. -/
theorem OriginalBalancedCutPlumbing.minusCore_of_not_neck_not_plus
    (y : pl.CutGlued)
    (hn : y ∉ Set.range pl.neckPoint)
    (hp : y ∉ pl.plusCore) :
    y ∈ pl.minusCore := by
  have hCover : y ∈
      pl.plusCore ∪ pl.minusCore ∪
        Set.range pl.neckPoint := by
    rw [pl.original_openCore_neck_cover]
    trivial
  rcases hCover with (hPlus|hMinus)|hNeck
  · exact False.elim (hp hPlus)
  · exact hMinus
  · exact False.elim (hn hNeck)

/-- A concrete existing holomorphic coordinate CHART at
every point of the ORIGINAL sewn compact curve quotient,
chosen from the already constructed original +, original -
and true reciprocal-neck partial homeomorphisms.

Unlike `ChartedSpace` as a hypothesis, this is a specific
function and its chart-source membership is proved below. -/
noncomputable def OriginalBalancedCutPlumbing.originalSewnChartAt
    (y : pl.CutGlued) :
    OpenPartialHomeomorph pl.CutGlued ℂ := by
  classical
  exact
    if hn : y ∈ Set.range pl.neckPoint then
      pl.originalNeckOpenChart
    else if hp : y ∈ pl.plusCore then
      pl.plusCoreChartAt y hp
    else
      pl.minusCoreChartAt y
        (pl.minusCore_of_not_neck_not_plus y hn hp)

/-- Every actual original compact sewn quotient point belongs
to the SOURCE of its selected original-geometry chart.
The proof uses the constructed three-way open cover plus
the original core chosen-chart center source lemmas and
the actual neck open chart's EXACT image as its source. -/
theorem OriginalBalancedCutPlumbing.originalSewnChartAt_mem_source
    (y : pl.CutGlued) :
    y ∈ (pl.originalSewnChartAt y).source := by
  classical
  unfold OriginalBalancedCutPlumbing.originalSewnChartAt
  split_ifs with hn hp
  · rw [pl.originalNeckOpenChart_source_eq_range]
    exact hn
  · exact pl.plusCoreChartAt_mem_source y hp
  · exact pl.minusCoreChartAt_mem_source y
      (pl.minusCore_of_not_neck_not_plus y hn hp)

/-- ACTUAL GLOBAL CHARTED-SPACE STRUCTURE on the already
constructed compact Hausdorff X_t^cut. Its atlas consists
ONLY of the actual original-curve lifted chosen core charts
and the physical genuine reciprocal neck open chart.

This discharges existence of a global COVERING COMPLEX
TOPOLOGICAL CHARTED SPACE at fixed t as a source candidate.
It does NOT yet prove holomorphic transition compatibility,
an `IsManifold` instance, flatness or a holomorphic family. -/
noncomputable def OriginalBalancedCutPlumbing.originalSewnChartedSpace :
    ChartedSpace ℂ pl.CutGlued where
  atlas := Set.range pl.originalSewnChartAt
  chartAt := pl.originalSewnChartAt
  mem_chart_source := pl.originalSewnChartAt_mem_source
  chart_mem_atlas := fun y => Set.mem_range_self y

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
