module

public import RequestProject.Archimedean.WentworthPlumbingOriginalExteriorOpenEmbeddings
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenChart
public import RequestProject.Archimedean.ComplexFibreChartedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# Lift the UNCHANGED ORIGINAL compact-curve analytic charts into the sewn quotient

The global sewn original-curve quotient has a genuine open complex
neck chart, and its two surviving original exterior cores have
been proved OPENLY EMBEDDED into the same quotient.

This file performs the needed atlas-level construction:
for EVERY actual original compact-curve exterior-open point p,
take its PRE-EXISTING chosen original complex-fibre holomorphic
chart from `ComplexFibreChartedSpace`, restrict it to the
true original exterior-open set, and lift that partial chart
through the ALREADY PROVED original exterior-to-sewn open
embedding. The result is an ACTUAL Mathlib OpenPartialHomeomorph
  CutGlued ⇀ ℂ,
not an abstract promised atlas chart.

Exactly the same process is carried out independently on the
original negative curve.

Each constructed lifted chart CONTAINS its specified original
point in its source, because the original complex-fibre
chosen global chart contains that point. No new coordinate
function, local analytic manifold or model annulus is assigned
to the old compact-curve core.

The combined original core charts plus the newly constructed
neck chart provide the explicit producers for the global
`ChartedSpace` atlas. Full holomorphic overlap verification
for arbitrary chosen original charts and the analytic t-family
remain independent gates.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance liftedOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance liftedOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance liftedOriginalSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The ACTUAL original positive holomorphic chosen chart
at a specified point of the genuine original surviving
open exterior, restricted to that open and lifted through
the proved positive original-core open embedding. -/
noncomputable def OriginalBalancedCutPlumbing.plusOriginalCoreChartAt
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    OpenPartialHomeomorph pl.CutGlued ℂ := by
  let s : TopologicalSpace.Opens (ComplexRationalPoint pl.plus.C σ) :=
    ⟨pl.plus.originalExteriorOpen,
      pl.plus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old : OpenPartialHomeomorph
      (ComplexRationalPoint pl.plus.C σ) ℂ :=
    complexFibreGlobalChartAt pl.plus.C σ
      pl.plus.hSmooth p.val
  exact (e.trans old).lift_openEmbedding
    pl.plusExterior_isOpenEmbedding

/-- Exactly the same original chosen holomorphic chart
transport on the ORIGINAL negative compact curve, with its
own unchanged projective curve, smooth fibre and chart data. -/
noncomputable def OriginalBalancedCutPlumbing.minusOriginalCoreChartAt
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    OpenPartialHomeomorph pl.CutGlued ℂ := by
  let s : TopologicalSpace.Opens (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨q⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old : OpenPartialHomeomorph
      (ComplexRationalPoint pl.minus.C σ) ℂ :=
    complexFibreGlobalChartAt pl.minus.C σ
      pl.minus.hSmooth q.val
  exact (e.trans old).lift_openEmbedding
    pl.minusExterior_isOpenEmbedding

/-- The lifted ORIGINAL positive chosen chart contains
the actual image of its designated positive compact-curve
exterior point in the sewn quotient. This is inherited from
the original projective smooth-fibre chart source theorem. -/
theorem OriginalBalancedCutPlumbing.plusOriginalCoreChartAt_mem_source
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    pl.plusExteriorToSewn p ∈
      (pl.plusOriginalCoreChartAt p).source := by
  let s : TopologicalSpace.Opens (ComplexRationalPoint pl.plus.C σ) :=
    ⟨pl.plus.originalExteriorOpen,
      pl.plus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old : OpenPartialHomeomorph
      (ComplexRationalPoint pl.plus.C σ) ℂ :=
    complexFibreGlobalChartAt pl.plus.C σ
      pl.plus.hSmooth p.val
  have hOld :
      p.val ∈ old.source :=
    complexFibreGlobalChartAt_mem_source pl.plus.C σ
      pl.plus.hSmooth p.val
  have hE : p ∈ e.source := by
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
    trivial
  have hTrans : p ∈ (e.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hE, by simpa only
      [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hOld⟩
  change pl.plusExteriorToSewn p ∈
    ((e.trans old).lift_openEmbedding
      pl.plusExterior_isOpenEmbedding).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨p,hTrans,rfl⟩

/-- Each original negative compact-curve exterior point
also lies in the source of its unchanged, lifted, original
holomorphic chosen global chart. -/
theorem OriginalBalancedCutPlumbing.minusOriginalCoreChartAt_mem_source
    (q : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    pl.minusExteriorToSewn q ∈
      (pl.minusOriginalCoreChartAt q).source := by
  let s : TopologicalSpace.Opens (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨q⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old : OpenPartialHomeomorph
      (ComplexRationalPoint pl.minus.C σ) ℂ :=
    complexFibreGlobalChartAt pl.minus.C σ
      pl.minus.hSmooth q.val
  have hOld :
      q.val ∈ old.source :=
    complexFibreGlobalChartAt_mem_source pl.minus.C σ
      pl.minus.hSmooth q.val
  have hE : q ∈ e.source := by
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
    trivial
  have hTrans : q ∈ (e.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hE, by simpa only
      [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hOld⟩
  change pl.minusExteriorToSewn q ∈
    ((e.trans old).lift_openEmbedding
      pl.minusExterior_isOpenEmbedding).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨q,hTrans,rfl⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
