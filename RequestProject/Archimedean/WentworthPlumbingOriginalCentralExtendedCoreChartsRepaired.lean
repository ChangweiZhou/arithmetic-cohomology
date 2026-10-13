module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedMinusCoreOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedPlusCoreOpenEmbedding
public import RequestProject.Archimedean.ComplexFibreChartedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# ORIGINAL FULL-DISK COMPLEX TWO-DIMENSIONAL CURVE CORE CHARTS THROUGH t=0

The old three-piece topology incorrectly left ordinary original
compact-curve core points isolated from their moving families at
t=0, outside the local analytic node Ω. The REPAIRED five-source
topology instead makes BOTH exact original full-disk fixed-core
maps jointly continuous, and the preceding independent
geometric source proofs established they are genuinely OPEN
EMBEDDINGS in that same corrected topology.

We may therefore construct true local ℂ² coordinate charts at
every point of BOTH original unchanged compact projective curves,
for EVERY complex parameter t in the FULL DISK including t=0.
There is NO need for a new family of abstract Riemann surfaces.

At an original fixed-core anchor (t,p), use:
  - the full ORIGINAL base disk open-subtype inclusion t↦t;
  - the ORIGINAL compact projective complex-curve chosen
    holomorphic chart at that SAME old complex point p;
  - the product open partial chart (t,p)↦(t,oldChosenChart(p));
  - Mathlib's genuine lift through the previously proved
    fixed-full-core OPEN EMBEDDING of the REAL corrected family.

This constructs true OpenPartialHomeomorph
  ExtendedPoints ⇀ ℂ×ℂ
on each original positive and negative fixed-core point
of the repaired unpunctured topology.

The original chosen chart's source contains its anchor, so
the new relative ℂ² chart source contains the ACTUAL sewn
extended family point at t=0, not merely its nearby punctured
fibres. Its coordinates are exactly (t,oldChosenChart(p)),
with no t-dependent marked coordinate re-selection.

These are genuine FULL-DISK original compact-curve relative
chart constructors. The local new zw=t node embedding MUST
still be proved open in the corrected topology (it was proved
only for the prior three-source topology), and the combined
full atlas/holomorphic transition laws still need an
independent source proof.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance repairedChosenPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance repairedChosenMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance repairedChosenExtendedTopology :
    TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores

/-- Genuine ORIGINAL positive curve chosen relative complex chart
on the REAL full unpunctured parameter disk, at the actual
original positive compact projective complex-curve anchor.
The total target is the repaired five-source family topology. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedPlusRelativeChartAt_repaired
    (anchor : P.ExtendedPlusCore) :
    OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ) := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  exact (eT.prod (eCore.trans old)).lift_openEmbedding
    P.extendedPlusCore_isOpenEmbedding_repaired

/-- Actual negative unchanged original compact-curve chosen
complex chart, built independently from the SAME real
unpunctured base disk and its own old negative projective
complex curve, into the SAME corrected extended topology. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedMinusRelativeChartAt_repaired
    (anchor : P.ExtendedMinusCore) :
    OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ) := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  exact (eT.prod (eCore.trans old)).lift_openEmbedding
    P.extendedMinusCore_isOpenEmbedding_repaired

/-- On any actual old positive compact-curve core point at
ANY full parameter t, its relative chosen chart returns
literally the same original (t,oldChosenCoordinate(p)). -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusRelativeChartAt_value_repaired
    (anchor x : P.ExtendedPlusCore)
    (hOld : x.2.val ∈
      (complexFibreGlobalChartAt P.plus.C σ
        P.plus.hSmooth anchor.2.val).source) :
    P.extendedPlusRelativeChartAt_repaired anchor
      (P.extendedPlusCoreIntoTotal x) =
      (x.1.val,
        complexFibreGlobalChartAt P.plus.C σ
          P.plus.hSmooth anchor.2.val x.2.val) := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  change ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired)
      (P.extendedPlusCoreIntoTotal x) =
      (x.1.val,old x.2.val)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.trans_apply]
  rfl

/-- Likewise the unchanged original negative compact-curve
chosen relative chart has exact coordinate evaluation on
its real full-disk sewn family core, including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusRelativeChartAt_value_repaired
    (anchor x : P.ExtendedMinusCore)
    (hOld : x.2.val ∈
      (complexFibreGlobalChartAt P.minus.C σ
        P.minus.hSmooth anchor.2.val).source) :
    P.extendedMinusRelativeChartAt_repaired anchor
      (P.extendedMinusCoreIntoTotal x) =
      (x.1.val,
        complexFibreGlobalChartAt P.minus.C σ
          P.minus.hSmooth anchor.2.val x.2.val) := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  change ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired)
      (P.extendedMinusCoreIntoTotal x) =
      (x.1.val,old x.2.val)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.trans_apply]
  rfl

/-- The actual source of every positive ORIGINAL full-disk
relative chosen chart includes its genuine original compact
curve anchor even when that anchor has complex parameter t=0. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusRelativeChartAt_mem_source_repaired
    (anchor : P.ExtendedPlusCore) :
    P.extendedPlusCoreIntoTotal anchor ∈
      (P.extendedPlusRelativeChartAt_repaired anchor).source := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  have hChosen : anchor.2.val ∈ old.source :=
    complexFibreGlobalChartAt_mem_source
      P.plus.C σ P.plus.hSmooth anchor.2.val
  have hCore : anchor.2 ∈ (eCore.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · simp [eCore]
    · simpa [eCore,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
        using hChosen
  have hParam : anchor.1 ∈ eT.source := by simp [eT]
  change P.extendedPlusCoreIntoTotal anchor ∈
    ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨anchor,⟨hParam,hCore⟩,rfl⟩

/-- Every negative old ORIGINAL full-disk relative chosen
chart similarly covers its actual original fixed-core
anchor at the same complex parameter including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusRelativeChartAt_mem_source_repaired
    (anchor : P.ExtendedMinusCore) :
    P.extendedMinusCoreIntoTotal anchor ∈
      (P.extendedMinusRelativeChartAt_repaired anchor).source := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  have hChosen : anchor.2.val ∈ old.source :=
    complexFibreGlobalChartAt_mem_source
      P.minus.C σ P.minus.hSmooth anchor.2.val
  have hCore : anchor.2 ∈ (eCore.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · simp [eCore]
    · simpa [eCore,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
        using hChosen
  have hParam : anchor.1 ∈ eT.source := by simp [eT]
  change P.extendedMinusCoreIntoTotal anchor ∈
    ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨anchor,⟨hParam,hCore⟩,rfl⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
