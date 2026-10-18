module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings
public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedFamilyCompactness
public import RequestProject.Archimedean.ComplexFibreChartedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# ACTUAL TWO-COMPLEX-DIMENSIONAL ORIGINAL FIXED-CORE CHARTS ON THE SEWN FAMILY

The old original fixed projective complex curves already have
a CHOSEN open holomorphic chart at every actual point. We
previously established, for the SAME TWO ORIGINAL curves,
that the fixed open exteriors at initial radius exp(a0)
embed OPENLY into the ONE genuine parameter-dependent sewn
quotient total space for every nonzero admissible t.

For an original fixed positive or negative exterior anchor
(t,p), this source constructs an actual
  OpenPartialHomeomorph TotalPoints (ℂ×ℂ)
on the SAME total sewn family. No separately provided complex
surface is used.

Construction:
* The ACTUAL punctured complex parameter disk `Parameter`
  is an OPEN subtype of ℂ; use its genuine open partial
  homeomorphism into ℂ, with coordinate exactly t.
* The ORIGINAL fixed exterior is an OPEN subtype of its
  actual projective complex-fibre point space; include it
  into that same old curve.
* Compose with the OLD CHOSEN holomorphic complex-fibre
  chart at the original exterior anchor. This is the
  literal existing coordinate u, unchanged in t.
* Form the PRODUCT of these two partial homeomorphisms:
  (t,p) -> (t,oldChosenChart(p)) in ℂ×ℂ.
* LIFT this true original product chart through the
  independently proved ORIGINAL fixed-core open embedding
  into the global t-dependent sewn quotient.

Both original signs are treated. Every original core
anchor is proved to belong to its LIFTED CHART SOURCE,
and an exact pointwise formula is recorded for the
same original fixed-curve point.

The two fixed-core chart domains are ACTUAL JOINT opens
of the original t-dependent total topology. The remaining
atlas theorem must show that their sources, together with
the ALREADY constructed joint relative neck open chart,
cover every total-family point and all pairwise ℂ² chart
transitions are jointly holomorphic. A charted space
alone is not a proper holomorphic family.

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

local instance jointChosenPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointChosenMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Actual original positive core jointly relative complex
chart at the real original marked point anchor, with
literal first coordinate t and unchanged old chosen
projective curve coordinate as the second. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fixedPlusRelativeChartAt
    (anchor : P.FixedPlusCore) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t}, P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,
      P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eOld : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt P.plus.C σ
    P.plus.hSmooth anchor.2.val
  exact (eT.prod (eOld.trans old)).lift_openEmbedding
    P.fixedPlusCoreIntoTotal_isOpenEmbedding

/-- The exact same genuine two-variable original core chart
construction on the INDEPENDENT original negative compact
complex curve, not a model annulus. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fixedMinusRelativeChartAt
    (anchor : P.FixedMinusCore) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t}, P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,
      P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eOld : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt P.minus.C σ
    P.minus.hSmooth anchor.2.val
  exact (eT.prod (eOld.trans old)).lift_openEmbedding
    P.fixedMinusCoreIntoTotal_isOpenEmbedding

/-- Exact ORIGINAL positive relative chart value: the
first complex coordinate is the unchanged real t and
the second is the UNCHANGED original compact-curve
chosen holomorphic coordinate of the SAME point. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRelativeChartAt_value
    (anchor x : P.FixedPlusCore)
    (hx : x.2.val ∈
      (complexFibreGlobalChartAt P.plus.C σ
        P.plus.hSmooth anchor.2.val).source) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.fixedPlusRelativeChartAt anchor
      (P.fixedPlusCoreIntoTotal x) =
      (x.1.val,
        complexFibreGlobalChartAt P.plus.C σ
          P.plus.hSmooth anchor.2.val x.2.val) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t}, P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,
      P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eOld : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt P.plus.C σ
    P.plus.hSmooth anchor.2.val
  change ((eT.prod (eOld.trans old)).lift_openEmbedding
      P.fixedPlusCoreIntoTotal_isOpenEmbedding)
      (P.fixedPlusCoreIntoTotal x) = (x.1.val,old x.2.val)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.trans_apply]
  rfl

/-- On the ORIGINAL negative fixed-core image, the
relative coordinate is exactly (t,oldChosenMinus(q)).
No t-dependent re-selection of compact-curve charts. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusRelativeChartAt_value
    (anchor x : P.FixedMinusCore)
    (hx : x.2.val ∈
      (complexFibreGlobalChartAt P.minus.C σ
        P.minus.hSmooth anchor.2.val).source) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.fixedMinusRelativeChartAt anchor
      (P.fixedMinusCoreIntoTotal x) =
      (x.1.val,
        complexFibreGlobalChartAt P.minus.C σ
          P.minus.hSmooth anchor.2.val x.2.val) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t}, P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,
      P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eOld : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt P.minus.C σ
    P.minus.hSmooth anchor.2.val
  change ((eT.prod (eOld.trans old)).lift_openEmbedding
      P.fixedMinusCoreIntoTotal_isOpenEmbedding)
      (P.fixedMinusCoreIntoTotal x) = (x.1.val,old x.2.val)
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply,
    OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.trans_apply]
  rfl

/-- The constructed positive relative ORIGINAL chart's
source genuinely contains its corresponding ORIGINAL fixed
projective curve exterior anchor for the same complex t. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRelativeChartAt_mem_source
    (anchor : P.FixedPlusCore) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.fixedPlusCoreIntoTotal anchor ∈
      (P.fixedPlusRelativeChartAt anchor).source := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t}, P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,
      P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eOld : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt P.plus.C σ
    P.plus.hSmooth anchor.2.val
  have hOld : anchor.2.val ∈ old.source :=
    complexFibreGlobalChartAt_mem_source P.plus.C σ
      P.plus.hSmooth anchor.2.val
  have hCore : anchor.2 ∈ (eOld.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · simp [eOld]
    · simpa [eOld,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
        using hOld
  have hParam : anchor.1 ∈ eT.source := by
    simp [eT]
  change P.fixedPlusCoreIntoTotal anchor ∈
    ((eT.prod (eOld.trans old)).lift_openEmbedding
      P.fixedPlusCoreIntoTotal_isOpenEmbedding).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨anchor,⟨hParam,hCore⟩,rfl⟩

/-- The unchanged ORIGINAL negative compact curve
relative chosen chart covers its genuine fixed-core
anchor in the SAME parameter-dependent sewn total space. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusRelativeChartAt_mem_source
    (anchor : P.FixedMinusCore) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.fixedMinusCoreIntoTotal anchor ∈
      (P.fixedMinusRelativeChartAt anchor).source := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t}, P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,
      P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eOld : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt P.minus.C σ
    P.minus.hSmooth anchor.2.val
  have hOld : anchor.2.val ∈ old.source :=
    complexFibreGlobalChartAt_mem_source P.minus.C σ
      P.minus.hSmooth anchor.2.val
  have hCore : anchor.2 ∈ (eOld.trans old).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_,?_⟩
    · simp [eOld]
    · simpa [eOld,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
        using hOld
  have hParam : anchor.1 ∈ eT.source := by
    simp [eT]
  change P.fixedMinusCoreIntoTotal anchor ∈
    ((eT.prod (eOld.trans old)).lift_openEmbedding
      P.fixedMinusCoreIntoTotal_isOpenEmbedding).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨anchor,⟨hParam,hCore⟩,rfl⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
