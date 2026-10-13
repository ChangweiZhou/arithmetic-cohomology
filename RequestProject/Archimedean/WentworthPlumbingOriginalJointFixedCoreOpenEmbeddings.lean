module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreSaturation
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenEmbedding
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# The TWO UNCHANGED ORIGINAL fixed curve cores OPENLY EMBED in the JOINT sewn family

The first missing original-family gluing theorem was not an
arbitrary existence of relative analytic charts: we needed
the ORIGINAL curve cores to be genuinely OPEN in the
parameter-varying sewn quotient topology.

From ONE fixed pair of original projective compact curves:
- the original exterior outside initial radius R0 is OPEN
  and remains in EVERY smaller original cut r(t)<R0;
- its product with the original complex parameter disk is
  OPEN in ONE FIXED ambient curve-pair product;
- the TRUE original physical seam r(t) is entirely INSIDE
  the initial closed disk and never touches a fixed core;
- therefore each actual fixed-core point has a UNIQUE
  parameter-dependent pre-sewing representative, and every
  OPEN core slice is SATURATED under the complete quotient.

For an arbitrary open set U in the original product
`P.Parameter × originalFixedExterior`, its ACTUAL sewn
image is exactly the quotient of the corresponding
original moving-cut OPEN slice. The quotient image is OPEN
by the final-topology universal property and the proven
saturation (not by a false assertion that sewing is
an arbitrary open map).

The literal original core inclusion into the moving
prequotient is jointly CONTINUOUS from its definition
in the fixed ambient topology, and its sewn map is
INJECTIVE by singleton original sewing classes.

These facts construct two genuine ORIGINAL
`IsOpenEmbedding` maps

  parameter×originalPlusExterior  -> totalSewnFamily,
  parameter×originalMinusExterior -> totalSewnFamily.

Their images are actual open regions of the SAME TOTAL
family containing ONLY unchanged original curve points,
ready for jointly holomorphic coordinate charts (t,u).
No abstract model core or independently supplied surface
chart appears.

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

local instance trueCoreEmbeddingPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance trueCoreEmbeddingMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Exact image of any unchanged original POSITIVE core
subset in the joint sewn family equals the quotient of
the corresponding original moving raw cut slice. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCore_image_eq_raw
    (U : Set P.FixedPlusCore) :
    P.fixedPlusCoreIntoTotal '' U =
      P.totalSewingProjection '' P.fixedPlusRawSlice U := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨P.fixedPlusCoreRaw v,?_,rfl⟩
    exact ⟨v,hv,(P.fixedPlusRaw_fixedAmbient v).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv,hvx⟩ :=
      P.fixedPlusRawSlice_has_source U x hx
    refine ⟨v,hv,?_⟩
    exact congrArg P.totalSewingProjection hvx

/-- Exact original NEGATIVE fixed exterior core image
identity for any parameter-dependent open subset of the
product with the fixed negative projective curve. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusCore_image_eq_raw
    (U : Set P.FixedMinusCore) :
    P.fixedMinusCoreIntoTotal '' U =
      P.totalSewingProjection '' P.fixedMinusRawSlice U := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨P.fixedMinusCoreRaw v,?_,rfl⟩
    exact ⟨v,hv,(P.fixedMinusRaw_fixedAmbient v).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv,hvx⟩ :=
      P.fixedMinusRawSlice_has_source U x hx
    refine ⟨v,hv,?_⟩
    exact congrArg P.totalSewingProjection hvx

/-- The true original plus fixed-core raw slice is the
WHOLE preimage of its sewn image, under the ACTUAL
original total sewing map; the proof is precisely the
previous nonseam saturation theorem. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRawSlice_preimage
    (U : Set P.FixedPlusCore) :
    P.totalSewingProjection ⁻¹'
        (P.totalSewingProjection '' P.fixedPlusRawSlice U) =
      P.fixedPlusRawSlice U := by
  ext x
  constructor
  · rintro ⟨y,hy,heq⟩
    exact (P.fixedPlusRawSlice_saturated U y x heq).mp hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem OriginalFixedTwoCurvePlumbing.fixedMinusRawSlice_preimage
    (U : Set P.FixedMinusCore) :
    P.totalSewingProjection ⁻¹'
        (P.totalSewingProjection '' P.fixedMinusRawSlice U) =
      P.fixedMinusRawSlice U := by
  ext x
  constructor
  · rintro ⟨y,hy,heq⟩
    exact (P.fixedMinusRawSlice_saturated U y x heq).mp hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- Image of an arbitrary OPEN positive ORIGINAL fixed
core subset is OPEN in the actual moving-parameter
sewn quotient; no unspecified relative atlas was assumed. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCore_image_isOpen
    (U : Set P.FixedPlusCore) (hU : IsOpen U) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpen (P.fixedPlusCoreIntoTotal '' U) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  rw [P.fixedPlusCore_image_eq_raw]
  apply (isOpen_coinduced).mpr
  rw [P.fixedPlusRawSlice_preimage]
  exact P.fixedPlusRawSlice_isOpen U hU

/-- Same for any OPEN negative ORIGINAL fixed core subset,
using the SAME literal physical sewing topology. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusCore_image_isOpen
    (U : Set P.FixedMinusCore) (hU : IsOpen U) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpen (P.fixedMinusCoreIntoTotal '' U) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  rw [P.fixedMinusCore_image_eq_raw]
  apply (isOpen_coinduced).mpr
  rw [P.fixedMinusRawSlice_preimage]
  exact P.fixedMinusRawSlice_isOpen U hU

/-- Literal original positive fixed-core inclusion into
the moving raw TOTAL cuts is jointly continuous: it is
a restriction of the already continuous fixed ambient
parameter×unchanged projective curve point inclusion. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreRaw_continuous :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    Continuous P.fixedPlusCoreRaw := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  apply (continuous_induced_rng).mpr
  change Continuous P.fixedPlusCoreAmbient
  exact P.fixedPlusCoreAmbient_isOpenEmbedding.continuous

theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreRaw_continuous :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    Continuous P.fixedMinusCoreRaw := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  apply (continuous_induced_rng).mpr
  change Continuous P.fixedMinusCoreAmbient
  exact P.fixedMinusCoreAmbient_isOpenEmbedding.continuous

/-- The actual original plus core to JOINT sewn family
map is continuous by its independently proved raw fixed-
ambient continuity and the true total sewing projection. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreIntoTotal_continuous :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous P.fixedPlusCoreIntoTotal := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.totalSewingProjection_continuous.comp
    P.fixedPlusCoreRaw_continuous

theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreIntoTotal_continuous :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    Continuous P.fixedMinusCoreIntoTotal := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.totalSewingProjection_continuous.comp
    P.fixedMinusCoreRaw_continuous

/-- Injectivity of ORIGINAL positive fixed-core points
after physical sewing follows from the REAL unique-class
property, not from a freely assumed relative inclusion. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreIntoTotal_injective :
    Function.Injective P.fixedPlusCoreIntoTotal := by
  intro x y hEq
  have hRaw : P.fixedPlusCoreRaw x = P.fixedPlusCoreRaw y :=
    P.fixedPlusCoreRaw_unique x (P.fixedPlusCoreRaw y) hEq
  have hAmbient := congrArg P.totalRawFixedCoordinates hRaw
  exact P.fixedPlusCoreAmbient_isOpenEmbedding.injective hAmbient

theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreIntoTotal_injective :
    Function.Injective P.fixedMinusCoreIntoTotal := by
  intro x y hEq
  have hRaw : P.fixedMinusCoreRaw x = P.fixedMinusCoreRaw y :=
    P.fixedMinusCoreRaw_unique x (P.fixedMinusCoreRaw y) hEq
  have hAmbient := congrArg P.totalRawFixedCoordinates hRaw
  exact P.fixedMinusCoreAmbient_isOpenEmbedding.injective hAmbient

/-- Since EVERY original source OPEN subset has OPEN
sewn image, the real original positive fixed exterior
family inclusion is an open map on its WHOLE source. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreIntoTotal_isOpenMap :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenMap P.fixedPlusCoreIntoTotal := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  intro U hU
  exact P.fixedPlusCore_image_isOpen U hU

theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreIntoTotal_isOpenMap :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenMap P.fixedMinusCoreIntoTotal := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  intro U hU
  exact P.fixedMinusCore_image_isOpen U hU

/-- MAIN remaining original-family geometric CORE theorem:
the product of the ACTUAL punctured complex parameter disk
with the UNCHANGED ORIGINAL positive complex-curve open
exterior embeds as an OPEN subset of the REAL sewn
parameter-dependent total family. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreIntoTotal_isOpenEmbedding :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenEmbedding P.fixedPlusCoreIntoTotal := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.fixedPlusCoreIntoTotal_continuous
    P.fixedPlusCoreIntoTotal_injective
    P.fixedPlusCoreIntoTotal_isOpenMap

/-- The original negative fixed exterior has the same
genuine JOINT open embedding property, with no invented
negative family of topological or holomorphic charts. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreIntoTotal_isOpenEmbedding :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenEmbedding P.fixedMinusCoreIntoTotal := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.fixedMinusCoreIntoTotal_continuous
    P.fixedMinusCoreIntoTotal_injective
    P.fixedMinusCoreIntoTotal_isOpenMap

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
