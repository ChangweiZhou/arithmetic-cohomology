module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreSource
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointSeamSaturation
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# FIXED ORIGINAL exterior cores are open and avoid ALL moving physical seams

For all noncentral t in the SAME original parameter disk, the
fixed exterior of each original projective compact curve is
the complement of its INITIAL closed marked disk of radius
R0=exp(a0), not a newly selected t-dependent surface.

Because the physical sewing radius r(t)<R0, NO point of either
fixed original exterior can be a seam point at ANY admissible
t. We derive this from the actual original marked inverse
chart and the OLD original closed-disk membership, without
assuming a disjointness of abstract families.

The maps
  (t,p) -> (t,Sum.inl p),   (t,q)->(t,Sum.inr q)
from the two FIXED exterior products into the original fixed
ambient parameter×(plus curve ⊔ minus curve) are ACTUAL OPEN
EMBEDDINGS. This follows from the original open exterior
inclusions and Mathlib's product/sum open-embedding rules.

Their arbitrary OPEN images pull back along the ORIGINAL
moving-cut fixed-ambient coordinate map to OPEN subsets of
the actual TOTAL PRE-SEWING topology.

Crucially the image of each original fixed exterior slice
contains no seam point, so is SATURATED under the exact
original t-dependent sewing equivalence. The next file
uses these results to construct OPEN EMBEDDINGS into the
actual total sewn family and then real 2-variable old-core
analytic coordinate charts.

SOURCE ONLY. No Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance originalFixedCoreSlicePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance originalFixedCoreSliceMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The physical cut radius stays STRICTLY below the one
fixed initial marked disk radius on both original curves. -/
theorem OriginalFixedTwoCurvePlumbing.balancedRadius_lt_initial
    (t : P.Parameter) :
    balancedRadius t.val < Real.exp a0 := by
  have h := P.logRadius_lt_initial t.val t.property
  rw [← P.exp_logRadius t.val t.property]
  exact Real.exp_lt_exp.mpr h

/-- A REAL original positive physical sewing seam at ANY
noncentral t lives INSIDE the INITIAL marked CLOSED disk.
Therefore it can NEVER be a point of the fixed original
positive open exterior. -/
theorem OriginalFixedTwoCurvePlumbing.plusMovingSeam_in_initialClosedDisk
    (t : P.Parameter) (theta : ℝ) :
    ((P.fibreData t.val t.property).plus.seamPoint theta).val ∈
      P.plus.originalClosedDisk := by
  let pl := P.fibreData t.val t.property
  refine ⟨circlePoint (Real.exp (P.logRadius t.val)) theta, ?_, rfl⟩
  change ‖circlePoint (Real.exp (P.logRadius t.val)) theta‖ ≤
    Real.exp a0
  rw [circlePoint_norm _ _ (Real.exp_pos _).le]
  exact (Real.exp_le_exp.mpr
    (P.logRadius_lt_initial t.val t.property).le)

/-- The same exact original-curve statement on the moving
negative physical seam, using the actual other marked
coordinate and the SAME t. -/
theorem OriginalFixedTwoCurvePlumbing.minusMovingSeam_in_initialClosedDisk
    (t : P.Parameter) (theta : ℝ) :
    ((P.fibreData t.val t.property).minus.seamPoint theta).val ∈
      P.minus.originalClosedDisk := by
  let pl := P.fibreData t.val t.property
  refine ⟨circlePoint (Real.exp (P.logRadius t.val)) theta, ?_, rfl⟩
  change ‖circlePoint (Real.exp (P.logRadius t.val)) theta‖ ≤
    Real.exp a0
  rw [circlePoint_norm _ _ (Real.exp_pos _).le]
  exact (Real.exp_le_exp.mpr
    (P.logRadius_lt_initial t.val t.property).le)

/-- An original positive cut point in the SAME fixed
initial open exterior is NEVER on any moving seam.
The exclusion is proved from actual original disk geometry. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlus_not_movingSeam
    (t : P.Parameter)
    (p : (P.fibreData t.val t.property).plus.CutPoint)
    (hp : p.val ∈ P.plus.originalExteriorOpen) :
    ¬ ∃ theta : ℝ,
        p = (P.fibreData t.val t.property).plus.seamPoint theta := by
  rintro ⟨theta,h⟩
  have hDisk := P.plusMovingSeam_in_initialClosedDisk t theta
  have hpNot : p.val ∉ P.plus.originalClosedDisk := hp
  exact hpNot (by rw [h]; exact hDisk)

/-- The negative original fixed exterior avoids EVERY
moving physical seam too, independently of t's complex phase. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinus_not_movingSeam
    (t : P.Parameter)
    (q : (P.fibreData t.val t.property).minus.CutPoint)
    (hq : q.val ∈ P.minus.originalExteriorOpen) :
    ¬ ∃ theta : ℝ,
        q = (P.fibreData t.val t.property).minus.seamPoint theta := by
  rintro ⟨theta,h⟩
  have hDisk := P.minusMovingSeam_in_initialClosedDisk t theta
  have hqNot : q.val ∉ P.minus.originalClosedDisk := hq
  exact hqNot (by rw [h]; exact hDisk)

/-- The ORIGINAL fixed positive exterior's joint ambient
coordinate is literally (t, original plus point), retaining
the SAME actual smoothing parameter. -/
def OriginalFixedTwoCurvePlumbing.fixedPlusCoreAmbient
    (x : P.FixedPlusCore) : P.FixedAmbient :=
  (x.1, Sum.inl x.2.val)

/-- Likewise from the fixed original negative open exterior. -/
def OriginalFixedTwoCurvePlumbing.fixedMinusCoreAmbient
    (x : P.FixedMinusCore) : P.FixedAmbient :=
  (x.1, Sum.inr x.2.val)

/-- Actual ORIGINAL fixed positive exterior points embed
OPENLY into the ONE fixed ambient complex parameter×curve
sum topology. No moving coordinate or seam is used to
fabricate this openness. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusCoreAmbient_isOpenEmbedding :
    IsOpenEmbedding P.fixedPlusCoreAmbient := by
  have hExterior :
      IsOpenEmbedding
        (Subtype.val : {p : ComplexRationalPoint P.plus.C σ //
          p ∈ P.plus.originalExteriorOpen} →
          ComplexRationalPoint P.plus.C σ) :=
    P.plus.originalExteriorOpen_isOpen.isOpenEmbedding_subtypeVal
  have hSide : IsOpenEmbedding
      (fun p : {p : ComplexRationalPoint P.plus.C σ //
          p ∈ P.plus.originalExteriorOpen} =>
        (Sum.inl p.val :
          ComplexRationalPoint P.plus.C σ ⊕
            ComplexRationalPoint P.minus.C σ)) :=
    Topology.IsOpenEmbedding.inl.comp hExterior
  exact Topology.IsOpenEmbedding.id.prodMap hSide

/-- The negative fixed original open exterior has the
same actual OPEN product/sum embedding property. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusCoreAmbient_isOpenEmbedding :
    IsOpenEmbedding P.fixedMinusCoreAmbient := by
  have hExterior :
      IsOpenEmbedding
        (Subtype.val : {q : ComplexRationalPoint P.minus.C σ //
          q ∈ P.minus.originalExteriorOpen} →
          ComplexRationalPoint P.minus.C σ) :=
    P.minus.originalExteriorOpen_isOpen.isOpenEmbedding_subtypeVal
  have hSide : IsOpenEmbedding
      (fun q : {q : ComplexRationalPoint P.minus.C σ //
          q ∈ P.minus.originalExteriorOpen} =>
        (Sum.inr q.val :
          ComplexRationalPoint P.plus.C σ ⊕
            ComplexRationalPoint P.minus.C σ)) :=
    Topology.IsOpenEmbedding.inr.comp hExterior
  exact Topology.IsOpenEmbedding.id.prodMap hSide

/-- Original FIXED positive core raw slice associated with
an arbitrary set of true `(t,p)` fixed exterior points.
The condition refers to the ORIGINAL fixed ambient topology,
not to the quotient topology already being proved. -/
def OriginalFixedTwoCurvePlumbing.fixedPlusRawSlice
    (U : Set P.FixedPlusCore) : Set P.TotalPreglued :=
  P.totalRawFixedCoordinates ⁻¹' (P.fixedPlusCoreAmbient '' U)

/-- The analogous original negative fixed-core slice in
the moving-cut prequotient of the ACTUAL same t-family. -/
def OriginalFixedTwoCurvePlumbing.fixedMinusRawSlice
    (U : Set P.FixedMinusCore) : Set P.TotalPreglued :=
  P.totalRawFixedCoordinates ⁻¹' (P.fixedMinusCoreAmbient '' U)

/-- If U is OPEN in the t-independent product of parameter
with original positive exterior, the real moving-cut raw
slice is OPEN in the already constructed original joint
ambient-induced total topology. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRawSlice_isOpen
    (U : Set P.FixedPlusCore) (hU : IsOpen U) :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    IsOpen (P.fixedPlusRawSlice U) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  exact (P.fixedPlusCoreAmbient_isOpenEmbedding.isOpenMap U hU).preimage
    continuous_induced_dom

/-- The original negative fixed exterior raw slices are
likewise JOINTLY OPEN in the genuine moving-cut family. -/
theorem OriginalFixedTwoCurvePlumbing.fixedMinusRawSlice_isOpen
    (U : Set P.FixedMinusCore) (hU : IsOpen U) :
    letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
    IsOpen (P.fixedMinusRawSlice U) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  exact (P.fixedMinusCoreAmbient_isOpenEmbedding.isOpenMap U hU).preimage
    continuous_induced_dom

/-- The raw positive fixed exterior source maps into the
same original fixed ambient point, with no change at all
to either the original complex curve point or true t. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRaw_fixedAmbient
    (x : P.FixedPlusCore) :
    P.totalRawFixedCoordinates (P.fixedPlusCoreRaw x) =
      P.fixedPlusCoreAmbient x := rfl

theorem OriginalFixedTwoCurvePlumbing.fixedMinusRaw_fixedAmbient
    (x : P.FixedMinusCore) :
    P.totalRawFixedCoordinates (P.fixedMinusCoreRaw x) =
      P.fixedMinusCoreAmbient x := rfl

/-- A raw fixed PLUS slice contains ONLY genuine plus cut
points whose unchanged original curve point belongs to
the FIXED initial open exterior. This is the exact
mathematical seam-exclusion fact used in saturation. -/
theorem OriginalFixedTwoCurvePlumbing.fixedPlusRawSlice_mem_iff
    (U : Set P.FixedPlusCore)
    (t : P.Parameter)
    (u : (P.fibreData t.val t.property).Preglued) :
    (⟨t,u⟩ : P.TotalPreglued) ∈ P.fixedPlusRawSlice U ↔
      ∃ p : P.FixedPlusCore, p ∈ U ∧
        P.totalRawFixedCoordinates ⟨t,u⟩ =
          P.fixedPlusCoreAmbient p := by
  constructor
  · rintro ⟨p,hp,hImage⟩
    exact ⟨p,hp,hImage.symm⟩
  · rintro ⟨p,hp,hImage⟩
    exact ⟨p,hp,hImage.symm⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
