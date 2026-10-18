module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFixedExteriorQuotOpens
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedFixedCoreSource

set_option autoImplicit false

/-!
# FULL-DISK ORIGINAL CORE OPEN-SLICE TEST ON THE OLD NONCENTRAL FAMILY

After repairing the extended-family final topology to include BOTH
unpunctured original projective-curve exterior products, proving
an arbitrary full-disk positive/negative core image open requires
checking preimages along FIVE original gluing source spaces.

This file proves the test on the OLD noncentral sewn family, using
only its previously constructed TRUE `IsOpenEmbedding` original
fixed-plus and fixed-minus core maps. Crucially, a core point of
the NEW unpunctured family maps to an OLD noncentral point
iff the ORIGINAL complex parameter t is nonzero; in this case
the point is LITERALLY the pre-existing old fixed core point.
There is no new identification of an abstract model.

For any open U⊂FullParameter×originalFixedExterior,
its pullback to the old fixed exterior product
Parameter×originalFixedExterior is OPEN, since the canonical
parameter inclusion D*↪D is continuous. Its old sewn image is
therefore OPEN by the old true fixed-core open embedding.

This is exactly the old-component preimage of the new original
full-disk core image. Both positive and negative components are
proved, with full pointwise equality and no abstract continuity
of a fixed-t collection in t.

The remaining tests in the REPAIRED final topology are:
the old central Quot (handled by the preceding original
nonseam-saturation source), the actual analytic local Ω
(overlap maps still to be compared), and the two new full-core
products (identity on the same sign, empty on opposite sign).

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

local instance oldRestrictionPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance oldRestrictionMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance oldRestrictionFamilyTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- The true original punctured disk D* embeds CONTINUOUSLY
into the full disk D without changing its complex parameter. -/
theorem OriginalFixedTwoCurvePlumbing.noncentralToFull_continuous :
    Continuous P.noncentralToFull := by
  apply continuous_subtype_mk
  exact continuous_subtype_val

/-- On the ORIGINAL full positive core, restriction from D
to D* uses the SAME unchanged original compact-curve point. -/
def OriginalFixedTwoCurvePlumbing.plusOldCoreIntoFullCore
    (x : P.FixedPlusCore) : P.ExtendedPlusCore :=
  (P.noncentralToFull x.1,x.2)

/-- The same literal product inclusion on the other original curve. -/
def OriginalFixedTwoCurvePlumbing.minusOldCoreIntoFullCore
    (x : P.FixedMinusCore) : P.ExtendedMinusCore :=
  (P.noncentralToFull x.1,x.2)

theorem OriginalFixedTwoCurvePlumbing.plusOldCoreIntoFullCore_continuous :
    Continuous P.plusOldCoreIntoFullCore :=
  (P.noncentralToFull_continuous.comp continuous_fst).prodMk
    continuous_snd

theorem OriginalFixedTwoCurvePlumbing.minusOldCoreIntoFullCore_continuous :
    Continuous P.minusOldCoreIntoFullCore :=
  (P.noncentralToFull_continuous.comp continuous_fst).prodMk
    continuous_snd

/-- The true old ORIGINAL positive sewn-family points lying in
the image of an arbitrary full-disk fixed-core subset U are
EXACTLY those points obtained from the old sewn positive fixed
core, restricted by the literal inclusion D*→D. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_oldPreimage
    (U : Set P.ExtendedPlusCore) :
    {y : P.TotalPoints | Sum.inl y ∈
      P.extendedPlusCoreIntoTotal '' U} =
      P.fixedPlusCoreIntoTotal ''
        (P.plusOldCoreIntoFullCore ⁻¹' U) := by
  ext y
  constructor
  · rintro ⟨x,hx,hValue⟩
    have hParam := congrArg P.extendedParameter hValue
    rw [P.extendedPlusCore_parameter] at hParam
    have htx : x.1.val = y.1.val := hParam
    have hNZ : x.1.val ≠ 0 := by
      rw [htx]
      exact y.1.property.1
    let t : P.Parameter := ⟨x.1.val,hNZ,x.1.property⟩
    have hT : P.noncentralToFull t = x.1 :=
      Subtype.ext rfl
    let v : P.FixedPlusCore := (t,x.2)
    refine ⟨v,?_,?_⟩
    · change (P.noncentralToFull t,x.2) ∈ U
      rw [hT]
      exact hx
    · have hOld := P.extendedPlusCore_old v
      change P.extendedPlusCoreIntoTotal
        (P.noncentralToFull t,x.2) =
          Sum.inl (P.fixedPlusCoreIntoTotal v) at hOld
      rw [hT] at hOld
      rw [hOld] at hValue
      exact Sum.inl.inj hValue
  · rintro ⟨v,hv,hOld⟩
    refine ⟨P.plusOldCoreIntoFullCore v,hv,?_⟩
    rw [show P.plusOldCoreIntoFullCore v =
      (P.noncentralToFull v.1,v.2) from rfl,
      P.extendedPlusCore_old]
    exact congrArg Sum.inl hOld

/-- Same source-level exact old-family preimage theorem for
the ACTUAL negative original compact-curve exterior product. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_oldPreimage
    (U : Set P.ExtendedMinusCore) :
    {y : P.TotalPoints | Sum.inl y ∈
      P.extendedMinusCoreIntoTotal '' U} =
      P.fixedMinusCoreIntoTotal ''
        (P.minusOldCoreIntoFullCore ⁻¹' U) := by
  ext y
  constructor
  · rintro ⟨x,hx,hValue⟩
    have hParam := congrArg P.extendedParameter hValue
    rw [P.extendedMinusCore_parameter] at hParam
    have htx : x.1.val = y.1.val := hParam
    have hNZ : x.1.val ≠ 0 := by
      rw [htx]
      exact y.1.property.1
    let t : P.Parameter := ⟨x.1.val,hNZ,x.1.property⟩
    have hT : P.noncentralToFull t = x.1 :=
      Subtype.ext rfl
    let v : P.FixedMinusCore := (t,x.2)
    refine ⟨v,?_,?_⟩
    · change (P.noncentralToFull t,x.2) ∈ U
      rw [hT]
      exact hx
    · have hOld := P.extendedMinusCore_old v
      change P.extendedMinusCoreIntoTotal
        (P.noncentralToFull t,x.2) =
          Sum.inl (P.fixedMinusCoreIntoTotal v) at hOld
      rw [hT] at hOld
      rw [hOld] at hValue
      exact Sum.inl.inj hValue
  · rintro ⟨v,hv,hOld⟩
    refine ⟨P.minusOldCoreIntoFullCore v,hv,?_⟩
    rw [show P.minusOldCoreIntoFullCore v =
      (P.noncentralToFull v.1,v.2) from rfl,
      P.extendedMinusCore_old]
    exact congrArg Sum.inl hOld

/-- POSITIVE full-core arbitrary OPEN image satisfies the
genuine OLD noncentral family preimage openness test, by
the EXISTING original fixed-plus sewn open embedding. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_oldPreimage_isOpen
    (U : Set P.ExtendedPlusCore) (hU : IsOpen U) :
    IsOpen {y : P.TotalPoints | Sum.inl y ∈
      P.extendedPlusCoreIntoTotal '' U} := by
  rw [P.extendedPlusCore_oldPreimage U]
  exact P.fixedPlusCoreIntoTotal_isOpenEmbedding.isOpenMap _
    (hU.preimage P.plusOldCoreIntoFullCore_continuous)

/-- Likewise the full negative original core OPEN image
passes the old original noncentral sewn-family component test. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_oldPreimage_isOpen
    (U : Set P.ExtendedMinusCore) (hU : IsOpen U) :
    IsOpen {y : P.TotalPoints | Sum.inl y ∈
      P.extendedMinusCoreIntoTotal '' U} := by
  rw [P.extendedMinusCore_oldPreimage U]
  exact P.fixedMinusCoreIntoTotal_isOpenEmbedding.isOpenMap _
    (hU.preimage P.minusOldCoreIntoFullCore_continuous)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
