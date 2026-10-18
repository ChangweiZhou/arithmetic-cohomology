module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChartRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldFamilyOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# BOTH MISSING ORIGINAL FULL-DISK CORE TESTS FOR OLD NONCENTRAL OPEN SETS

The old original sewn family was embedded openly in the LEGACY
three-source extension; it cannot be relabeled as an open embedding
in the newly corrected five-source central topology without TWO
additional original projective-curve full-disk core tests.

For every old noncentral open U, its pullback along a REAL original
full-disk positive core x=(t,p) is exactly the image of
  {x : t≠0 AND fixedPlusCoreIntoTotal(t,p) ∈ U}.
The nonzero original parameter condition defines an OPEN subspace of
the unchanged full complex disk × original plus fixed exterior.
Its literal map to the OLD punctured core is continuous (same
original projective curve point, same complex t). The original
fixedPlusCoreIntoTotal was already proved jointly continuous.
Thus this preimage is OPEN for EVERY old-family open U.

The same argument is constructed INDEPENDENTLY on the fixed negative
old projective curve. The central marked Quot preimage remains EMPTY
and the old local Ω preimage remains open from previous old source.

Therefore the old noncentral sewn family can be re-embedded openly
in the corrected five-source total family without assuming any
analytic smoothing theorem. The present file proves just the TWO
new core-preimage source tests needed by the subsequent final
IsOpenEmbedding theorem; it does not import a hypothetical map
from a family of unrelated fixed-t surfaces.

SOURCE ONLY; no Lean/lake compilation, GitHub CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance oldRepairPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance oldRepairMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance oldRepairNoncentralTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- EXACT t≠0 part of the original full-disk positive
fixed-curve exterior product, an OPEN subset of the product. -/
def OriginalFixedTwoCurvePlumbing.fullPlusNonzeroSet :
    Set P.ExtendedPlusCore :=
  {x | x.1.val ≠ 0}

def OriginalFixedTwoCurvePlumbing.fullMinusNonzeroSet :
    Set P.ExtendedMinusCore :=
  {x | x.1.val ≠ 0}

theorem OriginalFixedTwoCurvePlumbing.fullPlusNonzeroSet_isOpen :
    IsOpen P.fullPlusNonzeroSet := by
  have hNZ : IsOpen ({t : ℂ | t ≠ 0}) :=
    (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  exact hNZ.preimage
    (continuous_subtype_val.comp continuous_fst)

theorem OriginalFixedTwoCurvePlumbing.fullMinusNonzeroSet_isOpen :
    IsOpen P.fullMinusNonzeroSet := by
  have hNZ : IsOpen ({t : ℂ | t ≠ 0}) :=
    (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  exact hNZ.preimage
    (continuous_subtype_val.comp continuous_fst)

/-- A genuine original plus full-core point at nonzero t
is LITERALLY an old core point of the SAME compact curve. -/
def OriginalFixedTwoCurvePlumbing.fullPlusNonzeroToOld
    (x : {v : P.ExtendedPlusCore // v ∈ P.fullPlusNonzeroSet}) :
    P.FixedPlusCore :=
  (⟨x.val.1.val,⟨x.property,x.val.1.property⟩⟩,x.val.2)

/-- The independent unchanged original minus core has
the same literal parameter restriction, without any
identification of the two original compact curves. -/
def OriginalFixedTwoCurvePlumbing.fullMinusNonzeroToOld
    (x : {v : P.ExtendedMinusCore // v ∈ P.fullMinusNonzeroSet}) :
    P.FixedMinusCore :=
  (⟨x.val.1.val,⟨x.property,x.val.1.property⟩⟩,x.val.2)

theorem OriginalFixedTwoCurvePlumbing.fullPlusNonzeroToOld_continuous :
    Continuous P.fullPlusNonzeroToOld := by
  have hTVal : Continuous
      (fun x : {v : P.ExtendedPlusCore // v ∈ P.fullPlusNonzeroSet} =>
        x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hT : Continuous
      (fun x : {v : P.ExtendedPlusCore // v ∈ P.fullPlusNonzeroSet} =>
        (⟨x.val.1.val,⟨x.property,x.val.1.property⟩⟩ :
          P.Parameter)) := by
    apply continuous_subtype_mk
    exact hTVal
  exact hT.prodMk (continuous_snd.comp continuous_subtype_val)

theorem OriginalFixedTwoCurvePlumbing.fullMinusNonzeroToOld_continuous :
    Continuous P.fullMinusNonzeroToOld := by
  have hTVal : Continuous
      (fun x : {v : P.ExtendedMinusCore // v ∈ P.fullMinusNonzeroSet} =>
        x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hT : Continuous
      (fun x : {v : P.ExtendedMinusCore // v ∈ P.fullMinusNonzeroSet} =>
        (⟨x.val.1.val,⟨x.property,x.val.1.property⟩⟩ :
          P.Parameter)) := by
    apply continuous_subtype_mk
    exact hTVal
  exact hT.prodMk (continuous_snd.comp continuous_subtype_val)

/-- The previously constructed FULL original plus-core map
on a nonzero parameter is exactly its old sewn family map. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusNonzero_oldImage
    (x : {v : P.ExtendedPlusCore // v ∈ P.fullPlusNonzeroSet}) :
    P.extendedPlusCoreIntoTotal x.val =
      Sum.inl (P.fixedPlusCoreIntoTotal (P.fullPlusNonzeroToOld x)) := by
  have hFull :
      (P.noncentralToFull (P.fullPlusNonzeroToOld x).1,
        (P.fullPlusNonzeroToOld x).2) = x.val := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  rw [← hFull]
  exact P.extendedPlusCore_old (P.fullPlusNonzeroToOld x)

theorem OriginalFixedTwoCurvePlumbing.fullMinusNonzero_oldImage
    (x : {v : P.ExtendedMinusCore // v ∈ P.fullMinusNonzeroSet}) :
    P.extendedMinusCoreIntoTotal x.val =
      Sum.inl (P.fixedMinusCoreIntoTotal (P.fullMinusNonzeroToOld x)) := by
  have hFull :
      (P.noncentralToFull (P.fullMinusNonzeroToOld x).1,
        (P.fullMinusNonzeroToOld x).2) = x.val := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  rw [← hFull]
  exact P.extendedMinusCore_old (P.fullMinusNonzeroToOld x)

/-- EXACT plus full-disk core preimage of an arbitrary
old ORIGINAL noncentral open U. It is an OPEN nonzero-t
subtype image of the literal previously built plus sewn
fixed-core preimage of U. -/
theorem OriginalFixedTwoCurvePlumbing.oldSubset_fullPlusPreimage
    (U : Set P.TotalPoints) :
    {x : P.ExtendedPlusCore |
      P.extendedPlusCoreIntoTotal x ∈ P.oldIntoExtended '' U} =
    Subtype.val ''
      (P.fullPlusNonzeroToOld ⁻¹'
        (P.fixedPlusCoreIntoTotal ⁻¹' U) :
        Set {v : P.ExtendedPlusCore // v ∈ P.fullPlusNonzeroSet}) := by
  ext x
  constructor
  · rintro ⟨y,hy,hEq⟩
    have ht : x.1.val ≠ 0 := by
      intro hZero
      have hCentral : P.extendedPlusCoreIntoTotal x =
          Sum.inr (P.centralPlus x.2.val) := by
        unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
        simp only [dif_neg hZero]
      rw [hCentral] at hEq
      exact Sum.inr_ne_inl hEq
    let v : {u : P.ExtendedPlusCore // u ∈ P.fullPlusNonzeroSet} :=
      ⟨x,ht⟩
    have hOld := P.fullPlusNonzero_oldImage v
    rw [hOld] at hEq
    have hyOld : P.fixedPlusCoreIntoTotal
        (P.fullPlusNonzeroToOld v) ∈ U := by
      have hSame : P.fixedPlusCoreIntoTotal
          (P.fullPlusNonzeroToOld v) = y :=
        Sum.inl.inj hEq
      rw [hSame]
      exact hy
    exact ⟨v,hyOld,rfl⟩
  · rintro ⟨v,hU,hV⟩
    have hOld := P.fullPlusNonzero_oldImage v
    refine ⟨P.fixedPlusCoreIntoTotal
      (P.fullPlusNonzeroToOld v),hU,?_⟩
    rw [← hV]
    exact hOld

theorem OriginalFixedTwoCurvePlumbing.oldSubset_fullMinusPreimage
    (U : Set P.TotalPoints) :
    {x : P.ExtendedMinusCore |
      P.extendedMinusCoreIntoTotal x ∈ P.oldIntoExtended '' U} =
    Subtype.val ''
      (P.fullMinusNonzeroToOld ⁻¹'
        (P.fixedMinusCoreIntoTotal ⁻¹' U) :
        Set {v : P.ExtendedMinusCore // v ∈ P.fullMinusNonzeroSet}) := by
  ext x
  constructor
  · rintro ⟨y,hy,hEq⟩
    have ht : x.1.val ≠ 0 := by
      intro hZero
      have hCentral : P.extendedMinusCoreIntoTotal x =
          Sum.inr (P.centralMinus x.2.val) := by
        unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
        simp only [dif_neg hZero]
      rw [hCentral] at hEq
      exact Sum.inr_ne_inl hEq
    let v : {u : P.ExtendedMinusCore // u ∈ P.fullMinusNonzeroSet} :=
      ⟨x,ht⟩
    have hOld := P.fullMinusNonzero_oldImage v
    rw [hOld] at hEq
    have hyOld : P.fixedMinusCoreIntoTotal
        (P.fullMinusNonzeroToOld v) ∈ U := by
      have hSame : P.fixedMinusCoreIntoTotal
          (P.fullMinusNonzeroToOld v) = y :=
        Sum.inl.inj hEq
      rw [hSame]
      exact hy
    exact ⟨v,hyOld,rfl⟩
  · rintro ⟨v,hU,hV⟩
    have hOld := P.fullMinusNonzero_oldImage v
    refine ⟨P.fixedMinusCoreIntoTotal
      (P.fullMinusNonzeroToOld v),hU,?_⟩
    rw [← hV]
    exact hOld

/-- First additional five-source OLD-FAMILY openness test:
arbitrary old U-open subset pulls back OPENLY to the
genuine ORIGINAL positive full-disk fixed curve product. -/
theorem OriginalFixedTwoCurvePlumbing.oldSubset_fullPlusPreimage_isOpen
    (U : Set P.TotalPoints) (hU : IsOpen U) :
    IsOpen {x : P.ExtendedPlusCore |
      P.extendedPlusCoreIntoTotal x ∈ P.oldIntoExtended '' U} := by
  rw [P.oldSubset_fullPlusPreimage U]
  have hOpen :
      IsOpen (P.fullPlusNonzeroToOld ⁻¹'
        (P.fixedPlusCoreIntoTotal ⁻¹' U) :
        Set {v : P.ExtendedPlusCore // v ∈ P.fullPlusNonzeroSet}) :=
    ((hU.preimage P.fixedPlusCoreIntoTotal_continuous).preimage
      P.fullPlusNonzeroToOld_continuous)
  exact P.fullPlusNonzeroSet_isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    _ hOpen

/-- Independent original negative whole-disk core test:
the only preimage points have t≠0 and retain exactly the
OLD negative compact projective-curve sewn point. -/
theorem OriginalFixedTwoCurvePlumbing.oldSubset_fullMinusPreimage_isOpen
    (U : Set P.TotalPoints) (hU : IsOpen U) :
    IsOpen {x : P.ExtendedMinusCore |
      P.extendedMinusCoreIntoTotal x ∈ P.oldIntoExtended '' U} := by
  rw [P.oldSubset_fullMinusPreimage U]
  have hOpen :
      IsOpen (P.fullMinusNonzeroToOld ⁻¹'
        (P.fixedMinusCoreIntoTotal ⁻¹' U) :
        Set {v : P.ExtendedMinusCore // v ∈ P.fullMinusNonzeroSet}) :=
    ((hU.preimage P.fixedMinusCoreIntoTotal_continuous).preimage
      P.fullMinusNonzeroToOld_continuous)
  exact P.fullMinusNonzeroSet_isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    _ hOpen

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
