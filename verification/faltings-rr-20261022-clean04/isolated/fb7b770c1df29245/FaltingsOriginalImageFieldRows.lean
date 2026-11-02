import FaltingsOriginalImageGenericRows
import RequestProject.Faltings.OriginalInsertionLastIntegralSplit

/-! The three literal original integral rows over the fraction field. Their
sections are exactly scalar extensions of the retained integral sections.
This file supplies no original complex-arrow square or metric premise. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped nonZeroDivisors TensorProduct
local macro "fieldMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "fieldActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction

/- The same row, section, and pure-tensor arguments below are checked once with
abstract module types. The concrete rows only instantiate these local helpers. -/
section ScalarExtendedRows

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  [Module.Flat R F]
  {A B D : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]

private def scalarExtendedExactRow (row : ExactRow R A B D) :
    ExactRow F (F ⊗[R] A) (F ⊗[R] B) (F ⊗[R] D) where
  i := row.i.baseChange F
  q := row.q.baseChange F
  injective := Module.Flat.lTensor_preserves_injective_linearMap (M := F)
    row.i row.injective
  surjective := LinearMap.lTensor_surjective F row.surjective
  exact := Module.Flat.lTensor_exact F row.exact

private def scalarExtendedSection (row : ExactRow R A B D) (s : row.Section) :
    (scalarExtendedExactRow (F := F) row).Section := by
  refine ⟨s.val.baseChange F, ?_⟩
  change (row.q.baseChange F).comp (s.val.baseChange F) = LinearMap.id
  rw [← LinearMap.baseChange_comp, s.property, LinearMap.baseChange_id]

private theorem scalarExtendedSplit (row : ExactRow R A B D) (s : row.Section) :
    (scalarExtendedExactRow (F := F) row).split
        (scalarExtendedSection (F := F) row s) =
      genericRowSplit (K := F) (row.split s) := by
  have hpure (k : F) (a : A) (c : D) :
      (scalarExtendedExactRow (F := F) row).split
          (scalarExtendedSection (F := F) row s) (k ⊗ₜ[R] a, k ⊗ₜ[R] c) =
        genericRowSplit (K := F) (row.split s) (k ⊗ₜ[R] a, k ⊗ₜ[R] c) := by
    rw [ExactRow.split_apply]
    change (row.i.baseChange F) (k ⊗ₜ[R] a) +
        (s.val.baseChange F) (k ⊗ₜ[R] c) =
      genericRowSplit (K := F) (row.split s) (k ⊗ₜ[R] a, k ⊗ₜ[R] c)
    rw [genericRowSplit_tmul, ExactRow.split_apply,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, TensorProduct.tmul_add]
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    simpa only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
      LinearMap.inl_apply, TensorProduct.tmul_zero] using hpure k a 0
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply,
      LinearMap.inr_apply, TensorProduct.tmul_zero] using hpure k 0 c

end ScalarExtendedRows

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual first row, with both arrows literally base changed. -/
def originalImageFirstFieldRow :
    ExactRow K (K ⊗[𝓞 K] (HR (baseHom C.f) (twistDown E.ι N) 0)) (K ⊗[𝓞 K] (HR (baseHom C.f) N 0))
      (K ⊗[𝓞 K] (originalImageJ C E N)) := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedExactRow (F := K) (originalImageFirstIntegralRow C E N hN)

def originalImageFirstFieldSection : (originalImageFirstFieldRow C E N hN).Section := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedSection (F := K) (originalImageFirstIntegralRow C E N hN)
    (originalImageFirstIntegralSection C E N hN)

/-- The split is the retained original split, not an independent generic section. -/
theorem originalImageFirstFieldRow_split :
    (originalImageFirstFieldRow C E N hN).split (originalImageFirstFieldSection C E N hN) =
      originalImageFirstGenericSplit C E N hN := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedSplit (F := K) (originalImageFirstIntegralRow C E N hN)
    (originalImageFirstIntegralSection C E N hN)

/-- The actual last row, with both arrows literally base changed. -/
def originalImageLastFieldRow :
    ExactRow K (K ⊗[𝓞 K] (originalLastS C E N hN)) (K ⊗[𝓞 K] (originalLastAf C E N))
      (K ⊗[𝓞 K] (originalLastBf C N)) := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedExactRow (F := K) (originalLastIntegralRow C E N hN)

def originalImageLastFieldSection : (originalImageLastFieldRow C E N hN).Section := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedSection (F := K) (originalLastIntegralRow C E N hN)
    (originalLastIntegralSection C E N hN)

/-- The split is the retained original split, not an independent generic section. -/
theorem originalImageLastFieldRow_split :
    (originalImageLastFieldRow C E N hN).split (originalImageLastFieldSection C E N hN) =
      originalLastGenericSplit C E N hN := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedSplit (F := K) (originalLastIntegralRow C E N hN)
    (originalLastIntegralSection C E N hN)

/-- The exact retained middle section, with its already checked actual Q instances. -/
private def originalImageMiddleIntegralSection :
    (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).Section := by
  letI := (fieldActual% actualMiddleQ_finite) C E N hN
  letI := (fieldActual% actualMiddleQ_projective) C E N hN
  exact ActualRR.actualFreeRowSection (originalImageRestriction C E N)

/-- The actual saturated-image/free-quotient middle row over K. -/
def originalImageMiddleFieldRow :
    ExactRow K (K ⊗[𝓞 K] originalImageJsat C E N)
      (K ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0)
      (K ⊗[𝓞 K] originalImageKfree C E N) := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedExactRow (F := K) (ActualRR.cohomologyFreeRow (originalImageRestriction C E N))

def originalImageMiddleFieldSection : (originalImageMiddleFieldRow C E N).Section := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedSection (F := K) (ActualRR.cohomologyFreeRow (originalImageRestriction C E N))
    (originalImageMiddleIntegralSection C E N hN)

theorem originalImageMiddleFieldRow_split :
    letI := (fieldActual% actualMiddleQ_finite) C E N hN
    letI := (fieldActual% actualMiddleQ_projective) C E N hN
    (originalImageMiddleFieldRow C E N).split (originalImageMiddleFieldSection C E N hN) =
      (fieldMiddle% originalMiddleGenericSplit) C E N hN := by
  letI := (fieldActual% actualMiddleQ_finite) C E N hN
  letI := (fieldActual% actualMiddleQ_projective) C E N hN
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  exact scalarExtendedSplit (F := K) (ActualRR.cohomologyFreeRow (originalImageRestriction C E N))
    (originalImageMiddleIntegralSection C E N hN)

#print axioms originalImageFirstFieldRow_split
#print axioms originalImageLastFieldRow_split
#print axioms originalImageMiddleFieldRow_split
end ArithCoh.Faltings.RiemannRochConstruction
