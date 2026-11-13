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
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The actual first row, with both arrows literally base changed. -/
def originalImageFirstFieldRow :
    ExactRow K (K ⊗[𝓞 K] (HR (baseHom C.f) (twistDown E.ι N) 0)) (K ⊗[𝓞 K] (HR (baseHom C.f) N 0))
      (K ⊗[𝓞 K] (originalImageJ C E N)) where
  i := (originalImageFirstIntegralRow C E N hN).i.baseChange K
  q := (originalImageFirstIntegralRow C E N hN).q.baseChange K
  injective := by
    letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := K)
      (originalImageFirstIntegralRow C E N hN).i (originalImageFirstIntegralRow C E N hN).injective
  surjective := LinearMap.lTensor_surjective K (originalImageFirstIntegralRow C E N hN).surjective
  exact := by
    letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    exact Module.Flat.lTensor_exact K (originalImageFirstIntegralRow C E N hN).exact

def originalImageFirstFieldSection : (originalImageFirstFieldRow C E N hN).Section := by
  refine ⟨(originalImageFirstIntegralSection C E N hN).val.baseChange K, ?_⟩
  change ((originalImageFirstIntegralRow C E N hN).q.baseChange K).comp
    ((originalImageFirstIntegralSection C E N hN).val.baseChange K) = LinearMap.id
  rw [← LinearMap.baseChange_comp, (originalImageFirstIntegralSection C E N hN).property,
    LinearMap.baseChange_id]

/-- The split is the retained original split, not an independent generic section. -/
theorem originalImageFirstFieldRow_split :
    (originalImageFirstFieldRow C E N hN).split (originalImageFirstFieldSection C E N hN) =
      originalImageFirstGenericSplit C E N hN := by
  have hpure (k : K) (a : HR (baseHom C.f) (twistDown E.ι N) 0) (c : originalImageJ C E N) :
      (originalImageFirstFieldRow C E N hN).split (originalImageFirstFieldSection C E N hN)
          (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c) =
        originalImageFirstGenericSplit C E N hN (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c) := by
    rw [ExactRow.split_apply]
    change ((originalImageFirstIntegralRow C E N hN).i.baseChange K) (k ⊗ₜ[𝓞 K] a) +
        ((originalImageFirstIntegralSection C E N hN).val.baseChange K) (k ⊗ₜ[𝓞 K] c) =
      genericRowSplit (K := K) ((originalImageFirstIntegralRow C E N hN).split (originalImageFirstIntegralSection C E N hN))
        (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c)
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

/-- The actual last row, with both arrows literally base changed. -/
def originalImageLastFieldRow :
    ExactRow K (K ⊗[𝓞 K] (originalLastS C E N hN)) (K ⊗[𝓞 K] (originalLastAf C E N))
      (K ⊗[𝓞 K] (originalLastBf C N)) where
  i := (originalLastIntegralRow C E N hN).i.baseChange K
  q := (originalLastIntegralRow C E N hN).q.baseChange K
  injective := by
    letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := K)
      (originalLastIntegralRow C E N hN).i (originalLastIntegralRow C E N hN).injective
  surjective := LinearMap.lTensor_surjective K (originalLastIntegralRow C E N hN).surjective
  exact := by
    letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    exact Module.Flat.lTensor_exact K (originalLastIntegralRow C E N hN).exact

def originalImageLastFieldSection : (originalImageLastFieldRow C E N hN).Section := by
  refine ⟨(originalLastIntegralSection C E N hN).val.baseChange K, ?_⟩
  change ((originalLastIntegralRow C E N hN).q.baseChange K).comp
    ((originalLastIntegralSection C E N hN).val.baseChange K) = LinearMap.id
  rw [← LinearMap.baseChange_comp, (originalLastIntegralSection C E N hN).property,
    LinearMap.baseChange_id]

/-- The split is the retained original split, not an independent generic section. -/
theorem originalImageLastFieldRow_split :
    (originalImageLastFieldRow C E N hN).split (originalImageLastFieldSection C E N hN) =
      originalLastGenericSplit C E N hN := by
  have hpure (k : K) (a : originalLastS C E N hN) (c : originalLastBf C N) :
      (originalImageLastFieldRow C E N hN).split (originalImageLastFieldSection C E N hN)
          (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c) =
        originalLastGenericSplit C E N hN (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c) := by
    rw [ExactRow.split_apply]
    change ((originalLastIntegralRow C E N hN).i.baseChange K) (k ⊗ₜ[𝓞 K] a) +
        ((originalLastIntegralSection C E N hN).val.baseChange K) (k ⊗ₜ[𝓞 K] c) =
      genericRowSplit (K := K) ((originalLastIntegralRow C E N hN).split (originalLastIntegralSection C E N hN))
        (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c)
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
      (K ⊗[𝓞 K] originalImageKfree C E N) where
  i := (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).i.baseChange K
  q := (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).q.baseChange K
  injective := by
    letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := K)
      (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).i
      (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).injective
  surjective := LinearMap.lTensor_surjective K
    (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).surjective
  exact := by
    letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
    exact Module.Flat.lTensor_exact K
      (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).exact

def originalImageMiddleFieldSection : (originalImageMiddleFieldRow C E N).Section := by
  refine ⟨(originalImageMiddleIntegralSection C E N hN).val.baseChange K, ?_⟩
  change ((ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).q.baseChange K).comp
    ((originalImageMiddleIntegralSection C E N hN).val.baseChange K) = LinearMap.id
  rw [← LinearMap.baseChange_comp, (originalImageMiddleIntegralSection C E N hN).property,
    LinearMap.baseChange_id]

theorem originalImageMiddleFieldRow_split :
    letI := (fieldActual% actualMiddleQ_finite) C E N hN
    letI := (fieldActual% actualMiddleQ_projective) C E N hN
    (originalImageMiddleFieldRow C E N).split (originalImageMiddleFieldSection C E N hN) =
      (fieldMiddle% originalMiddleGenericSplit) C E N hN := by
  letI := (fieldActual% actualMiddleQ_finite) C E N hN
  letI := (fieldActual% actualMiddleQ_projective) C E N hN
  have hpure (k : K) (a : originalImageJsat C E N) (c : originalImageKfree C E N) :
      (originalImageMiddleFieldRow C E N).split (originalImageMiddleFieldSection C E N hN)
          (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c) =
        (fieldMiddle% originalMiddleGenericSplit) C E N hN
          (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c) := by
    rw [ExactRow.split_apply]
    change ((ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).i.baseChange K)
        (k ⊗ₜ[𝓞 K] a) +
        ((originalImageMiddleIntegralSection C E N hN).val.baseChange K) (k ⊗ₜ[𝓞 K] c) =
      genericRowSplit (K := K)
        ((ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).split
          (originalImageMiddleIntegralSection C E N hN))
        (k ⊗ₜ[𝓞 K] a, k ⊗ₜ[𝓞 K] c)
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

#print axioms originalImageFirstFieldRow_split
#print axioms originalImageLastFieldRow_split
#print axioms originalImageMiddleFieldRow_split
end ArithCoh.Faltings.RiemannRochConstruction
