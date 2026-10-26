import FaltingsRRActualOriginalFirstRowScalar
import FaltingsRRActualOriginalRemainingRowScalars
import RequestProject.Faltings.OriginalInsertionLastBoundaryCoordinates
import RequestProject.Faltings.OriginalH1FreeGenericCoordinates

/-! Source-only actual common-image coordinates for the three retained rows.
All maps below are the original inclusion, quotient or connecting map, with
scalar extension at σ. No image-frame compatibility is an input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "complexImageJ%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualOriginalFirstRowScalar
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalComplexImageJ)
local macro "complexImageActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "complexImageLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "remainingMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local instance : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ

/-- Scalar extension of the retained saturation inclusion. -/
def arithmeticOriginalComplexBoundaryEquiv :
    (ℂ ⊗[𝓞 K] originalImageJ C E N) ≃ₗ[ℂ]
      ℂ ⊗[𝓞 K] originalImageJsat C E N :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageJ C E N)).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _
      (ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalImageJsat C E N)))

@[simp] theorem arithmeticOriginalComplexBoundaryEquiv_tmul
    (z : ℂ) (x : originalImageJ C E N) :
    arithmeticOriginalComplexBoundaryEquiv C E N σ (z ⊗ₜ[𝓞 K] x) =
      z ⊗ₜ[𝓞 K] ActualRR.actualBoundaryInclusion (originalImageRestriction C E N) x := by
  simp only [arithmeticOriginalComplexBoundaryEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, ActualRR.genericActualBoundaryEquiv_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- The SAME saturated first image, as a subspace of the original complex Q. -/
def arithmeticOriginalComplexJSatEquiv :
    (ℂ ⊗[𝓞 K] originalImageJsat C E N) ≃ₗ[ℂ]
      LinearMap.range ((originalImageRestriction C E N).baseChange ℂ) :=
  (arithmeticOriginalComplexBoundaryEquiv C E N σ).symm.trans
    (complexImageJ% C E N σ)

@[simp] theorem arithmeticOriginalComplexJSatEquiv_val
    (x : ℂ ⊗[𝓞 K] originalImageJsat C E N) :
    (arithmeticOriginalComplexJSatEquiv C E N σ x).val =
      ((originalImageJsat C E N).subtype.baseChange ℂ) x := by
  obtain ⟨x, rfl⟩ := (arithmeticOriginalComplexBoundaryEquiv C E N σ).surjective x
  change ((originalImageJ C E N).subtype.baseChange ℂ)
    ((arithmeticOriginalComplexBoundaryEquiv C E N σ).symm
      (arithmeticOriginalComplexBoundaryEquiv C E N σ x)) = _
  rw [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
      rw [arithmeticOriginalComplexBoundaryEquiv_tmul]
      rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

private theorem arithmeticOriginalComplexJSat_range :
    LinearMap.range ((originalImageJsat C E N).subtype.baseChange ℂ) =
      LinearMap.range ((originalImageRestriction C E N).baseChange ℂ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← arithmeticOriginalComplexJSatEquiv_val C E N σ y]
    exact (arithmeticOriginalComplexJSatEquiv C E N σ y).2
  · intro hx
    refine ⟨(arithmeticOriginalComplexJSatEquiv C E N σ).symm ⟨x, hx⟩, ?_⟩
    rw [← arithmeticOriginalComplexJSatEquiv_val, LinearEquiv.apply_symm_apply]

private theorem arithmeticOriginalComplexKFree_ker (hN : LocallyRankOne N) :
    LinearMap.ker ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) =
      LinearMap.ker ((originalImageConnecting C E N hN).baseChange ℂ) := by
  have hs := Module.Flat.lTensor_exact ℂ
    (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).exact
  have hd := Module.Flat.lTensor_exact ℂ
    ((complexImageActual% actualMiddle_restriction_connecting_exact) C E N hN)
  rw [LinearMap.exact_iff] at hs hd
  rw [hs, hd, arithmeticOriginalComplexJSat_range C E N σ]

/-- The retained Kfree quotient in the original complex connecting image. -/
def arithmeticOriginalComplexKFreeEquiv (hN : LocallyRankOne N) :
    (ℂ ⊗[𝓞 K] originalImageKfree C E N) ≃ₗ[ℂ]
      LinearMap.range ((originalImageConnecting C E N hN).baseChange ℂ) :=
  (((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ).
    quotKerEquivOfSurjective (LinearMap.lTensor_surjective ℂ
      (ActualRR.toIntegralH1Free_surjective (originalImageRestriction C E N)))).symm.trans
    ((Submodule.quotEquivOfEq _ _ (arithmeticOriginalComplexKFree_ker C E N σ hN)).trans
      ((originalImageConnecting C E N hN).baseChange ℂ).quotKerEquivRange)

@[simp] theorem arithmeticOriginalComplexKFreeEquiv_projection
    (hN : LocallyRankOne N)
    (x : ℂ ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    (arithmeticOriginalComplexKFreeEquiv C E N σ hN
      (((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) x)).val =
      ((originalImageConnecting C E N hN).baseChange ℂ) x := by
  simp only [arithmeticOriginalComplexKFreeEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- The original H1 quotient projection, scalar extended by the fixed σ. -/
def arithmeticOriginalComplexH1FreeEquiv :
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) N 1) ≃ₗ[ℂ]
      ℂ ⊗[𝓞 K] (HR (baseHom C.f) N 1 ⧸
        Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1)) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) N 1)).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _ (originalH1FreeGenericEquiv C N)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ _))

@[simp] theorem arithmeticOriginalComplexH1FreeEquiv_projection
    (x : ℂ ⊗[𝓞 K] HR (baseHom C.f) N 1) :
    arithmeticOriginalComplexH1FreeEquiv C N σ x =
      ((Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1)).mkQ.baseChange ℂ) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
      simp only [arithmeticOriginalComplexH1FreeEquiv, LinearEquiv.trans_apply,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearEquiv.baseChange_tmul, originalH1FreeGenericEquiv_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.baseChange_tmul, one_smul]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- The integral original last arrow square. This fixes the H1 frame transport
before any exterior determinant or norm is evaluated. -/
theorem arithmeticOriginalComplexH1FreeArrow_square :
    ((originalLastFreeArrow C E N).baseChange ℂ).comp
      (arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).toLinearMap =
    (arithmeticOriginalComplexH1FreeEquiv C N σ).toLinearMap.comp
      ((originalImageInclusion C E N 1).baseChange ℂ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    arithmeticOriginalComplexH1FreeEquiv_projection]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

/-- The exact middle-row scalar application on its actual complex image
spaces. Its three frames are the retained original frames under these maps. -/
def arithmeticOriginalMiddleImageRowScalar_baseChange (hN : LocallyRankOne N) :=
  letI := (complexImageActual% actualMiddleQ_finite) C E N hN
  letI := (complexImageActual% actualMiddleQ_projective) C E N hN
  let q := (originalImageRestriction C E N).baseChange ℂ
  let δ := (originalImageConnecting C E N hN).baseChange ℂ
  let hqδ := Module.Flat.lTensor_exact ℂ
    ((complexImageActual% actualMiddle_restriction_connecting_exact) C E N hN)
  let P := originalImageMiddleFieldRow C E N
  let s := originalImageMiddleFieldSection C E N hN
  let Q := middleImageRow q δ hqδ
  let eJ := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageJsat C E N)).trans
      (arithmeticOriginalComplexJSatEquiv C E N σ)
  let eQ := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) (restrictQuot E.ι N) 0)
  let eV := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageKfree C E N)).trans
      (arithmeticOriginalComplexKFreeEquiv C E N σ hN)
  have si : Q.i.comp eJ.toLinearMap = eQ.toLinearMap.comp (P.i.baseChange ℂ) := by
    ext z x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, arithmeticOriginalComplexJSatEquiv_val]
    exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ)
      (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).i) (z ⊗ₜ[K] x)
  have sq : Q.q.comp eQ.toLinearMap = eV.toLinearMap.comp (P.q.baseChange ℂ) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change δ (eQ x) = (arithmeticOriginalComplexKFreeEquiv C E N σ hN
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalImageKfree C E N)) ((P.q.baseChange ℂ) x))).val
    have ht := LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ)
      (ActualRR.toIntegralH1Free (originalImageRestriction C E N))) x
    rw [← ht, arithmeticOriginalComplexKFreeEquiv_projection]
  imageDensity_rowScalar_baseChange P s Q eJ eQ eV si sq
    ((remainingMiddle% originalMiddleJbasis) C E N hN)
    ((remainingMiddle% originalMiddleQbasis) C E N hN)
    ((remainingMiddle% originalMiddleKbasis) C E N hN)
    ((remainingMiddle% originalMiddle_rank) C E N hN)
end ArithCoh.Faltings.RiemannRochConstruction
