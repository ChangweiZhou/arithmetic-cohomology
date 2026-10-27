import FaltingsRRActualOriginalComplexImageFrames
import RequestProject.ProjectiveFiniteness.ArithmeticCurve

/-! Source-only last-row application on the SAME original connecting image.
The retained last S frame is the image of the retained middle Kfree frame.
Only the original H1 quotient projections and scalar extension are used. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "lastComplexActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lastComplexKernel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "lastComplexFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

/-- Scalar extension of the existing, fixed middle-Kfree to last-S map. -/
def arithmeticOriginalComplexLastSameImageEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] originalImageKfree C E N) ≃ₗ[ℂ]
      ℂ ⊗[𝓞 K] originalLastS C E N hN :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageKfree C E N)).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _
      ((LinearEquiv.baseChange (𝓞 K) K _ _ (originalLastKfreeRangeEquiv C E N hN)).trans
        (ActualRR.genericActualBoundaryEquiv (originalLastFreeConnecting C E N hN) K))).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalLastS C E N hN)))

/-- Its inclusion is exactly the original connecting arrow modulo H1 torsion. -/
theorem arithmeticOriginalComplexLastSameImageEquiv_projection
    (x : letI : Algebra K ℂ := σ.toAlgebra; letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra; ℂ ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((originalLastS C E N hN).subtype.baseChange ℂ)
      (arithmeticOriginalComplexLastSameImageEquiv C E N hN σ
        (((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) x)) =
      ((originalLastFreeConnecting C E N hN).baseChange ℂ) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
      simp only [LinearMap.baseChange_tmul, arithmeticOriginalComplexLastSameImageEquiv,
        LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearEquiv.baseChange_tmul, originalLastKfreeRangeEquiv_projection,
        ActualRR.genericActualBoundaryEquiv_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
      rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

/-- The actual last saturated image in the original, unquotiented complex H1. -/
def arithmeticOriginalComplexLastSEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] originalLastS C E N hN) ≃ₗ[ℂ]
      LinearMap.range ((originalImageConnecting C E N hN).baseChange ℂ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (arithmeticOriginalComplexLastSameImageEquiv C E N hN σ).symm.trans
    (arithmeticOriginalComplexKFreeEquiv C E N σ hN)

@[simp] theorem arithmeticOriginalComplexLastSEquiv_val
    (x : letI : Algebra K ℂ := σ.toAlgebra; letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra; ℂ ⊗[𝓞 K] originalLastS C E N hN) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (arithmeticOriginalComplexLastSEquiv C E N hN σ x).val =
      (arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).symm
        (((originalLastS C E N hN).subtype.baseChange ℂ) x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨y, rfl⟩ := (arithmeticOriginalComplexLastSameImageEquiv C E N hN σ).surjective x
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective ℂ
    (ActualRR.toIntegralH1Free_surjective (originalImageRestriction C E N)) y
  change (arithmeticOriginalComplexKFreeEquiv C E N σ hN
    ((arithmeticOriginalComplexLastSameImageEquiv C E N hN σ).symm
      (arithmeticOriginalComplexLastSameImageEquiv C E N hN σ _))).val = _
  rw [← LinearMap.baseChange_eq_ltensor]
  rw [LinearEquiv.symm_apply_apply, arithmeticOriginalComplexKFreeEquiv_projection,
    arithmeticOriginalComplexLastSameImageEquiv_projection]
  apply (arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).injective
  rw [LinearEquiv.apply_symm_apply, arithmeticOriginalComplexH1FreeEquiv_projection]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

/-- The last scalar now lives in the SAME actual connecting image as the
middle scalar. All endpoint bases are original H1 bases via the actual quotient
projection; the target image frame comes from the same middle Kfree basis. -/
def arithmeticOriginalLastImageRowScalar_baseChange :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  letI := (lastComplexActual% actualMiddleQ_finite) C E N hN
  letI := (lastComplexActual% actualMiddleQ_projective) C E N hN
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 1) :=
    ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C _ (ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
      (locallyRankOne_twistDown E.ι N E.cartier hN)) 1
  letI : Module.Finite (𝓞 K) (HR (baseHom C.f) N 1) :=
    ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C _ (ArithCoh.SerreLambda.localFrames_of_locallyRankOne _ hN) 1
  let δ := (originalImageConnecting C E N hN).baseChange ℂ
  let h := (originalImageInclusion C E N 1).baseChange ℂ
  let hδh := Module.Flat.lTensor_exact ℂ ((lastComplexKernel% originalLastH1_exact) C E N hN)
  let hh := LinearMap.lTensor_surjective ℂ ((lastComplexKernel% originalLastH1_surjective) C E N hN)
  let P := originalImageLastFieldRow C E N hN
  let s := originalImageLastFieldSection C E N hN
  let Q := lastImageRow δ h hδh hh
  let eS := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalLastS C E N hN)).trans
      (arithmeticOriginalComplexLastSEquiv C E N hN σ)
  let eA := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalLastAf C E N)).trans
      (arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).symm
  let eB := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalLastBf C N)).trans
      (arithmeticOriginalComplexH1FreeEquiv C N σ).symm
  have si : Q.i.comp eS.toLinearMap = eA.toLinearMap.comp (P.i.baseChange ℂ) := by
    apply LinearMap.ext
    intro x
    change (arithmeticOriginalComplexLastSEquiv C E N hN σ
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalLastS C E N hN)) x)).val = _
    rw [arithmeticOriginalComplexLastSEquiv_val]
    apply congrArg (arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).symm
    exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ) (originalLastIntegralRow C E N hN).i) x
  have sq : Q.q.comp eA.toLinearMap = eB.toLinearMap.comp (P.q.baseChange ℂ) := by
    apply LinearMap.ext
    intro x
    apply (arithmeticOriginalComplexH1FreeEquiv C N σ).injective
    change (arithmeticOriginalComplexH1FreeEquiv C N σ)
        (h ((arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).symm
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange
            (𝓞 K) K ℂ ℂ (originalLastAf C E N)) x))) = _
    have hsq := LinearMap.congr_fun (arithmeticOriginalComplexH1FreeArrow_square C E N σ)
      ((arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).symm
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange
          (𝓞 K) K ℂ ℂ (originalLastAf C E N)) x))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at hsq
    rw [← hsq]
    change _ = (arithmeticOriginalComplexH1FreeEquiv C N σ)
      ((arithmeticOriginalComplexH1FreeEquiv C N σ).symm
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange
          (𝓞 K) K ℂ ℂ (originalLastBf C N)) ((P.q.baseChange ℂ) x)))
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ) (originalLastIntegralRow C E N hN).q) x
  imageDensity_rowScalar_baseChange P s Q eS eA eB si sq
    ((lastComplexFrame% originalLastSbasis) C E N hN)
    ((lastComplexFrame% originalLastAfbasis) C E N hN)
    ((lastComplexFrame% originalLastBfbasis) C N hN)
    ((lastComplexFrame% originalLast_rank) C E N hN)
end ArithCoh.Faltings.RiemannRochConstruction
