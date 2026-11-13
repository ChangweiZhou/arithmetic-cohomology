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
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

/-- Scalar extension of the retained saturation inclusion. -/
def arithmeticOriginalComplexBoundaryEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] originalImageJ C E N) ≃ₗ[ℂ]
      ℂ ⊗[𝓞 K] originalImageJsat C E N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageJ C E N)).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _
      (ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalImageJsat C E N)))

@[simp] theorem arithmeticOriginalComplexBoundaryEquiv_tmul
    (z : ℂ) (x : originalImageJ C E N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    arithmeticOriginalComplexBoundaryEquiv C E N σ (z ⊗ₜ[𝓞 K] x) =
      z ⊗ₜ[𝓞 K] ActualRR.actualBoundaryInclusion (originalImageRestriction C E N) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [arithmeticOriginalComplexBoundaryEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul, ActualRR.genericActualBoundaryEquiv_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- The SAME saturated first image, as a subspace of the original complex Q. -/
def arithmeticOriginalComplexJSatEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] originalImageJsat C E N) ≃ₗ[ℂ]
      LinearMap.range ((originalImageRestriction C E N).baseChange ℂ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (arithmeticOriginalComplexBoundaryEquiv C E N σ).symm.trans
    (complexImageJ% C E N σ)

@[simp] theorem arithmeticOriginalComplexJSatEquiv_val
    (x : letI : Algebra K ℂ := σ.toAlgebra; letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra; ℂ ⊗[𝓞 K] originalImageJsat C E N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (arithmeticOriginalComplexJSatEquiv C E N σ x).val =
      ((originalImageJsat C E N).subtype.baseChange ℂ) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LinearMap.range ((originalImageJsat C E N).subtype.baseChange ℂ) =
      LinearMap.range ((originalImageRestriction C E N).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← arithmeticOriginalComplexJSatEquiv_val C E N σ y]
    exact (arithmeticOriginalComplexJSatEquiv C E N σ y).2
  · intro hx
    refine ⟨(arithmeticOriginalComplexJSatEquiv C E N σ).symm ⟨x, hx⟩, ?_⟩
    rw [← arithmeticOriginalComplexJSatEquiv_val (K := K), LinearEquiv.apply_symm_apply]

private theorem arithmeticOriginalComplexKFree_ker (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LinearMap.ker ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) =
      LinearMap.ker ((originalImageConnecting C E N hN).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  have hs := Module.Flat.lTensor_exact ℂ
    (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).exact
  have hd := Module.Flat.lTensor_exact ℂ
    ((complexImageActual% actualMiddle_restriction_connecting_exact) C E N hN)
  rw [LinearMap.exact_iff] at hs hd
  have hs' : LinearMap.ker (LinearMap.lTensor ℂ
      (ActualRR.toIntegralH1Free (originalImageRestriction C E N))) =
      LinearMap.range (LinearMap.lTensor ℂ (originalImageJsat C E N).subtype) := hs
  have hd' : LinearMap.ker (LinearMap.lTensor ℂ (originalImageConnecting C E N hN)) =
      LinearMap.range (LinearMap.lTensor ℂ (originalImageRestriction C E N)) := hd
  have hr := arithmeticOriginalComplexJSat_range C E N σ
  ext x
  have hx := congrArg (x ∈ ·) hr
  simp only [LinearMap.mem_range, LinearMap.baseChange_eq_ltensor] at hx
  simp only [LinearMap.mem_ker]
  rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor,
    ← LinearMap.mem_ker, ← LinearMap.mem_ker, hs', hd', LinearMap.mem_range,
    LinearMap.mem_range]
  exact Iff.of_eq hx

/-- The retained Kfree quotient in the original complex connecting image. -/
def arithmeticOriginalComplexKFreeEquiv (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] originalImageKfree C E N) ≃ₗ[ℂ]
      LinearMap.range ((originalImageConnecting C E N hN).baseChange ℂ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (LinearMap.quotKerEquivOfSurjective
    ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) (LinearMap.lTensor_surjective ℂ
      (ActualRR.toIntegralH1Free_surjective (originalImageRestriction C E N)))).symm.trans
    ((Submodule.quotEquivOfEq _ _ (arithmeticOriginalComplexKFree_ker C E N σ hN)).trans
      ((originalImageConnecting C E N hN).baseChange ℂ).quotKerEquivRange)

@[simp] theorem arithmeticOriginalComplexKFreeEquiv_projection
    (hN : LocallyRankOne N)
    (x : letI : Algebra K ℂ := σ.toAlgebra; letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra; ℂ ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (arithmeticOriginalComplexKFreeEquiv C E N σ hN
      (((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) x)).val =
      ((originalImageConnecting C E N hN).baseChange ℂ) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [arithmeticOriginalComplexKFreeEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- The original H1 quotient projection, scalar extended by the fixed σ. -/
def arithmeticOriginalComplexH1FreeEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) N 1) ≃ₗ[ℂ]
      ℂ ⊗[𝓞 K] (HR (baseHom C.f) N 1 ⧸
        Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) N 1)).symm.trans
    ((LinearEquiv.baseChange K ℂ _ _ (originalH1FreeGenericEquiv C N)).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ _))

@[simp] theorem arithmeticOriginalComplexH1FreeEquiv_projection
    (x : letI : Algebra K ℂ := σ.toAlgebra; letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra; ℂ ⊗[𝓞 K] HR (baseHom C.f) N 1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    arithmeticOriginalComplexH1FreeEquiv C N σ x =
      ((Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1)).mkQ.baseChange ℂ) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((originalLastFreeArrow C E N).baseChange ℂ).comp
      (arithmeticOriginalComplexH1FreeEquiv C (twistDown E.ι N) σ).toLinearMap =
    (arithmeticOriginalComplexH1FreeEquiv C N σ).toLinearMap.comp
      ((originalImageInclusion C E N 1).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext x
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    arithmeticOriginalComplexH1FreeEquiv_projection, LinearMap.baseChange_tmul]
  rfl

/-- The exact middle-row scalar application on its actual complex image
spaces. Its three frames are the retained original frames under these maps. -/
def arithmeticOriginalMiddleImageRowScalar_baseChange (hN : LocallyRankOne N) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  letI := (complexImageActual% actualMiddleQ_finite) C E N hN
  letI := (complexImageActual% actualMiddleQ_projective) C E N hN
  let q := (originalImageRestriction C E N).baseChange ℂ
  let δ := (originalImageConnecting C E N hN).baseChange ℂ
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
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
    apply LinearMap.ext
    intro y
    change (arithmeticOriginalComplexJSatEquiv C E N σ
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalImageJsat C E N)) y)).val = eQ ((P.i.baseChange ℂ) y)
    rw [arithmeticOriginalComplexJSatEquiv_val]
    exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ)
      (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).i) y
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
    have ht' : (TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) K ℂ ℂ (originalImageKfree C E N)) ((P.q.baseChange ℂ) x) =
        ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange ℂ) (eQ x) :=
      ht.symm
    rw [ht', arithmeticOriginalComplexKFreeEquiv_projection]
  imageDensity_rowScalar_baseChange P s Q eJ eQ eV si sq
    ((remainingMiddle% originalMiddleJbasis) C E N hN)
    ((remainingMiddle% originalMiddleQbasis) C E N hN)
    ((remainingMiddle% originalMiddleKbasis) C E N hN)
    ((remainingMiddle% originalMiddle_rank) C E N hN)
end ArithCoh.Faltings.RiemannRochConstruction
