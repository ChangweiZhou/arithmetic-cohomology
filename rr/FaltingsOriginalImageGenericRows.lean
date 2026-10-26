import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import RequestProject.Faltings.ActualArithmeticChiGenericBoundary
import RequestProject.DRR.Divisor.SheafLinearH0ExactLESCompatible

/-! CHECKED COMPONENT SOURCE: the literal generic image coordinates for the original
horizontal insertion. The original middle-row q and connecting morphism are
reused from their checked owners. No image, determinant or norm compatibility
is a hypothesis. Whole-source current362 and importing audit363 passed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped nonZeroDivisors TensorProduct
local macro "imageMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "imageMiddleActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

abbrev originalImageRestriction :=
  (imageMiddleDiagnostic% originalInsertionRestriction) C E N 0
abbrev originalImageConnecting :=
  (imageMiddleActual% actualMiddleConnecting) C E N hN
abbrev originalImageJ := LinearMap.range (originalImageRestriction C E N)
abbrev originalImageJsat := ActualRR.saturatedBoundaries (originalImageRestriction C E N)
abbrev originalImageKfree := ActualRR.integralH1Free (originalImageRestriction C E N)
abbrev originalImageGenericJ := LinearMap.range ((originalImageRestriction C E N).baseChange K)
abbrev originalImageGenericT := LinearMap.range ((originalImageConnecting C E N hN).baseChange K)

private theorem originalImageTensorRange_mem
    (x : K ⊗[𝓞 K] originalImageJ C E N) :
    ((originalImageJ C E N).subtype.baseChange K) x ∈ originalImageGenericJ C E N := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul k x =>
    obtain ⟨y, hy⟩ := x.2
    refine ⟨k ⊗ₜ[𝓞 K] y, ?_⟩
    simp only [LinearMap.baseChange_tmul]
    exact congrArg (fun z => k ⊗ₜ[𝓞 K] z) hy
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simpa only [map_add, ha, hb]⟩

private def originalImageTensorRangeMap :
    (K ⊗[𝓞 K] originalImageJ C E N) →ₗ[K] originalImageGenericJ C E N :=
  ((originalImageJ C E N).subtype.baseChange K).codRestrict _
    (originalImageTensorRange_mem C E N)

private theorem originalImageTensorRangeMap_injective :
    Function.Injective (originalImageTensorRangeMap C E N) := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  intro x y h
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := K)
    (originalImageJ C E N).subtype Subtype.val_injective
  exact hi (congrArg Subtype.val h)

private theorem originalImageTensorRangeMap_surjective :
    Function.Surjective (originalImageTensorRangeMap C E N) := by
  intro x
  obtain ⟨y, hy⟩ := x.2
  refine ⟨((originalImageRestriction C E N).rangeRestrict.baseChange K) y, ?_⟩
  apply Subtype.ext
  change ((originalImageJ C E N).subtype.baseChange K)
      (((originalImageRestriction C E N).rangeRestrict.baseChange K) y) = x.val
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  exact hy

/-- The map is induced by the actual image inclusion, not by rank matching. -/
def originalImageTensorRangeEquiv :
    (K ⊗[𝓞 K] originalImageJ C E N) ≃ₗ[K] originalImageGenericJ C E N :=
  LinearEquiv.ofBijective (originalImageTensorRangeMap C E N)
    ⟨originalImageTensorRangeMap_injective C E N,
      originalImageTensorRangeMap_surjective C E N⟩

@[simp] theorem originalImageTensorRangeEquiv_val
    (x : K ⊗[𝓞 K] originalImageJ C E N) :
    (originalImageTensorRangeEquiv C E N x).val =
      ((originalImageJ C E N).subtype.baseChange K) x := rfl

/-- Saturation changes the integral lattice but not this canonical generic image. -/
def originalImageGenericJSatEquiv :
    (K ⊗[𝓞 K] originalImageJsat C E N) ≃ₗ[K] originalImageGenericJ C E N :=
  (ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K).symm.trans
    (originalImageTensorRangeEquiv C E N)

@[simp] theorem originalImageGenericJSatEquiv_val
    (x : K ⊗[𝓞 K] originalImageJsat C E N) :
    (originalImageGenericJSatEquiv C E N x).val =
      ((originalImageJsat C E N).subtype.baseChange K) x := by
  let e := ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K
  obtain ⟨y, rfl⟩ := e.surjective x
  change ((originalImageJ C E N).subtype.baseChange K) (e.symm (e y)) = _
  rw [LinearEquiv.symm_apply_apply]
  change ((originalImageJ C E N).subtype.baseChange K) y =
    ((originalImageJsat C E N).subtype.baseChange K)
      ((ActualRR.actualBoundaryInclusion (originalImageRestriction C E N)).baseChange K y)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl

private theorem originalImageGenericJSat_range :
    LinearMap.range ((originalImageJsat C E N).subtype.baseChange K) =
      originalImageGenericJ C E N := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← originalImageGenericJSatEquiv_val C E N y]
    exact (originalImageGenericJSatEquiv C E N y).2
  · intro hx
    refine ⟨(originalImageGenericJSatEquiv C E N).symm ⟨x, hx⟩, ?_⟩
    rw [← originalImageGenericJSatEquiv_val, LinearEquiv.apply_symm_apply]

private theorem originalImageGenericFreeProjection_surjective :
    Function.Surjective
      ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange K) :=
  LinearMap.lTensor_surjective K
    (ActualRR.toIntegralH1Free_surjective (originalImageRestriction C E N))

/-- Both kernels are the actual generic image of the original restriction q.
The equality is proved using flatness and the canonical saturation inclusion. -/
private theorem originalImageGenericFreeProjection_ker :
    LinearMap.ker ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange K) =
      LinearMap.ker ((originalImageConnecting C E N hN).baseChange K) := by
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  have hs := Module.Flat.lTensor_exact K
    (ActualRR.cohomologyFreeRow (originalImageRestriction C E N)).exact
  have hd := Module.Flat.lTensor_exact K
    ((imageMiddleActual% actualMiddle_restriction_connecting_exact) C E N hN)
  have hs' : Function.Exact ((originalImageJsat C E N).subtype.baseChange K)
      ((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange K) := hs
  have hd' : Function.Exact ((originalImageRestriction C E N).baseChange K)
      ((originalImageConnecting C E N hN).baseChange K) := hd
  rw [LinearMap.exact_iff] at hs' hd'
  rw [hs', hd', originalImageGenericJSat_range]

/-- The free middle-row quotient maps to the actual generic connecting image.
Only the fraction-field extension removes its original torsion. -/
def originalImageGenericKFreeEquiv :
    (K ⊗[𝓞 K] originalImageKfree C E N) ≃ₗ[K] originalImageGenericT C E N hN :=
  (((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange K).quotKerEquivOfSurjective (originalImageGenericFreeProjection_surjective C E N)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (originalImageGenericFreeProjection_ker C E N hN)).trans
        ((originalImageConnecting C E N hN).baseChange K).quotKerEquivRange)

/-- This square fixes the quotient map as well as the target image inclusion. -/
@[simp] theorem originalImageGenericKFreeEquiv_projection
    (x : K ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    (originalImageGenericKFreeEquiv C E N hN
      (((ActualRR.toIntegralH1Free (originalImageRestriction C E N)).baseChange K) x)).val =
      ((originalImageConnecting C E N hN).baseChange K) x := by
  simp only [originalImageGenericKFreeEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- The original cohomological inclusion, with the checked sequence owner. -/
def originalImageInclusion (i : ℕ) :
    HR (baseHom C.f) (twistDown E.ι N) i →ₗ[𝓞 K] HR (baseHom C.f) N i :=
  H'mapR (baseAction (baseHom C.f) (twistDown E.ι N))
    (baseAction (baseHom C.f) N)
    ((imageMiddleDiagnostic% originalInsertionAbelianSequence) C E N).f
    ((imageMiddleActual% actualMiddleInclusion_comm) C E N) i ⊤

include hN in
private theorem originalImageH0_injective :
    Function.Injective (originalImageInclusion C E N 0) :=
  H'mapR_f_zero_injective ((imageMiddleActual% actualMiddleSequence_exact) C E N hN)
    _ _ ((imageMiddleActual% actualMiddleInclusion_comm) C E N) ⊤

include hN in
private theorem originalImageH0_exact :
    Function.Exact (originalImageInclusion C E N 0) (originalImageRestriction C E N) :=
  LinearMap.exact_iff.mpr
    (range_H'mapR_f_eq_ker_H'mapR_g
      ((imageMiddleActual% actualMiddleSequence_exact) C E N hN) _ _ _
      ((imageMiddleActual% actualMiddleInclusion_comm) C E N)
      ((imageMiddleDiagnostic% originalInsertionRestriction_comm) C E N) 0 ⊤).symm

include hN in
private def originalImageH0KernelMap :
    HR (baseHom C.f) (twistDown E.ι N) 0 →ₗ[𝓞 K]
      LinearMap.ker (originalImageRestriction C E N) :=
  (originalImageInclusion C E N 0).codRestrict _
    (fun x => (originalImageH0_exact C E N hN).apply_apply_eq_zero x)

include hN in
/-- The first-row kernel identification uses the literal H0 inclusion. -/
def originalImageH0KernelEquiv :
    HR (baseHom C.f) (twistDown E.ι N) 0 ≃ₗ[𝓞 K]
      LinearMap.ker (originalImageRestriction C E N) :=
  LinearEquiv.ofBijective (originalImageH0KernelMap C E N hN) ⟨by
    intro x y h
    exact originalImageH0_injective C E N hN (congrArg Subtype.val h), by
    intro y
    obtain ⟨x, hx⟩ := (originalImageH0_exact C E N hN y).mp y.2
    exact ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem originalImageH0KernelEquiv_val
    (x : HR (baseHom C.f) (twistDown E.ι N) 0) :
    (originalImageH0KernelEquiv C E N hN x).val =
      originalImageInclusion C E N 0 x := rfl

include hN in
/-- The first integral row retains the original H0 carriers and maps. -/
def originalImageFirstIntegralRow :
    ExactRow (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 0)
      (HR (baseHom C.f) N 0) (originalImageJ C E N) where
  i := originalImageInclusion C E N 0
  q := (originalImageRestriction C E N).rangeRestrict
  injective := originalImageH0_injective C E N hN
  surjective := (originalImageRestriction C E N).surjective_rangeRestrict
  exact := by
    intro y
    constructor
    · intro hy
      exact (originalImageH0_exact C E N hN y).mp (congrArg Subtype.val hy)
    · rintro ⟨x, rfl⟩
      exact Subtype.ext ((originalImageH0_exact C E N hN).apply_apply_eq_zero x)

/-- The existing kernel-row section has literally this quotient map. -/
def originalImageFirstIntegralSection :
    (originalImageFirstIntegralRow C E N hN).Section := by
  letI := (imageMiddleActual% actualMiddleQ_finite) C E N hN
  letI := (imageMiddleActual% actualMiddleQ_projective) C E N hN
  exact ActualRR.actualKernelRowSection (originalImageRestriction C E N)

include hN in
/-- The first integral split uses the original H0 inclusion and the existing
canonical kernel-row section. No unrelated generic section is chosen. -/
def originalImageFirstIntegralSplit :
    (HR (baseHom C.f) (twistDown E.ι N) 0 × originalImageJ C E N) ≃ₗ[𝓞 K]
      HR (baseHom C.f) N 0 :=
  (originalImageFirstIntegralRow C E N hN).split
    (originalImageFirstIntegralSection C E N hN)

/-- The original generic first-row split is exactly scalar extension of the
preceding integral map, in its existing ordered product convention. -/
def originalImageFirstGenericSplit :=
  genericRowSplit (K := K) (originalImageFirstIntegralSplit C E N hN)

#print axioms originalImageGenericJSatEquiv_val
#print axioms originalImageGenericKFreeEquiv_projection
#print axioms originalImageH0KernelEquiv_val
#print axioms originalImageFirstIntegralSplit

end ArithCoh.Faltings.RiemannRochConstruction
