import FaltingsOriginalImageFieldRows
import FaltingsImageRowBaseChange
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import Mathlib.RingTheory.Flat.Stability

/-! Source-only literal first-row scalar application. No compiler run.
This uses the original J image, its original quotient map and retained Jsat
frame. The small range coordinate below is the same tensor-image map already
used over K in FaltingsOriginalImageGenericRows, now at the actual embedding.
It is not an assumed arrow square or a replacement determinant map. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "firstScalarCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "firstScalarActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "firstScalarFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)

private def arithmeticOriginalComplexImageJ :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] originalImageJ C E N) ≃ₗ[ℂ]
      LinearMap.range ((originalImageRestriction C E N).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let q := originalImageRestriction C E N
  let j := (LinearMap.range q).subtype.baseChange ℂ
  have hj : ∀ x, j x ∈ LinearMap.range (q.baseChange ℂ) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul z x =>
        obtain ⟨b, hb⟩ := x.2
        refine ⟨z ⊗ₜ[𝓞 K] b, ?_⟩
        simp only [j, LinearMap.baseChange_tmul]
        exact congrArg (fun a => z ⊗ₜ[𝓞 K] a) hb
    | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by simpa only [map_add, ha, hb]⟩
  let f := j.codRestrict _ hj
  have hi : Function.Injective f := by
    intro x y h
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
      (LinearMap.range q).subtype Subtype.val_injective) (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨b, hb⟩ := x.2
    refine ⟨(q.rangeRestrict.baseChange ℂ) b, ?_⟩
    apply Subtype.ext
    change j ((q.rangeRestrict.baseChange ℂ) b) = x.val
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact hb
  exact LinearEquiv.ofBijective f ⟨hi, hs⟩

/-- The existing scalar-extension row theorem on the actual first field row,
with the original arithmetic A0/B0 and SAME retained Jsat image frame. -/
def arithmeticOriginalFirstRowScalar_baseChange :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  letI := (firstScalarCoord% originalHRFinite) C A hA 0
  letI := (firstScalarCoord% originalHRFinite) C N hN 0
  letI := (firstScalarActual% actualMiddleQ_finite) C E N hN
  letI := (firstScalarActual% actualMiddleQ_projective) C E N hN
  let P := originalImageFirstFieldRow C E N hN
  let s := originalImageFirstFieldSection C E N hN
  let f := (originalImageInclusion C E N 0).baseChange ℂ
  let q := (originalImageRestriction C E N).baseChange ℂ
  let hi := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
    (originalImageFirstIntegralRow C E N hN).i
    (originalImageFirstIntegralRow C E N hN).injective
  let hq := Module.Flat.lTensor_exact ℂ (originalImageFirstIntegralRow C E N hN).exact
  have hfq : Function.Exact f q := by
    intro y
    constructor
    · intro hy
      have hy' : ((originalImageRestriction C E N).rangeRestrict.baseChange ℂ) y = 0 := by
        apply (arithmeticOriginalComplexImageJ C E N σ).injective
        apply Subtype.ext
        change ((LinearMap.range (originalImageRestriction C E N)).subtype.baseChange ℂ)
          (((originalImageRestriction C E N).rangeRestrict.baseChange ℂ) y) = 0
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
        exact hy
      exact (hq y).mp hy'
    · rintro ⟨x, rfl⟩
      have hx := hq.apply_apply_eq_zero x
      have hx' := congrArg
        ((LinearMap.range (originalImageRestriction C E N)).subtype.baseChange ℂ) hx
      simpa only [LinearMap.map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp] using hx'
  let Q := firstImageRow f q hi hfq
  let eA := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) A 0)
  let eB := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) N 0)
  let eJ := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageJ C E N)).trans
      (arithmeticOriginalComplexImageJ C E N σ)
  have sI : Q.i.comp eA.toLinearMap = eB.toLinearMap.comp (P.i.baseChange ℂ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul k x => simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
    | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  have sQ : Q.q.comp eB.toLinearMap = eJ.toLinearMap.comp (P.q.baseChange ℂ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z b
    apply Subtype.ext
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul k x => rfl
    | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  imageDensity_rowScalar_baseChange P s Q eA eB eJ sI sQ
    ((firstScalarFrame% originalFirstA0basis) C E N hN)
    ((firstScalarFrame% originalFirstB0basis) C N hN)
    ((firstScalarFrame% originalFirstJbasis) C E N hN)
    ((firstScalarFrame% originalFirst_rank) C E N hN)

end ArithCoh.Faltings.RiemannRochConstruction
