import FaltingsOriginalImageFieldRows
import FaltingsImageRowBaseChange
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import Mathlib.RingTheory.Flat.Stability

/-! Source-only actual middle/last scalar-extension applications. No jobs.
These are the retained integral maps and frames on their own complex tensor
carriers, not arbitrary row data. The further common-image comparison uses the
existing originalImageGenericJSatEquiv, originalImageGenericKFreeEquiv and
originalLastSameImageBasis; it is not asserted merely by these applications. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "remainingCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "remainingActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "remainingMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "remainingLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)

/-- Middle row: original saturated boundaries, supported H0, and the SAME
original free quotient. The comparison maps are only cancelBaseChange. -/
def arithmeticOriginalMiddleRowScalar_baseChange :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  letI := (remainingActual% actualMiddleQ_finite) C E N hN
  letI := (remainingActual% actualMiddleQ_projective) C E N hN
  let P0 := ActualRR.cohomologyFreeRow (originalImageRestriction C E N)
  let P := originalImageMiddleFieldRow C E N
  let s := originalImageMiddleFieldSection C E N hN
  let Q : ExactRow ℂ (ℂ ⊗[𝓞 K] originalImageJsat C E N)
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0)
      (ℂ ⊗[𝓞 K] originalImageKfree C E N) :=
    { i := P0.i.baseChange ℂ
      q := P0.q.baseChange ℂ
      injective := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) P0.i P0.injective
      surjective := LinearMap.lTensor_surjective ℂ P0.surjective
      exact := Module.Flat.lTensor_exact ℂ P0.exact }
  let eJ := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageJsat C E N)
  let eQ := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) (restrictQuot E.ι N) 0)
  let eV := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageKfree C E N)
  have si : Q.i.comp eJ.toLinearMap = eQ.toLinearMap.comp (P.i.baseChange ℂ) :=
    TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ) P0.i
  have sq : Q.q.comp eQ.toLinearMap = eV.toLinearMap.comp (P.q.baseChange ℂ) :=
    TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ) P0.q
  imageDensity_rowScalar_baseChange P s Q eJ eQ eV si sq
    ((remainingMiddle% originalMiddleJbasis) C E N hN)
    ((remainingMiddle% originalMiddleQbasis) C E N hN)
    ((remainingMiddle% originalMiddleKbasis) C E N hN)
    ((remainingMiddle% originalMiddle_rank) C E N hN)

/-- Last row: original saturated connecting image and actual H1/torsion
modules. Their bases retain the original H1 coordinates and SAME Kfree frame.
The torsion is killed only by this scalar extension, not in the Haar formula. -/
def arithmeticOriginalLastRowScalar_baseChange :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  letI := (remainingCoord% originalHRFinite) C A hA 1
  letI := (remainingCoord% originalHRFinite) C N hN 1
  letI := (remainingActual% actualMiddleQ_finite) C E N hN
  letI := (remainingActual% actualMiddleQ_projective) C E N hN
  let P0 := originalLastIntegralRow C E N hN
  let P := originalImageLastFieldRow C E N hN
  let s := originalImageLastFieldSection C E N hN
  let Q : ExactRow ℂ (ℂ ⊗[𝓞 K] originalLastS C E N hN)
      (ℂ ⊗[𝓞 K] originalLastAf C E N) (ℂ ⊗[𝓞 K] originalLastBf C N) :=
    { i := P0.i.baseChange ℂ
      q := P0.q.baseChange ℂ
      injective := Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) P0.i P0.injective
      surjective := LinearMap.lTensor_surjective ℂ P0.surjective
      exact := Module.Flat.lTensor_exact ℂ P0.exact }
  let eS := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalLastS C E N hN)
  let eA := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalLastAf C E N)
  let eB := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalLastBf C N)
  have si : Q.i.comp eS.toLinearMap = eA.toLinearMap.comp (P.i.baseChange ℂ) :=
    TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ) P0.i
  have sq : Q.q.comp eA.toLinearMap = eB.toLinearMap.comp (P.q.baseChange ℂ) :=
    TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := 𝓞 K) (A := K) (B := ℂ) (M := ℂ) P0.q
  imageDensity_rowScalar_baseChange P s Q eS eA eB si sq
    ((remainingLast% originalLastSbasis) C E N hN)
    ((remainingLast% originalLastAfbasis) C E N hN)
    ((remainingLast% originalLastBfbasis) C N hN)
    ((remainingLast% originalLast_rank) C E N hN)
end ArithCoh.Faltings.RiemannRochConstruction
