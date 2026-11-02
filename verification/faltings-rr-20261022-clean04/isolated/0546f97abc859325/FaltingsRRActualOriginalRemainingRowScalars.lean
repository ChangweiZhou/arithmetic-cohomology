import FaltingsOriginalImageFieldRows
import FaltingsRRActualOriginalFirstRowScalar
import FaltingsImageRowBaseChange
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import Mathlib.RingTheory.Flat.Stability

/-! actual middle/last scalar-extension applications.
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
local macro "remainingScalarFirst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualOriginalFirstRowScalar
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "remainingScalarField%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsOriginalImageFieldRows
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/- Reuse the accepted scalar-extended row and cancellation square. Only the
identification of the retained field-row projections is abstracted here. -/
section RemainingScalarReceiver
variable {R F A₀ B₀ D₀ : Type*} [CommRing R] [Field F]
  [Algebra R F] [Algebra R ℂ] [Algebra F ℂ] [IsScalarTower R F ℂ]
  [Module.Flat R ℂ]
  [AddCommGroup A₀] [Module R A₀] [Module.Finite R A₀]
  [AddCommGroup B₀] [Module R B₀] [Module.Finite R B₀]
  [AddCommGroup D₀] [Module R D₀] [Module.Finite R D₀]

private theorem remainingScalar_originalRow_receiver
    (P0 : ExactRow R A₀ B₀ D₀)
    (P : ExactRow F (F ⊗[R] A₀) (F ⊗[R] B₀) (F ⊗[R] D₀))
    (s : P.Section)
    (hPi : P.i = P0.i.baseChange F)
    (hPq : P.q = P0.q.baseChange F)
    {n m r : ℕ}
    (a : Basis (Fin n) F (F ⊗[R] A₀))
    (b : Basis (Fin r) F (F ⊗[R] B₀))
    (c : Basis (Fin m) F (F ⊗[R] D₀))
    (hr : n + m = r) :
    imageRowDeterminantScalar
        ((remainingScalarField% scalarExtendedExactRow) P0 :
          ExactRow ℂ (ℂ ⊗[R] A₀) (ℂ ⊗[R] B₀) (ℂ ⊗[R] D₀))
        (imageDensityBaseChangedBasis a
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ A₀))
        (imageDensityBaseChangedBasis b
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀))
        (imageDensityBaseChangedBasis c
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ D₀)) =
      algebraMap F ℂ
        (determinantScalar ((finProdBasis a c).reindex (finCongr hr)) b (P.split s)) := by
  refine imageDensity_rowScalar_baseChange P s
    ((remainingScalarField% scalarExtendedExactRow) P0 :
          ExactRow ℂ (ℂ ⊗[R] A₀) (ℂ ⊗[R] B₀) (ℂ ⊗[R] D₀))
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ A₀)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ D₀)
    ?_ ?_ a b c hr
  · change (P0.i.baseChange ℂ).comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ A₀).toLinearMap =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀).toLinearMap.comp
        (P.i.baseChange ℂ)
    rw [hPi]
    exact (remainingScalarFirst% firstScalar_cancelBaseChange_naturality)
      P0.i
  · change (P0.q.baseChange ℂ).comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀).toLinearMap =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ D₀).toLinearMap.comp
        (P.q.baseChange ℂ)
    rw [hPq]
    exact (remainingScalarFirst% firstScalar_cancelBaseChange_naturality)
      P0.q

end RemainingScalarReceiver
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
  remainingScalar_originalRow_receiver
    (R := 𝓞 K) (F := K)
    (A₀ := originalImageJsat C E N)
    (B₀ := HR (baseHom C.f) (restrictQuot E.ι N) 0)
    (D₀ := originalImageKfree C E N)
    P0 P s rfl rfl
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
  remainingScalar_originalRow_receiver
    (R := 𝓞 K) (F := K)
    (A₀ := originalLastS C E N hN)
    (B₀ := originalLastAf C E N)
    (D₀ := originalLastBf C N)
    P0 P s rfl rfl
    ((remainingLast% originalLastSbasis) C E N hN)
    ((remainingLast% originalLastAfbasis) C E N hN)
    ((remainingLast% originalLastBfbasis) C N hN)
    ((remainingLast% originalLast_rank) C E N hN)
end ArithCoh.Faltings.RiemannRochConstruction
