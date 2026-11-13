import FaltingsRRActualHorizontalAffineIdeal
import RequestProject.Archimedean.ThetaFamily.OriginalOpenCartesianIdeal
import RequestProject.Faltings.Calculus.OriginalVerticalComponentLineFrameEquation
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Literal generator of the same arithmetic tensor quotient. A frame of the
ORIGINAL arithmetic ideal gives its native kernel basis by the existing
receiver; base change and the accepted actual flat-kernel isomorphism give
its exact tensor generator. No ideal-span identity is supplied as data.
SOURCE ONLY until the central whole-source check accepts this file. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct ChangeOfRings Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualAffine%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualHorizontalAffineIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (U : C.X.Opens)
local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "V" => (i ⁻¹ᵁ U)
local notation "j" => (i ∣_ U)
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "Q" => (V).toScheme.presheaf.obj (Opposite.op ⊤)
local instance : IsClosedImmersion i :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
local instance : Algebra (𝓞 K) S :=
  (actualAffine% actualRRHorizontalAffine_sourceAlgebra) (C := C) (U := U)
local instance : Algebra S Q :=
  (actualAffine% actualRRHorizontalAffine_quotientAlgebra) (C := C) (p := p) (U := U)
local instance : Algebra (𝓞 K) Q :=
  (actualAffine% actualRRHorizontalAffine_baseQuotientAlgebra) (C := C) (p := p) (U := U)
local instance : IsScalarTower (𝓞 K) S Q :=
  (actualAffine% actualRRHorizontalAffine_tower) (C := C) (p := p) (U := U)
variable (e : (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)).restrict U.ι ≅
  SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- The original arithmetic frame, through the original restricted ideal. -/
private def actualRRHorizontalAffine_originalRestrictedFrame :
    immersionIdealSheaf j ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  originalClosedImmersion_idealModulesIso j ≪≫
    (originalOpenCartesianIdealIso i j (V).ι U.ι
      (isPullback_morphismRestrict i U)).symm ≪≫
    ((Scheme.Modules.restrictFunctor U.ι).mapIso
      (originalClosedImmersion_idealModulesIso i)).symm ≪≫ e

/-- Existing native-basis producer on Γ(U.toScheme,top), the exact receiver
carrier, rather than a newly chosen fibre basis. -/
private def actualRRHorizontalAffine_originalNativeBasis :
    Module.Basis Unit S (RingHom.ker (j).appTop.hom) :=
  originalImmersionIdeal_nativeBasisOfLineFrame j ⊤
    ((Scheme.Modules.restrictFunctor (⊤ : U.toScheme.Opens).ι).mapIso
      (actualRRHorizontalAffine_originalRestrictedFrame C p U e) ≪≫
      Scheme.Modules.restrictUnitIso (⊤ : U.toScheme.Opens).ι)

variable (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U) (σ : K →+* ℂ)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "ε" => (Algebra.TensorProduct.map (.id ℂ ℂ)
  (IsScalarTower.toAlgHom (𝓞 K) S Q)).toRingHom
local notation "s" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)

/-- Base change the original ideal basis and use the already accepted actual
flat-kernel receiver, with no extra quotient or module isomorphism argument. -/
private def actualRRHorizontalAffine_originalTensorBasis :
    letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
    Module.Basis Unit (ℂ ⊗[𝓞 K] S) (RingHom.ker ε) := by
  letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
  exact ((actualRRHorizontalAffine_originalNativeBasis C p U e).baseChange
    (ℂ ⊗[𝓞 K] S)).map
      ((actualAffine% actualRRHorizontalAffine_kernelIso) C p U hdim hp hU σ).toLinearEquiv

/-- Literal existing 1-tensor normalization of the same original frame. -/
private theorem actualRRHorizontalAffine_originalTensorBasis_generator :
    letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
    ((actualRRHorizontalAffine_originalTensorBasis C p U e hdim hp hU σ) ()).val =
      s ((actualRRHorizontalAffine_originalNativeBasis C p U e) ()).val := by
  letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
  simp only [actualRRHorizontalAffine_originalTensorBasis,
    Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact (actualAffine% actualRRHorizontalAffine_kernelIso_one_tmul)
    C p U hdim hp hU σ ((actualRRHorizontalAffine_originalNativeBasis C p U e) ())

include hdim hp hU in
/-- The same actual tensor quotient kernel is generated by includeRight of
the original arithmetic frame equation. No principal-ideal hypothesis. -/
private theorem actualRRHorizontalAffine_originalTensorKernel_span :
    letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
    RingHom.ker ε =
      Ideal.span {s ((actualRRHorizontalAffine_originalNativeBasis C p U e) ()).val} := by
  letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
  rw [originalNativeIdeal_span_of_unitBasis _
    (actualRRHorizontalAffine_originalTensorBasis C p U e hdim hp hU σ),
    actualRRHorizontalAffine_originalTensorBasis_generator C p U e hdim hp hU σ]

run_cmd do (← IO.getStderr).putStrLn "ORIGINAL_GENERATOR: actual native frame and literal one-tensor ideal span"
#print axioms actualRRHorizontalAffine_originalRestrictedFrame
#print axioms actualRRHorizontalAffine_originalNativeBasis
#print axioms actualRRHorizontalAffine_originalTensorBasis_generator
#print axioms actualRRHorizontalAffine_originalTensorKernel_span
end ArithCoh.Faltings.RiemannRochConstruction
