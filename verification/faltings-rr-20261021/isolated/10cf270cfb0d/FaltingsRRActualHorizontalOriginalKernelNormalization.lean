import FaltingsRRActualHorizontalAffineIdeal

set_option stderrAsMessages false
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "IMPORT COMPLETE"
  stream.flush

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean.ThetaFamily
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
local notation "sourceRing" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "quotientRing" => (V).toScheme.presheaf.obj (Opposite.op ⊤)
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN local instance : Algebra (𝓞 K) sourceRing"
  stream.flush

local instance : Algebra (𝓞 K) sourceRing :=
  (actualAffine% actualRRHorizontalAffine_sourceAlgebra) (C := C) (U := U)
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN local instance : Algebra sourceRing quotientRing"
  stream.flush

local instance : Algebra sourceRing quotientRing :=
  (actualAffine% actualRRHorizontalAffine_quotientAlgebra) (C := C) (p := p) (U := U)
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN local instance : Algebra (𝓞 K) quotientRing"
  stream.flush

local instance : Algebra (𝓞 K) quotientRing :=
  (actualAffine% actualRRHorizontalAffine_baseQuotientAlgebra) (C := C) (p := p) (U := U)
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN local instance : IsScalarTower (𝓞 K) sourceRing quotientRing"
  stream.flush

local instance : IsScalarTower (𝓞 K) sourceRing quotientRing :=
  (actualAffine% actualRRHorizontalAffine_tower) (C := C) (p := p) (U := U)
variable (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U) (σ : K →+* ℂ)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "ε" => (Algebra.TensorProduct.map (.id ℂ ℂ)
  (IsScalarTower.toAlgHom (𝓞 K) sourceRing quotientRing)).toRingHom
local notation "s" => (Algebra.TensorProduct.includeRight : sourceRing →ₐ[𝓞 K]
  (ℂ ⊗[𝓞 K] sourceRing)).toRingHom

private theorem actualRRHorizontalAffine_originalKernelOneTensor :
    letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
    ∀ x : RingHom.ker ((i ∣_ U).appTop.hom),
      (((actualAffine% actualRRHorizontalAffine_kernelIso) C p U hdim hp hU σ).hom
        ((1 : ℂ ⊗[𝓞 K] sourceRing) ⊗ₜ[sourceRing,s] x)).val =
          (CommRingCat.ofHom s) x.val := by
  letI : Algebra (𝓞 K) ℂ := (actualAffine% actualRRHorizontalAffine_complexAlgebra) σ
  intro x
  simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.hom_ofHom,
    CommRingCat.ofHom_apply] using
      ((actualAffine% actualRRHorizontalAffine_kernelIso_one_tmul)
        C p U hdim hp hU σ x)

#print axioms actualRRHorizontalAffine_originalKernelOneTensor
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "ORIGINAL APP-TOP KERNEL ONE-TENSOR NORMALIZATION CHECKED"
  stream.flush
end ArithCoh.Faltings.RiemannRochConstruction
