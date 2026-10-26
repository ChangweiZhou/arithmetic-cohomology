import FaltingsRRActualSignedDivisorLines
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.ThetaFamily.FlatKernelModuleComparison
import RequestProject.Archimedean.ThetaFamily.OriginalSpecIdealPullbackComparison

/- Private exact affine application on the original horizontal closure.
No global ideal-pullback isomorphism is inferred from this affine receiver. -/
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
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (U : C.X.Opens)

local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "V" => (i ⁻¹ᵁ U)
local notation "j" => (i ∣_ U)
local notation "sourceRing" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "quotientRing" => (V).toScheme.presheaf.obj (Opposite.op ⊤)

private instance actualRRHorizontalAffine_closed : IsClosedImmersion i :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
private instance actualRRHorizontalAffine_restrictedClosed : IsClosedImmersion j :=
  inferInstance
private instance actualRRHorizontalAffine_sourceAlgebra : Algebra (𝓞 K) sourceRing :=
  (baseHom (U.ι ≫ C.f)).toAlgebra
private instance actualRRHorizontalAffine_quotientAlgebra : Algebra sourceRing quotientRing :=
  (j).appTop.hom.toAlgebra
private instance actualRRHorizontalAffine_baseQuotientAlgebra : Algebra (𝓞 K) quotientRing :=
  ((j).appTop.hom.comp (baseHom (U.ι ≫ C.f))).toAlgebra
private instance actualRRHorizontalAffine_tower : IsScalarTower (𝓞 K) sourceRing quotientRing :=
  IsScalarTower.of_algebraMap_eq' rfl

variable (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U)

include hdim hp hU in
/-- Flatness is the checked actual horizontal closure, restricted to this
actual affine inverse image. No flat scalar-extension datum is supplied. -/
private theorem actualRRHorizontalAffine_quotientFlat : Module.Flat (𝓞 K) quotientRing := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Flat (i ≫ C.f) := (actualLines% actualRRHorizontalPrime_flat) C hdim p hp
  let g := j ≫ U.ι ≫ C.f
  have hg : g = (V).ι ≫ (i ≫ C.f) := by
    dsimp only [g]
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  letI : Flat g := by rw [hg]; infer_instance
  have hflat : g.appTop.hom.Flat :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp inferInstance
  have hbase : (baseHom g).Flat :=
    (RingHom.Flat.respectsIso.cancel_left_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv g.appTop).mpr hflat
  change ((j).appTop.hom.comp (baseHom (U.ι ≫ C.f))).Flat
  simpa only [g, ArithCoh.ClosedImmersion.baseHom_comp] using hbase

include hU in
private theorem actualRRHorizontalAffine_quotientSurjective :
    Function.Surjective (algebraMap sourceRing quotientRing) := by
  letI : IsAffine U.toScheme := hU
  exact (j).app_surjective ⊤ (isAffineOpen_top U.toScheme)

variable (σ : K →+* ℂ)
private def actualRRHorizontalAffine_complexAlgebra : Algebra (𝓞 K) ℂ :=
  (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "ε" => (Algebra.TensorProduct.map (.id ℂ ℂ)
  (IsScalarTower.toAlgHom (𝓞 K) sourceRing quotientRing)).toRingHom
local notation "s" => (Algebra.TensorProduct.includeRight : sourceRing →ₐ[𝓞 K] (ℂ ⊗[𝓞 K] sourceRing)).toRingHom

include hdim hp hU in
/-- The existing flat-kernel producer on THIS original affine immersion. -/
private def actualRRHorizontalAffine_kernelIso :
    letI : Algebra (𝓞 K) ℂ := actualRRHorizontalAffine_complexAlgebra σ
    (ModuleCat.extendScalars s).obj (ModuleCat.of sourceRing (RingHom.ker (algebraMap sourceRing quotientRing))) ≅
      ModuleCat.of (ℂ ⊗[𝓞 K] sourceRing) (RingHom.ker ε) := by
  letI : Algebra (𝓞 K) ℂ := actualRRHorizontalAffine_complexAlgebra σ
  letI : Module.Flat (𝓞 K) quotientRing := actualRRHorizontalAffine_quotientFlat C p U hdim hp hU
  exact flatKernelModuleIso (R := 𝓞 K) (S := sourceRing) (Q := quotientRing) (A := ℂ)
    (actualRRHorizontalAffine_quotientSurjective C p U hU)

include hdim hp hU in
/-- The actual receiver's 1-tensor normalization, not an extra input. -/
private theorem actualRRHorizontalAffine_kernelIso_one_tmul
    (x : RingHom.ker (algebraMap sourceRing quotientRing)) :
    letI : Algebra (𝓞 K) ℂ := actualRRHorizontalAffine_complexAlgebra σ
    ((actualRRHorizontalAffine_kernelIso C p U hdim hp hU σ).hom
      ((1 : ℂ ⊗[𝓞 K] sourceRing) ⊗ₜ[sourceRing,s] x)).1 = s x.1 := by
  letI : Algebra (𝓞 K) ℂ := actualRRHorizontalAffine_complexAlgebra σ
  letI : Module.Flat (𝓞 K) quotientRing := actualRRHorizontalAffine_quotientFlat C p U hdim hp hU
  simpa only [actualRRHorizontalAffine_kernelIso, one_mul,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.includeRight_apply] using
    flatKernelModuleIso_tmul (R := 𝓞 K) (S := sourceRing) (Q := quotientRing) (A := ℂ)
      (actualRRHorizontalAffine_quotientSurjective C p U hU) 1 1 x

include hdim hp hU in
/-- The original actual-Spec receiver fixes the inclusion-normalized map.
Transport from these affine Spec charts to the cartesian complex square is
not silently supplied here. -/
private def actualRRHorizontalAffine_specIdealIso :
    letI : Algebra (𝓞 K) ℂ := actualRRHorizontalAffine_complexAlgebra σ
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom s))).obj
      ((Spec.map (CommRingCat.ofHom (algebraMap sourceRing quotientRing))).ker.toModules) ≅
      (Spec.map (CommRingCat.ofHom ε)).ker.toModules := by
  letI : Algebra (𝓞 K) ℂ := actualRRHorizontalAffine_complexAlgebra σ
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap sourceRing quotientRing))) :=
    IsClosedImmersion.spec_of_surjective _
      (actualRRHorizontalAffine_quotientSurjective C p U hU)
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom ε)) :=
    IsClosedImmersion.spec_of_surjective _
      (Algebra.TensorProduct.map_surjective (AlgHom.id ℂ ℂ)
        (IsScalarTower.toAlgHom (𝓞 K) sourceRing quotientRing) Function.surjective_id
        (actualRRHorizontalAffine_quotientSurjective C p U hU))
  exact originalSpecClosedIdealPullbackIso _ _ _
    (actualRRHorizontalAffine_kernelIso C p U hdim hp hU σ)

#print axioms actualRRHorizontalAffine_quotientFlat
#print axioms actualRRHorizontalAffine_kernelIso
#print axioms actualRRHorizontalAffine_kernelIso_one_tmul
#print axioms actualRRHorizontalAffine_specIdealIso
end ArithCoh.Faltings.RiemannRochConstruction
