import GateBOriginalCoverNormalization
import Mathlib.RingTheory.TensorProduct.Finite

/-! Scalar base change of the SAME polynomial normalization into the literal
completed native core. Its marked embedding is the existing completedValue;
no independent field or localization is introduced. Root-stack multiplicities
and ordinary local inertia remain separate geometric obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateBCompletedCoreNormalization
open NumberField Polynomial Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange
open LocalSourceAssemblyOriginalFunctionClosure GateBLocalNormalization
open scoped TensorProduct

private theorem integral_normalization_finite
    {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (f : Polynomial k →ₐ[k] A) (hi : f.toRingHom.IsIntegral) : f.toRingHom.Finite := by
  letI : Algebra (Polynomial k) A := f.toRingHom.toAlgebra
  letI : IsScalarTower k (Polynomial k) A :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  letI : Algebra.IsIntegral (Polynomial k) A := ⟨hi⟩
  letI : Algebra.FiniteType (Polynomial k) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) A
  letI : Module.Finite (Polynomial k) A := Algebra.IsIntegral.finite
  exact RingHom.finite_algebraMap.mpr inferInstance

private theorem scalarExtension_finite
    {k K A B : Type*} [CommRing k] [CommRing K] [Algebra k K]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : f.toRingHom.Finite) :
    (Algebra.TensorProduct.lTensor (S := K) K f).toRingHom.Finite := by
  have hi : (AlgHom.id k K).toRingHom.Finite :=
    RingHom.Finite.of_surjective _ Function.surjective_id
  exact RingHom.Finite.tensorProductMap (f := AlgHom.id k K) hi (g := f) hf

private theorem baseChanged_normalization_finite
    {k K A R : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing R] [Algebra K R]
    (b : K ⊗[k] A ≃ₐ[K] R)
    (f : Polynomial k →ₐ[k] A) (hi : f.toRingHom.IsIntegral) :
    (b.toAlgHom.comp ((Algebra.TensorProduct.lTensor K f).comp
      (polyEquivTensor' k K).toAlgHom)).toRingHom.Finite := by
  exact b.toRingEquiv.finite.comp
    ((scalarExtension_finite f (integral_normalization_finite f hi)).comp
      (polyEquivTensor' k K).toRingEquiv.finite)

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule

/-- The original core ring after its actual scalar base change, over the
scalar-extended global polynomial parameter. -/
def completedCorePolynomial
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A) :
    Polynomial Kw →ₐ[Kw] LocalCoreRing D w :=
  (coreCoordinateBaseChange h27 D S w).toAlgHom.comp
    ((Algebra.TensorProduct.lTensor Kw f).comp
      (polyEquivTensor' (WholeField D) Kw).toAlgHom)

theorem completedCorePolynomial_finite
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A)
    (hi : f.toRingHom.IsIntegral) :
    (completedCorePolynomial h27 D S w f).toRingHom.Finite :=
  baseChanged_normalization_finite (coreCoordinateBaseChange h27 D S w) f hi

/-- The marked completed native core is embedded by the previously checked
SAME source completion-tensor map. -/
def completedCoreValue : LocalCoreRing D w →ₐ[Kw] FunctionClosure h27 D w :=
  (completedValue h27 D S w).comp (coreCoordinateBaseChange h27 D S w).symm.toAlgHom

theorem completedCoreValue_injective :
    Function.Injective (completedCoreValue h27 D S w) :=
  (completedValue_injective h27 D S w).comp
    (coreCoordinateBaseChange h27 D S w).symm.injective

theorem completedCoreValue_polynomial
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A) :
    (completedCoreValue h27 D S w).comp (completedCorePolynomial h27 D S w f) =
      completedNormalization h27 D S w f := by
  apply AlgHom.ext
  intro p
  simp only [completedCoreValue, completedCorePolynomial, completedNormalization,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]

end Iut.SourceFaithful.GateBCompletedCoreNormalization
#print axioms Iut.SourceFaithful.GateBCompletedCoreNormalization.completedCorePolynomial_finite
#print axioms Iut.SourceFaithful.GateBCompletedCoreNormalization.completedCoreValue_polynomial
