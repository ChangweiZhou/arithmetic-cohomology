import GateBGlobalNormalization
import Mathlib.RingTheory.Flat.Basic

/-! The actual global normalization parameter remains transcendental after
completion and in the original source generic closure. This is an auxiliary
parameter for geometric cover base change, not a descended native x-coordinate.
No inertia-fixedness or whole Gate B output is assumed or concluded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateBLocalNormalization
open NumberField Polynomial Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyNativeCoreBaseChange LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyOriginalFunctionClosure
open scoped TensorProduct

private def nativeValue {k : Type u} [Field k] [CharZero k] (X : Orbicurve k) :
    (Genuine.realize X.E X.level X.M X.pm).A →ₐ[k] Genuine.Ω X.E := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;>
    exact { AffOrbicurve.coordRingVal (Genuine.xG E) with commutes' := fun _ => rfl }

private theorem nativeValue_injective {k : Type u} [Field k] [CharZero k]
    (X : Orbicurve k) : Function.Injective (nativeValue X) := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact AffOrbicurve.coordRingVal_injective (Genuine.xG E)

private theorem scalarExtension_injective
    {k K A B : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.lTensor (S := K) K f) := by
  change Function.Injective (f.toLinearMap.lTensor K)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := K) f.toLinearMap hf

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule

/-- Literal original core base change followed by its same generic closure. -/
def completedValue : Kw ⊗[WholeField D] S.core.A →ₐ[Kw] FunctionClosure h27 D w :=
  (originalClosureEquiv h27 D w).toAlgHom.comp
    ((nativeValue (originalLocalCore D w)).comp
      (coreCoordinateBaseChange h27 D S w).toAlgHom)

theorem completedValue_injective : Function.Injective (completedValue h27 D S w) :=
  (originalClosureEquiv h27 D w).injective.comp
    ((nativeValue_injective (originalLocalCore D w)).comp
      (coreCoordinateBaseChange h27 D S w).injective)

theorem completedValue_original (a : S.core.A) :
    completedValue h27 D S w (1 ⊗ₜ[WholeField D] a) =
      sourceFunctionValue h27 D S w (algebraMap S.core.A (CoreFunctions h27 D S) a) := by
  unfold sourceFunctionValue
  rw [RingHom.comp_apply, LocalSourceAssemblyCoreFunctionLocalization.functionValue_coordinate]
  rfl

/-- Scalar extension of the constructed actual polynomial normalization. -/
def completedNormalization
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A) :
    Polynomial Kw →ₐ[Kw] FunctionClosure h27 D w :=
  (completedValue h27 D S w).comp
    ((Algebra.TensorProduct.lTensor Kw f).comp (polyEquivTensor' (WholeField D) Kw).toAlgHom)

theorem completedNormalization_injective
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A)
    (hf : Function.Injective f) :
    Function.Injective (completedNormalization h27 D S w f) := by
  have ht : Function.Injective (Algebra.TensorProduct.lTensor (S := Kw) Kw f) := by
    exact scalarExtension_injective f hf
  exact (completedValue_injective h27 D S w).comp
    (ht.comp (polyEquivTensor' (WholeField D) Kw).injective)

/-- The SAME original source image is transcendental over the native completion,
so geometric scalar base change can use this genuine global parameter. -/
theorem originalParameter_transcendental
    (f : Polynomial (WholeField D) →ₐ[WholeField D] S.core.A)
    (hf : Function.Injective f) :
    Transcendental Kw
      (sourceFunctionValue h27 D S w
        (algebraMap S.core.A (CoreFunctions h27 D S) (f X))) := by
  have hv : completedNormalization h27 D S w f (X : Polynomial Kw) =
      sourceFunctionValue h27 D S w
        (algebraMap S.core.A (CoreFunctions h27 D S) (f X)) := by
    simp only [completedNormalization, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      coe_polyEquivTensor', polyEquivTensor_apply, eval₂_X,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact completedValue_original h27 D S w (f X)
  rw [← hv, transcendental_iff_injective]
  have he : aeval (completedNormalization h27 D S w f X) =
      completedNormalization h27 D S w f := by ext; simp
  rw [he]
  exact completedNormalization_injective h27 D S w f hf

end Iut.SourceFaithful.GateBLocalNormalization
#print axioms Iut.SourceFaithful.GateBLocalNormalization.completedValue_original
#print axioms Iut.SourceFaithful.GateBLocalNormalization.originalParameter_transcendental
