import FaltingsRRActualHorizontalTraceOrder
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# The actual horizontal coordinate order at an original arithmetic prime

All scalar maps are the canonical localization maps from the original number
field and divisor. Finiteness and generic span of the localized image order are
derived, while the actual square LCI presentation and residue frame remain
separate geometric proof obligations.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (P : Ideal (𝓞 K)) [P.IsPrime]

local instance localTraceCoordinateAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  coordinateAlgebra C E
local instance localTraceCoordinateFinite : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
  coordinateFinite C E
local instance localTraceCoordinateFlat : Module.Flat (𝓞 K) Γ(E.D, ⊤) :=
  primeHorizontalCoordinate_flat C E
local instance localTraceGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E

local instance localTraceBaseFieldAlgebra : Algebra (Localization.AtPrime P) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ P.primeCompl (𝓞 K)⁰
    P.primeCompl_le_nonZeroDivisors
local instance localTraceBaseFieldTower : IsScalarTower (𝓞 K) (Localization.AtPrime P) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ P.primeCompl (𝓞 K)⁰
    P.primeCompl_le_nonZeroDivisors

local instance localTraceGenericAlgebra :
    Algebra (Localization.AtPrime P) (primeHorizontalGenericField C E) :=
  Algebra.TensorProduct.leftAlgebra
local instance localTraceGenericTower :
    IsScalarTower (Localization.AtPrime P) K (primeHorizontalGenericField C E) :=
  inferInstance
local instance localTraceOriginalGenericTower :
    IsScalarTower (𝓞 K) (Localization.AtPrime P) (primeHorizontalGenericField C E) :=
  inferInstance

/-- The original number field is still the fraction field after localization
at an actual arithmetic prime. -/
theorem actualHorizontalLocalBase_fractionField :
    IsFractionRing (Localization.AtPrime P) K :=
  IsFractionRing.isFractionRing_of_isLocalization P.primeCompl _ _
    P.primeCompl_le_nonZeroDivisors

/-- A nonzero original arithmetic prime produces a genuine DVR. -/
theorem actualHorizontalLocalBase_isDVR (hP : P ≠ ⊥) :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  @IsDedekindDomainDvr.is_dvr_at_nonzero_prime (𝓞 K) _
    (inferInstance : IsDomain (𝓞 K)) _ P hP inferInstance

/-- The localized coordinate map into the same original generic field. -/
def actualHorizontalLocalCoordinateMap :
    (Localization.AtPrime P ⊗[𝓞 K] Γ(E.D, ⊤)) →ₐ[Localization.AtPrime P]
      primeHorizontalGenericField C E :=
  Algebra.TensorProduct.lift (Algebra.ofId (Localization.AtPrime P) _)
    (Algebra.TensorProduct.includeRight : Γ(E.D, ⊤) →ₐ[𝓞 K]
      primeHorizontalGenericField C E) (fun _ _ => Commute.all _ _)

/-- Localization does not lose any original coordinate: the map into the
same generic field is injective, by the original finite-flat divisor's flatness. -/
theorem actualHorizontalLocalCoordinateMap_injective :
    Function.Injective (actualHorizontalLocalCoordinateMap C E P) := by
  letI : IsFractionRing (Localization.AtPrime P) K :=
    actualHorizontalLocalBase_fractionField (K := K) P
  let η : Localization.AtPrime P →ₗ[𝓞 K] K :=
    ((Algebra.ofId (Localization.AtPrime P) K).restrictScalars (𝓞 K)).toLinearMap
  have hη : Function.Injective η :=
    IsFractionRing.injective (Localization.AtPrime P) K
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := Γ(E.D, ⊤)) η hη
  have hmap : ∀ z, actualHorizontalLocalCoordinateMap C E P z =
      LinearMap.rTensor Γ(E.D, ⊤) η z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [actualHorizontalLocalCoordinateMap, η, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  apply hinj
  rw [← hmap x, ← hmap y]
  exact hxy

/-- The actual local order is the literal image of the original localized
coordinate map, with no independently supplied lattice. -/
def actualHorizontalLocalTraceOrder :
    Subalgebra (Localization.AtPrime P) (primeHorizontalGenericField C E) :=
  (actualHorizontalLocalCoordinateMap C E P).range

/-- The actual localized tensor coordinate ring is canonically the local
order used in trace duality; no unrelated finite-order model is introduced. -/
noncomputable def actualHorizontalLocalTraceOrderEquiv :
    (Localization.AtPrime P ⊗[𝓞 K] Γ(E.D, ⊤)) ≃ₐ[Localization.AtPrime P]
      actualHorizontalLocalTraceOrder C E P :=
  AlgEquiv.ofBijective (actualHorizontalLocalCoordinateMap C E P).rangeRestrict
    ⟨fun _ _ h => actualHorizontalLocalCoordinateMap_injective C E P
      (congrArg Subtype.val h), AlgHom.rangeRestrict_surjective _⟩

/-- The genuine local order is finite over its actual local arithmetic base. -/
theorem actualHorizontalLocalTraceOrder_finite :
    Module.Finite (Localization.AtPrime P) (actualHorizontalLocalTraceOrder C E P) :=
  Module.Finite.of_surjective
    (actualHorizontalLocalCoordinateMap C E P).rangeRestrict.toLinearMap
    (AlgHom.rangeRestrict_surjective _)

/-- The genuine localized coordinate order spans the same generic field. -/
theorem actualHorizontalLocalTraceOrder_span :
    Submodule.span K
      (actualHorizontalLocalTraceOrder C E P : Set (primeHorizontalGenericField C E)) = ⊤ := by
  have hle : (actualHorizontalTraceOrder C E : Set (primeHorizontalGenericField C E)) ⊆
      (actualHorizontalLocalTraceOrder C E P : Set (primeHorizontalGenericField C E)) := by
    rintro z ⟨b, rfl⟩
    refine ⟨(1 : Localization.AtPrime P) ⊗ₜ[𝓞 K] b, ?_⟩
    simp [actualHorizontalLocalCoordinateMap]
  apply top_unique
  rw [← actualHorizontalTraceOrder_span C E]
  exact Submodule.span_mono hle

end ArithCoh.Faltings.RiemannRochConstruction
