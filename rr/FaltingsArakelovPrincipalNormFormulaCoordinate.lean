import FaltingsPrimeHorizontalField
import FaltingsArakelovPrincipalNormFormulaAlgebra

/-! # M5b, finite norm formula, R1: the coordinate ring of a prime horizontal divisor

For a prime horizontal divisor `E` (`IsIntegral E.D`), `A = Γ(E, O_E)`:
* is a domain (`normCoordinate_isDomain`), finite and free over `ℤ`
  (`normCoordinate_finite_int`, `normCoordinate_free_int`);
* has fraction field the generic field `L = K ⊗_{𝓞 K} A`
  (`normCoordinate_isFractionRing`, for the algebra `normCoordinateAlgebra = rightAlgebra`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction
open scoped nonZeroDivisors

namespace ArithCoh.Faltings.RR

section Coordinate
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

attribute [local instance] coordinateAlgebra coordinateFinite

/-- `A = Γ(E, O_E)` is a domain. -/
theorem normCoordinate_isDomain : IsDomain Γ(E.D, ⊤) := inferInstance

/-- Nonzero integers of `𝓞 K` stay nonzero in `A`. -/
theorem normCoordinate_algebraMap_injective :
    Function.Injective (algebraMap (𝓞 K) Γ(E.D, ⊤)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra h0
  have hmem := primeHorizontalCoordinate_denominators C E
    ⟨r, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩
  exact (nonZeroDivisors.ne_zero hmem) hr

omit [IsIntegral E.D] in
theorem normCoordinate_finite_int : Module.Finite ℤ Γ(E.D, ⊤) :=
  Module.Finite.trans (𝓞 K) Γ(E.D, ⊤)

theorem normCoordinate_charZero : CharZero Γ(E.D, ⊤) := by
  refine ⟨fun m n h => ?_⟩
  have h' : algebraMap (𝓞 K) Γ(E.D, ⊤) (m : 𝓞 K) = algebraMap (𝓞 K) Γ(E.D, ⊤) (n : 𝓞 K) := by
    simpa using h
  exact_mod_cast normCoordinate_algebraMap_injective C E h'

theorem normCoordinate_free_int : Module.Free ℤ Γ(E.D, ⊤) := by
  haveI := normCoordinate_finite_int C E
  haveI := normCoordinate_charZero C E
  infer_instance

/-- `A → L = K ⊗ A`. -/
abbrev normCoordinateAlgebra : Algebra Γ(E.D, ⊤) (primeHorizontalGenericField C E) :=
  Algebra.TensorProduct.rightAlgebra

theorem normCoordinate_isFractionRing :
    letI := primeHorizontalGenericField_field C E
    letI := normCoordinateAlgebra C E
    IsFractionRing Γ(E.D, ⊤) (primeHorizontalGenericField C E) := by
  letI := primeHorizontalGenericField_field C E
  letI := normCoordinateAlgebra C E
  letI : IsLocalization (Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰)
      (primeHorizontalGenericField C E) := inferInstance
  have hle := primeHorizontalCoordinate_denominators C E
  haveI : FaithfulSMul Γ(E.D, ⊤) (primeHorizontalGenericField C E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective _ hle)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰) z
  refine ⟨x, s, ?_⟩
  rw [eq_div_iff (IsLocalization.map_units (primeHorizontalGenericField C E) s).ne_zero,
    IsLocalization.mk'_spec]

end Coordinate

end ArithCoh.Faltings.RR
