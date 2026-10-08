module
public import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
public import RequestProject.Parshin.FermatTameNormalization.Arithmetic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

section Shift
variable (F : Type*) [Field F] (n : ℕ) (a pi : F) (m : ℕ)

abbrev ContactAlgebra := KummerAlgebra F n (a * pi ^ m)

def contactRoot : ContactAlgebra F n a pi m := kummerRoot F n (a * pi ^ m)

/-- The change of defining order m -> m+n is an actual homomorphism of
complete generic fiber algebras, including reducible fibers. -/
def contactShiftHom : ContactAlgebra F n a pi (m + n) →ₐ[F] ContactAlgebra F n a pi m :=
  AdjoinRoot.liftHom (kummerPolynomial F n (a * pi ^ (m + n)))
    (algebraMap F (ContactAlgebra F n a pi m) pi * contactRoot F n a pi m) (by
      simp only [kummerPolynomial, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      dsimp only [contactRoot]
      rw [mul_pow, ← map_pow, kummerRoot_pow]
      rw [← map_mul]
      have hs : pi ^ n * (a * pi ^ m) = a * pi ^ (m + n) := by rw [pow_add]; ring
      rw [hs, sub_self])

@[simp] theorem contactShiftHom_root :
    contactShiftHom F n a pi m (contactRoot F n a pi (m + n)) =
      algebraMap F (ContactAlgebra F n a pi m) pi * contactRoot F n a pi m :=
  AdjoinRoot.liftHom_root _ _

def contactUnshiftHom (hpi : pi ≠ 0) :
    ContactAlgebra F n a pi m →ₐ[F] ContactAlgebra F n a pi (m + n) :=
  AdjoinRoot.liftHom (kummerPolynomial F n (a * pi ^ m))
    (algebraMap F (ContactAlgebra F n a pi (m + n)) pi⁻¹ * contactRoot F n a pi (m + n)) (by
      simp only [kummerPolynomial, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      dsimp only [contactRoot]
      rw [mul_pow, ← map_pow, kummerRoot_pow, ← map_mul]
      have hs : pi⁻¹ ^ n * (a * pi ^ (m + n)) = a * pi ^ m := by
        rw [pow_add, inv_pow]
        field_simp
        <;> ring
      rw [hs, sub_self])

@[simp] theorem contactUnshiftHom_root (hpi : pi ≠ 0) :
    contactUnshiftHom F n a pi m hpi (contactRoot F n a pi m) =
      algebraMap F (ContactAlgebra F n a pi (m + n)) pi⁻¹ * contactRoot F n a pi (m + n) :=
  AdjoinRoot.liftHom_root _ _

theorem contactShift_comp_unshift (hpi : pi ≠ 0) :
    (contactShiftHom F n a pi m).comp (contactUnshiftHom F n a pi m hpi) =
      AlgHom.id F (ContactAlgebra F n a pi m) := by
  apply AdjoinRoot.algHom_ext
  change contactShiftHom F n a pi m
    (contactUnshiftHom F n a pi m hpi (contactRoot F n a pi m)) = contactRoot F n a pi m
  rw [contactUnshiftHom_root, map_mul, AlgHom.commutes, contactShiftHom_root,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hpi, map_one, one_mul]

theorem contactUnshift_comp_shift (hpi : pi ≠ 0) :
    (contactUnshiftHom F n a pi m hpi).comp (contactShiftHom F n a pi m) =
      AlgHom.id F (ContactAlgebra F n a pi (m + n)) := by
  apply AdjoinRoot.algHom_ext
  change contactUnshiftHom F n a pi m hpi
    (contactShiftHom F n a pi m (contactRoot F n a pi (m + n))) = contactRoot F n a pi (m + n)
  rw [contactShiftHom_root, map_mul, AlgHom.commutes, contactUnshiftHom_root,
    ← mul_assoc, ← map_mul, mul_inv_cancel₀ hpi, map_one, one_mul]

def contactShiftEquiv (hpi : pi ≠ 0) :
    ContactAlgebra F n a pi (m + n) ≃ₐ[F] ContactAlgebra F n a pi m :=
  AlgEquiv.ofAlgHom (contactShiftHom F n a pi m)
    (contactUnshiftHom F n a pi m hpi)
    (contactShift_comp_unshift F n a pi m hpi)
    (contactUnshift_comp_shift F n a pi m hpi)

@[simp] theorem contactShiftEquiv_root (hpi : pi ≠ 0) :
    contactShiftEquiv F n a pi m hpi (contactRoot F n a pi (m + n)) =
      algebraMap F (ContactAlgebra F n a pi m) pi * contactRoot F n a pi m :=
  contactShiftHom_root F n a pi m

def contactNormalizedVector (i : ℕ) : ContactAlgebra F n a pi m :=
  (pi ^ floorWeight n m i)⁻¹ • contactRoot F n a pi m ^ i

/-- The normalizing vectors agree under the actual equivalence, even though
the nonnormal defining orders have different indices. -/
theorem contactShift_normalizedVector (hn : 0 < n) (hpi : pi ≠ 0) (i : ℕ) :
    contactShiftEquiv F n a pi m hpi (contactNormalizedVector F n a pi (m + n) i) =
      contactNormalizedVector F n a pi m i := by
  unfold contactNormalizedVector
  have hpow : contactShiftEquiv F n a pi m hpi (contactRoot F n a pi (m + n) ^ i) =
      pi ^ i • contactRoot F n a pi m ^ i := by
    rw [map_pow, contactShiftEquiv_root, mul_pow, ← map_pow]
    rw [Algebra.smul_def]
  rw [map_smul, hpow, smul_smul, floorWeight_periodic hn]
  have hs : (pi ^ (floorWeight n m i + i))⁻¹ * pi ^ i = (pi ^ floorWeight n m i)⁻¹ := by
    rw [pow_add, mul_inv_rev]
    field_simp
    <;> ring
  rw [hs]

end Shift

section IntegralShift
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  (n : ℕ) (a pi : F) (m : ℕ)

/-- The generic-fiber equivalence restricts to an actual equivalence of maximal
integral closures. Its R-algebra nature proves preservation of integrality. -/
def contactShiftIntegralEquiv (hpi : pi ≠ 0) :
    integralClosure R (ContactAlgebra F n a pi (m + n)) ≃ₐ[R]
      integralClosure R (ContactAlgebra F n a pi m) :=
  ((contactShiftEquiv F n a pi m hpi).restrictScalars R).mapIntegralClosure

@[simp] theorem contactShiftIntegralEquiv_coe (hpi : pi ≠ 0)
    (z : integralClosure R (ContactAlgebra F n a pi (m + n))) :
    (contactShiftIntegralEquiv (R := R) n a pi m hpi z : ContactAlgebra F n a pi m) =
      contactShiftEquiv F n a pi m hpi (z : ContactAlgebra F n a pi (m + n)) := rfl

end IntegralShift
end ArithCoh.Parshin.FermatTameNormalization
