module
public import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatTameNormalization

section Fourier
variable {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (ζ : F)
  (hζ : IsPrimitiveRoot ζ n)
include hn hζ

/-- Orthogonality is proved by the finite geometric sum in the scalar field. -/
theorem kummer_character_sum (i k : Fin n) :
    (∑ j : Fin n, ζ ^ (j.val * (n - i.val + k.val))) =
      if i = k then (n : F) else 0 := by
  classical
  by_cases hik : i = k
  · subst k
    simp only [if_pos rfl]
    have he : n - i.val + i.val = n := by omega
    simp [he, Nat.mul_comm, pow_mul, hζ.pow_eq_one]
  · rw [if_neg hik]
    let d := n - i.val + k.val
    have hdpos : 0 < d := by dsimp [d]; omega
    have hdlt : d < n * 2 := by dsimp [d]; omega
    have hndvd : ¬ n ∣ d := by
      rintro ⟨t, ht⟩
      have htpos : 0 < t := by
        by_contra h
        have htzero : t = 0 := by omega
        rw [htzero, mul_zero] at ht
        omega
      have htlt : t < 2 := by
        by_contra h
        have hm := Nat.mul_le_mul_left n (show 2 ≤ t by omega)
        omega
      have htone : t = 1 := by omega
      have hvals : i.val = k.val := by dsimp [d] at ht; rw [htone, mul_one] at ht; omega
      exact hik (Fin.ext hvals)
    have hne : ζ ^ d ≠ 1 := fun h => hndvd ((hζ.pow_eq_one_iff_dvd d).mp h)
    have hpow : (ζ ^ d) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm d n, pow_mul, hζ.pow_eq_one, one_pow]
    have hs : (∑ j ∈ Finset.range n, (ζ ^ d) ^ j) = 0 := by
      have hg := mul_geom_sum (ζ ^ d) n
      rw [hpow, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hne)
    rw [← @Finset.sum_range F _ n (fun j => ζ ^ (j * d))]
    simpa only [← pow_mul, Nat.mul_comm] using hs

end Fourier

section Action
variable (F : Type*) [Field F] (n : ℕ) (c : F) (hn : 0 < n)
  (ζ : F) (hζ : IsPrimitiveRoot ζ n)

def kummerCyclicRotation (j : Fin n) :
    KummerAlgebra F n c ≃ₐ[F] KummerAlgebra F n c :=
  kummerRotation F n c hn (ζ ^ j.val) (by
    rw [← pow_mul, Nat.mul_comm j.val n, pow_mul, hζ.pow_eq_one, one_pow])

theorem kummerCyclicRotation_basis (j k : Fin n) :
    kummerCyclicRotation F n c hn ζ hζ j (kummerBasis F n c hn k) =
      ζ ^ (j.val * k.val) • kummerBasis F n c hn k := by
  rw [kummerBasis_apply]
  rw [map_pow]
  simp only [kummerCyclicRotation, kummerRotation_root]
  rw [mul_pow, ← map_pow, ← pow_mul, Algebra.smul_def]

/-- The cyclic average uses an actual scalar inverse of `n`. -/
def kummerProjector (invn : F) (i : Fin n) :
    KummerAlgebra F n c →ₗ[F] KummerAlgebra F n c :=
  invn • ∑ j : Fin n, ζ ^ (j.val * (n - i.val)) •
    (kummerCyclicRotation F n c hn ζ hζ j).toLinearMap

theorem kummerProjector_apply (invn : F) (i : Fin n) (z : KummerAlgebra F n c) :
    kummerProjector F n c hn ζ hζ invn i z =
      invn • ∑ j : Fin n, ζ ^ (j.val * (n - i.val)) •
        kummerCyclicRotation F n c hn ζ hζ j z := by
  simp [kummerProjector]

theorem kummerProjector_basis (invn : F) (hinv : invn * (n : F) = 1)
    (i k : Fin n) :
    kummerProjector F n c hn ζ hζ invn i (kummerBasis F n c hn k) =
      if i = k then kummerBasis F n c hn k else 0 := by
  classical
  rw [kummerProjector_apply]
  simp_rw [kummerCyclicRotation_basis, smul_smul, ← pow_add, ← Nat.mul_add]
  rw [← Finset.sum_smul, kummer_character_sum hn ζ hζ]
  by_cases hik : i = k <;> simp [hik, smul_smul, hinv]

/-- The cyclic average is the genuine coordinate projection in the quotient basis. -/
theorem kummerProjector_coordinate (invn : F) (hinv : invn * (n : F) = 1)
    (i : Fin n) (z : KummerAlgebra F n c) :
    kummerProjector F n c hn ζ hζ invn i z =
      (kummerBasis F n c hn).repr z i • kummerBasis F n c hn i := by
  classical
  conv_lhs => rw [← (kummerBasis F n c hn).sum_repr z]
  simp only [map_sum, map_smul, kummerProjector_basis F n c hn ζ hζ invn hinv]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

end Action

section Integrality
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] (n : ℕ) (c : F) (hn : 0 < n)
  (ζ invn : R) (hζ : IsPrimitiveRoot ζ n)
include ζ hζ

theorem kummerProjector_integral (i : Fin n) {z : KummerAlgebra F n c}
    (hz : IsIntegral R z) :
    IsIntegral R (kummerProjector F n c hn (algebraMap R F ζ)
      (hζ.map_of_injective (IsFractionRing.injective R F)) (algebraMap R F invn) i z) := by
  rw [kummerProjector_apply, algebraMap_smul]
  apply IsIntegral.smul
  apply IsIntegral.sum
  intro j _
  rw [← map_pow, algebraMap_smul]
  apply IsIntegral.smul
  exact hz.map ((kummerCyclicRotation F n c hn (algebraMap R F ζ)
    (hζ.map_of_injective (IsFractionRing.injective R F)) j).toAlgHom.restrictScalars R)

/-- Every individual coordinate term of an integral element is integral.
Only a primitive root and an integral inverse of `n` are supplied. -/
theorem integral_coordinate_term (hinv : invn * (n : R) = 1)
    (i : Fin n) {z : KummerAlgebra F n c} (hz : IsIntegral R z) :
    IsIntegral R ((kummerBasis F n c hn).repr z i • kummerBasis F n c hn i) := by
  have hinvF : algebraMap R F invn * (n : F) = 1 := by
    simpa using congrArg (algebraMap R F) hinv
  rw [← kummerProjector_coordinate F n c hn (algebraMap R F ζ)
    (hζ.map_of_injective (IsFractionRing.injective R F)) (algebraMap R F invn) hinvF]
  exact kummerProjector_integral n c hn ζ invn hζ i hz

end Integrality
end ArithCoh.Parshin.FermatTameNormalization
