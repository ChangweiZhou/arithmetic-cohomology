module

public import RequestProject.Mumford.RootDescent
public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import Mathlib.Data.Int.GCD

/-!
# Constructing an integral comparison from coprime powers

Two actual integral scalar comparisons at coprime powers construct a scalar
comparison of the original lattices by Bézout. No generic root or universal
unit is an input. Compatibility is needed only to recover both given powered
maps exactly. This file does not construct geometric Adams--Riemann--Roch
comparisons; those are the remaining inputs to its Mumford application.
-/

@[expose] public section
noncomputable section

open FractionalIdeal nonZeroDivisors

namespace ArithCoh.Mumford

variable {K : Type*} [Field K]

/-- The extended Euclidean algorithm fixes the comparison scalar. -/
def coprimeScalar (m n : ℕ) (c d : K) : K :=
  c ^ Nat.gcdA m n * d ^ Nat.gcdB m n

theorem coprimeScalar_ne_zero (m n : ℕ) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) :
    coprimeScalar m n c d ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hd)

theorem coprime_bezout {m n : ℕ} (hmn : m.Coprime n) :
    (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
  rw [← Nat.gcd_eq_gcd_ab, hmn]
  rfl

/-- Bézout recovers any supplied common root, with the fixed coefficients. -/
theorem coprimeScalar_of_powers {m n : ℕ} (hmn : m.Coprime n)
    {e : K} (he : e ≠ 0) : coprimeScalar m n (e ^ m) (e ^ n) = e := by
  unfold coprimeScalar
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ he, coprime_bezout hmn, zpow_one]

/-- Compatible powered maps have exactly the fixed Bézout map as common root. -/
theorem coprimeScalar_powers {m n : ℕ} (hmn : m.Coprime n)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) (hcompat : c ^ n = d ^ m) :
    coprimeScalar m n c d ^ m = c ∧ coprimeScalar m n c d ^ n = d := by
  obtain ⟨e, hce, hde⟩ := (pow_eq_pow_iff_of_coprime hmn.symm).mp hcompat
  have he : e ≠ 0 := by
    by_cases hm : m = 0
    · have hn : n = 1 := by simpa [hm] using hmn
      simpa [hde, hn] using hd
    · intro he
      apply hc
      rw [hce, he, zero_pow hm]
  rw [hce, hde, coprimeScalar_of_powers hmn he]
  exact ⟨rfl, rfl⟩

/-- A common root is unique, even when either exponent is zero. -/
theorem coprime_commonRoot_unique {m n : ℕ} (hmn : m.Coprime n)
    {e f : K} (he : e ≠ 0) (hf : f ≠ 0)
    (hm : e ^ m = f ^ m) (hn : e ^ n = f ^ n) : e = f := by
  rw [← coprimeScalar_of_powers hmn he, hm, hn, coprimeScalar_of_powers hmn hf]

section Lattices

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K]

/-- Principal fractional ideals respect integer powers, including inverses. -/
theorem spanSingleton_zpow (c : K) (a : ℤ) :
    spanSingleton R⁰ (c ^ a) = (spanSingleton R⁰ c) ^ a := by
  cases a with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      (spanSingleton_pow (S := R⁰) c n).symm
  | negSucc n => simp only [zpow_negSucc, spanSingleton_inv, spanSingleton_pow]

/-- The ratio of two nonzero lattices carries each actual powered comparison. -/
theorem latticeRatio_power {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {m : ℕ} {c : K} (hm : spanSingleton R⁰ c * I ^ m = J ^ m) :
    (J * I⁻¹) ^ m = spanSingleton R⁰ c := by
  rw [mul_pow, ← hm, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero m hI), mul_one]

/-- Two coprime powered integral comparisons construct the original comparison.
The powered scalars need not be compatible: compatibility controls recovery of
the original maps, not existence of an integral isomorphism. -/
theorem coprimeScalar_lattice {m n : ℕ} (hmn : m.Coprime n)
    {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    {c d : K} (_hc : c ≠ 0) (_hd : d ≠ 0)
    (hm : spanSingleton R⁰ c * I ^ m = J ^ m)
    (hn : spanSingleton R⁰ d * I ^ n = J ^ n) :
    spanSingleton R⁰ (coprimeScalar m n c d) * I = J := by
  have hQ : J * I⁻¹ ≠ 0 := mul_ne_zero hJ (inv_ne_zero hI)
  have hratio : J * I⁻¹ = spanSingleton R⁰ (coprimeScalar m n c d) := by
    calc
      J * I⁻¹ = (J * I⁻¹) ^
          ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) := by
        rw [coprime_bezout hmn, zpow_one]
      _ = ((J * I⁻¹) ^ m) ^ Nat.gcdA m n *
          ((J * I⁻¹) ^ n) ^ Nat.gcdB m n := by
        rw [zpow_add₀ hQ, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = (spanSingleton R⁰ c) ^ Nat.gcdA m n *
          (spanSingleton R⁰ d) ^ Nat.gcdB m n := by
        rw [latticeRatio_power hI hm, latticeRatio_power hI hn]
      _ = spanSingleton R⁰ (coprimeScalar m n c d) := by
        rw [← spanSingleton_zpow, ← spanSingleton_zpow,
          spanSingleton_mul_spanSingleton, coprimeScalar]
  rw [← hratio, mul_assoc, inv_mul_cancel₀ hI, mul_one]

/-- The actual integral linear equivalence has coordinate multiplication by the
computed Bézout scalar. It is not chosen from an equality of ideal classes. -/
def coprimeLatticeEquiv {m n : ℕ} (hmn : m.Coprime n)
    {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : spanSingleton R⁰ c * I ^ m = J ^ m)
    (hn : spanSingleton R⁰ d * I ^ n = J ^ n) :
    (I : Submodule R K) ≃ₗ[R] (J : Submodule R K) :=
  SerreLambda.scalarLatticeEquiv (R := R) (coprimeScalar m n c d)
    (coprimeScalar_ne_zero m n hc hd) (I : Submodule R K) (J : Submodule R K) (by
      have h := congrArg (fun A : FractionalIdeal R⁰ K => (A : Submodule R K))
        (coprimeScalar_lattice hmn hI hJ hc hd hm hn)
      simpa only [coe_mul, coe_spanSingleton] using h.symm)

@[simp] theorem coprimeLatticeEquiv_apply {m n : ℕ} (hmn : m.Coprime n)
    {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (hm : spanSingleton R⁰ c * I ^ m = J ^ m)
    (hn : spanSingleton R⁰ d * I ^ n = J ^ n) (x : (I : Submodule R K)) :
    (coprimeLatticeEquiv hmn hI hJ hc hd hm hn x : K) =
      coprimeScalar m n c d * x := rfl

end Lattices
end ArithCoh.Mumford
