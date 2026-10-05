module

public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Root descent over a Dedekind domain

Part I of the generic-section route to the global Mumford isomorphism
(`docs/MUM_GENERIC_SECTION_DESCENT_2026-10-04.md`, section 1).

Let `R` be a Dedekind domain with fraction field `K`.

* **Fractional-ideal form.** `nthPower_lattice_eq_one_implies_lattice_eq_one`: if `J ^ N = 1` for a
  fractional ideal `J` and `N ≠ 0`, then `J = 1`. The group of fractional ideals is free abelian on
  the height-one primes (`finprod_heightOneSpectrum_factorization'`), so it has no torsion. At each
  prime, `N · ord_v(J) = 0` forces `ord_v(J) = 0`.
* `eq_spanSingleton_of_pow_eq_spanSingleton_pow`: if `I ^ N = (a ^ N)` with the root `a ∈ K^×`
  given, then `I = (a)`.
* `exists_generator_iff_exists_generic_root`: if `I ^ N = (b)`, then `I` is principal iff `b` is an
  `N`-th power in `K^×` up to a unit of `R`. **The class-group obstruction to extracting an `N`-th
  root is therefore detected entirely on the generic fibre.** Once a generic root of `b` is
  specified (for the Mumford line: the generic section `μ_K`, with `Φ_N` restricting to `μ_K^{⊗N}`),
  that obstruction vanishes.
* **Local form.** `exists_unit_eq_of_pow_eq_unit`: in an integrally closed domain, if `x ∈ K` and
  `x ^ N` is a unit of `R`, then `x` is a unit of `R`. Both `x` and `x⁻¹` are roots of monic
  polynomials `X^N - u^{±1}`. This is the statement at each local ring `R_v`, a discrete valuation
  ring. It needs no class-number hypothesis, and in fact no Dedekind hypothesis.

## The `H¹(μ_N)` objection

`H¹_fppf(Spec R, μ_N)` sits in `0 → R^×/R^{×N} → H¹(R, μ_N) → Cl(R)[N] → 0`. A class is a pair
`(I, b)` with `I ^ N = (b)`, modulo `(I, b) ~ (a I, a^N b)`, and it restricts to
`b ∈ K^×/K^{×N} = H¹(K, μ_N)`. The torsion of `Cl(R)` is a real obstruction to taking `N`-th roots
**in `Pic(R)`**. Here the restriction map `H¹(R, μ_N) → H¹(K, μ_N)` is injective, and this injectivity
is `eq_spanSingleton_of_pow_eq_spanSingleton_pow`: if `b = a ^ N`, then `(a⁻¹ I) ^ N = 1`, so
`I = (a)`. The descent problem below never asks for a root of an abstract class. It asks whether a
**given** rational section is integral, and the given section supplies the generic root.
-/

@[expose] public section

open IsDedekindDomain FractionalIdeal nonZeroDivisors

namespace ArithCoh.Mumford

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A fractional ideal whose order vanishes at every height-one prime is the unit ideal. -/
theorem fractionalIdeal_eq_one_of_count_eq_zero {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, count K v J = 0) : J = 1 := by
  rw [← finprod_heightOneSpectrum_factorization' K hJ]
  simp [h]

/-- `N · ord_v(J) = 0` with `N ≠ 0` forces `ord_v(J) = 0`. -/
theorem count_eq_zero_of_nsmul_count_eq_zero {N : ℕ} (hN : N ≠ 0) {J : FractionalIdeal R⁰ K}
    (v : HeightOneSpectrum R) (h : (N : ℤ) * count K v J = 0) : count K v J = 0 :=
  (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hN)

/-- **Root descent, fractional-ideal form.** The group of fractional ideals of a Dedekind domain is
torsion-free: `J ^ N = 1` with `N ≠ 0` implies `J = 1`. -/
theorem nthPower_lattice_eq_one_implies_lattice_eq_one {N : ℕ} (hN : N ≠ 0)
    {J : FractionalIdeal R⁰ K} (h : J ^ N = 1) : J = 1 := by
  have hJ : J ≠ 0 := by
    rintro rfl
    rw [zero_pow hN] at h
    exact zero_ne_one h
  refine fractionalIdeal_eq_one_of_count_eq_zero hJ fun v => ?_
  apply count_eq_zero_of_nsmul_count_eq_zero hN v
  rw [← count_pow K v N J, h, count_one]

/-- Two fractional ideals with equal `N`-th powers are equal (`N ≠ 0`). -/
theorem eq_of_pow_eq_pow {N : ℕ} (hN : N ≠ 0) {I J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    (h : I ^ N = J ^ N) : I = J := by
  have h1 : (I * J⁻¹) ^ N = 1 := by
    rw [mul_pow, h, inv_pow, mul_inv_cancel₀ (pow_ne_zero N hJ)]
  calc I = I * J⁻¹ * J := by rw [mul_assoc, inv_mul_cancel₀ hJ, mul_one]
    _ = J := by rw [nthPower_lattice_eq_one_implies_lattice_eq_one hN h1, one_mul]

/-- **Root descent with a specified generic root.** If `I ^ N = (a ^ N)` for a given `a ∈ K^×`,
then `I = (a)`. -/
theorem eq_spanSingleton_of_pow_eq_spanSingleton_pow {N : ℕ} (hN : N ≠ 0)
    {I : FractionalIdeal R⁰ K} {a : K} (ha : a ≠ 0) (h : I ^ N = spanSingleton R⁰ (a ^ N)) :
    I = spanSingleton R⁰ a := by
  refine eq_of_pow_eq_pow hN (spanSingleton_ne_zero_iff.mpr ha) ?_
  rw [h, spanSingleton_pow]

/-- A unit of `R` generates the unit fractional ideal. -/
theorem spanSingleton_algebraMap_unit (w : Rˣ) :
    spanSingleton R⁰ (algebraMap R K (w : R)) = (1 : FractionalIdeal R⁰ K) := by
  rw [← spanSingleton_one, spanSingleton_eq_spanSingleton]
  exact ⟨w⁻¹, by rw [Units.smul_def, Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]⟩

/-- **Where the class-group obstruction lives.** If `I ^ N = (b)` with `N ≠ 0`, then `I` is
principal iff `b` is an `N`-th power in `K` up to a unit of `R`. Principality of `I` is decided by
the generic Kummer class of `b`. -/
theorem exists_generator_iff_exists_generic_root {N : ℕ} (hN : N ≠ 0)
    {I : FractionalIdeal R⁰ K} {b : K} (h : I ^ N = spanSingleton R⁰ b) :
    (∃ a : K, I = spanSingleton R⁰ a) ↔ ∃ (a : K) (w : Rˣ), b = algebraMap R K w * a ^ N := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [spanSingleton_pow, spanSingleton_eq_spanSingleton] at h
    obtain ⟨w, hw⟩ := h
    exact ⟨a, w, by rw [← hw, Units.smul_def, Algebra.smul_def]⟩
  · rintro ⟨a, w, rfl⟩
    by_cases ha : a = 0
    · refine ⟨0, ?_⟩
      rw [ha, zero_pow hN, mul_zero, spanSingleton_zero] at h
      rw [spanSingleton_zero]
      exact (pow_eq_zero_iff hN).mp h
    refine ⟨a, eq_spanSingleton_of_pow_eq_spanSingleton_pow hN ha ?_⟩
    rw [h, ← spanSingleton_mul_spanSingleton, spanSingleton_algebraMap_unit, one_mul]

end Dedekind

section Local

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- **Root descent, local form.** In an integrally closed domain `R` with fraction field `K`, if
`x ∈ K` and `x ^ N` is a unit of `R` (`N ≠ 0`), then `x` is a unit of `R`. -/
theorem exists_unit_eq_of_pow_eq_unit {N : ℕ} (hN : N ≠ 0) {x : K} (u : Rˣ)
    (h : x ^ N = algebraMap R K u) : ∃ w : Rˣ, algebraMap R K w = x := by
  have hint : ∀ (y : K) (c : R), y ^ N = algebraMap R K c → ∃ a : R, algebraMap R K a = y :=
    fun y c hy => IsIntegrallyClosed.isIntegral_iff.mp
      ⟨Polynomial.X ^ N - Polynomial.C c, Polynomial.monic_X_pow_sub_C c hN, by simp [hy]⟩
  have hu : algebraMap R K (u : R) * algebraMap R K (u⁻¹ : Rˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hN] at h
    rw [← h, zero_mul] at hu
    exact zero_ne_one hu
  obtain ⟨a, ha⟩ := hint x u h
  obtain ⟨b, hb⟩ := hint x⁻¹ (u⁻¹ : Rˣ) (by rw [inv_pow, h]; exact inv_eq_of_mul_eq_one_right hu)
  have hab : a * b = 1 := IsFractionRing.injective R K (by rw [map_mul, ha, hb, mul_inv_cancel₀ hx,
    map_one])
  exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, ha⟩

end Local

end ArithCoh.Mumford
