import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Row Z15 `hdual` (R4): membership in a fractional ideal of a Dedekind domain by orders (worker wF1)

Pure algebra (Mathlib's `FractionalIdeal.count`). `B` a Dedekind domain, `F = Frac B`.
* **`zd_mem_iff_count`**: for `J ≠ 0`, `z ≠ 0`: `z ∈ J ↔ ∀ v, count v J ≤ count v (z)`;
* `zdDivIdeal n = ∏ v^{n v}` (`n : HeightOneSpectrum B →₀ ℤ`), `zdDivIdeal_ne_zero`, `count_zdDivIdeal`,
  **`zd_mem_zdDivIdeal_iff`**: `z ∈ ∏ v^{n v} ↔ z = 0 ∨ ∀ v, n v ≤ count v (z)`;
* **`zd_eq_zdDivIdeal`**: a subset of `F` described by orders `n` is the fractional ideal `∏ v^{n v}`.
-/

noncomputable section
set_option autoImplicit false
open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {B F : Type*} [CommRing B] [IsDedekindDomain B] [Field F] [Algebra B F] [IsFractionRing B F]

/-- The order of `z ∈ F` at `v` (the count of the principal fractional ideal `(z)`). -/
abbrev zdOrd (v : HeightOneSpectrum B) (z : F) : ℤ := count F v (spanSingleton B⁰ z)

theorem zd_le_one_of_count_nonneg {N : FractionalIdeal B⁰ F} (hN : N ≠ 0)
    (h : ∀ v : HeightOneSpectrum B, 0 ≤ count F v N) : N ≤ 1 := by
  rw [← finprod_heightOneSpectrum_factorization' F hN]
  refine finprod_induction (fun I : FractionalIdeal B⁰ F => I ≤ 1) le_rfl
    (fun _ _ h1 h2 => mul_le_one' h1 h2) fun v => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (h v)
  rw [hn, zpow_natCast]
  exact pow_le_one' (coeIdeal_le_one) n

/-- **Membership by orders** in a nonzero fractional ideal of a Dedekind domain. -/
theorem zd_mem_iff_count {J : FractionalIdeal B⁰ F} (hJ : J ≠ 0) {z : F} (hz : z ≠ 0) :
    z ∈ J ↔ ∀ v : HeightOneSpectrum B, count F v J ≤ zdOrd v z := by
  have hs : spanSingleton B⁰ z ≠ 0 := spanSingleton_ne_zero_iff.mpr hz
  rw [← spanSingleton_le_iff_mem]
  constructor
  · exact fun h v => count_mono F v hs h
  · intro h
    have hN : J⁻¹ * spanSingleton B⁰ z ≠ 0 := mul_ne_zero (inv_ne_zero hJ) hs
    have hle := zd_le_one_of_count_nonneg hN fun v => by
      rw [count_mul F v (inv_ne_zero hJ) hs, count_inv]
      linarith [h v]
    calc spanSingleton B⁰ z = J * (J⁻¹ * spanSingleton B⁰ z) := by
          rw [← mul_assoc, mul_inv_cancel₀ hJ, one_mul]
      _ ≤ J * 1 := mul_le_mul_right hle J
      _ = J := mul_one J

/-- The fractional ideal `∏ v^{n v}` of a divisor `n`. -/
def zdDivIdeal (n : HeightOneSpectrum B →₀ ℤ) : FractionalIdeal B⁰ F :=
  n.prod fun v e => (v.asIdeal : FractionalIdeal B⁰ F) ^ e

theorem zdDivIdeal_ne_zero (n : HeightOneSpectrum B →₀ ℤ) : (zdDivIdeal n : FractionalIdeal B⁰ F) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)

theorem count_zdDivIdeal (n : HeightOneSpectrum B →₀ ℤ) (v : HeightOneSpectrum B) :
    count F v (zdDivIdeal n : FractionalIdeal B⁰ F) = n v :=
  count_finsuppProd F v n

/-- **`z ∈ ∏ v^{n v} ↔ z = 0 ∨ ∀ v, n v ≤ ord_v z`.** -/
theorem zd_mem_zdDivIdeal_iff (n : HeightOneSpectrum B →₀ ℤ) (z : F) :
    z ∈ (zdDivIdeal n : FractionalIdeal B⁰ F) ↔ z = 0 ∨ ∀ v, n v ≤ zdOrd v z := by
  by_cases hz : z = 0
  · simp only [hz, true_or, iff_true]; exact zero_mem _
  · rw [zd_mem_iff_count (zdDivIdeal_ne_zero n) hz]
    simp only [count_zdDivIdeal, hz, false_or]

/-- **A subset of `F` cut out by orders is a fractional ideal**: `S = ∏ v^{n v}`. -/
theorem zd_eq_zdDivIdeal (n : HeightOneSpectrum B →₀ ℤ) (S : Set F)
    (hS : ∀ z, z ∈ S ↔ z = 0 ∨ ∀ v, n v ≤ zdOrd v z) :
    ((zdDivIdeal n : FractionalIdeal B⁰ F) : Set F) = S :=
  Set.ext fun z => (zd_mem_zdDivIdeal_iff n z).trans (hS z).symm

/-- The order of a fractional ideal cut out by orders: `count v J = n v` when `J = {z : n ≤ ord z}`. -/
theorem zd_count_of_mem_iff (n : HeightOneSpectrum B →₀ ℤ) (J : FractionalIdeal B⁰ F)
    (hJ : ∀ z, z ∈ J ↔ z = 0 ∨ ∀ v, n v ≤ zdOrd v z) (v : HeightOneSpectrum B) :
    count F v J = n v := by
  have : J = zdDivIdeal n := by
    ext z; rw [hJ, zd_mem_zdDivIdeal_iff]
  rw [this, count_zdDivIdeal]

end ArithCoh.Deligne.FRR
