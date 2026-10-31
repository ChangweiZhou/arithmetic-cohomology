import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # Roadmap M2 (Lane K): orders in a DVR and Krull's unit criterion in a UFD

Pure algebra for the Weil–Cartier comparison.

* `frrCanonicalOrd R K : Kˣ →* Multiplicative ℤ`: the normalized order of a DVR `R` on its fraction
  field `K`, with `frrCanonicalOrd_spec` (`f = u·ϖ^{ord f}`), `frrCanonicalOrd_eq` (any irreducible
  `ϖ'` and unit `u` with `f = u·ϖ'^k` give `ord f = k`), and `frrCanonicalOrd_eq_zero_iff`.
* `frrCanonical_ufd_unit_of_local`: in a UFD `R ⊆ K`, a nonzero `g ∈ K` such that, for every prime
  `π`, both `g` and `g⁻¹` are `r/s` with `π ∤ s`, is a unit of `R`.
-/
noncomputable section
set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Faltings.CanonicalCartier

section DVR
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- A fixed uniformizer. -/
def frrCanonicalUniformizer : R := (IsDiscreteValuationRing.exists_irreducible R).choose

theorem frrCanonicalUniformizer_irreducible : Irreducible (frrCanonicalUniformizer R) :=
  (IsDiscreteValuationRing.exists_irreducible R).choose_spec

variable {R K}

theorem frrCanonical_alg_ne_zero {ϖ : R} (h : Irreducible ϖ) : algebraMap R K ϖ ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h.ne_zero)

/-- Existence of `f = u · ϖ^k`. -/
theorem frrCanonical_exists_unit_zpow {ϖ : R} (hϖ : Irreducible ϖ) (f : K) (hf : f ≠ 0) :
    ∃ (u : Rˣ) (k : ℤ), f = algebraMap R K (u : R) * (algebraMap R K ϖ) ^ k := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; exact hf (by simp)
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  refine ⟨u * v⁻¹, (m : ℤ) - n, ?_⟩
  have hπ := frrCanonical_alg_ne_zero (K := K) hϖ
  have hv : algebraMap R K (v : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero v.ne_zero)
  simp only [Units.val_mul, map_mul, map_units_inv, map_pow]
  rw [zpow_sub₀ hπ, zpow_natCast, zpow_natCast]
  field_simp

/-- Uniqueness of the exponent. -/
theorem frrCanonical_zpow_unique {ϖ : R} (hϖ : Irreducible ϖ) (u v : Rˣ) (k l : ℤ)
    (h : algebraMap R K (u : R) * (algebraMap R K ϖ) ^ k =
      algebraMap R K (v : R) * (algebraMap R K ϖ) ^ l) : k = l := by
  have hπ := frrCanonical_alg_ne_zero (K := K) hϖ
  have hinj := IsFractionRing.injective R K
  -- reduce to `ϖ^n` being a unit image
  have key : ∀ (n : ℕ) (w : Rˣ), (algebraMap R K ϖ) ^ n = algebraMap R K (w : R) → n = 0 := by
    intro n w hw
    rw [← map_pow] at hw
    have hw' := hinj hw
    by_contra hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hunit : IsUnit (ϖ ^ (n' + 1)) := hw' ▸ w.isUnit
    exact hϖ.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self ϖ (Nat.succ_ne_zero n')) hunit)
  have hu : algebraMap R K (u : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero u.ne_zero)
  have hv : algebraMap R K (v : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero v.ne_zero)
  have hui : algebraMap R K ((u⁻¹ : Rˣ) : R) = (algebraMap R K (u : R))⁻¹ :=
    map_units_inv (algebraMap R K) u
  have h1 : (algebraMap R K ϖ) ^ (k - l) = algebraMap R K ((v * u⁻¹ : Rˣ) : R) := by
    rw [Units.val_mul, map_mul, hui, zpow_sub₀ hπ, div_eq_iff (zpow_ne_zero l hπ)]
    calc (algebraMap R K ϖ) ^ k
        = (algebraMap R K (u : R))⁻¹ * (algebraMap R K (u : R) * (algebraMap R K ϖ) ^ k) := by
          field_simp
      _ = _ := by rw [h]; ring
  rcases Int.eq_nat_or_neg (k - l) with ⟨n, hn | hn⟩
  · rw [hn, zpow_natCast] at h1
    have := key n _ h1
    omega
  · rw [hn, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv] at h1
    have h2 : (algebraMap R K ϖ) ^ n = algebraMap R K (((v * u⁻¹)⁻¹ : Rˣ) : R) := by
      rw [h1, map_units_inv (algebraMap R K)]
    have := key n _ h2
    omega

variable (R) in
/-- The order of a nonzero element (exponent of the fixed uniformizer). -/
def frrCanonicalOrdFun (f : Kˣ) : ℤ :=
  (frrCanonical_exists_unit_zpow (frrCanonicalUniformizer_irreducible R) (f : K)
    f.ne_zero).choose_spec.choose

theorem frrCanonicalOrdFun_spec (f : Kˣ) : ∃ u : Rˣ,
    (f : K) = algebraMap R K (u : R) *
      (algebraMap R K (frrCanonicalUniformizer R)) ^ frrCanonicalOrdFun R f :=
  ⟨_, (frrCanonical_exists_unit_zpow (frrCanonicalUniformizer_irreducible R) (f : K)
    f.ne_zero).choose_spec.choose_spec⟩

/-- Any presentation `f = u · ϖ'^k` computes the order. -/
theorem frrCanonicalOrdFun_eq (f : Kˣ) {ϖ' : R} (hϖ' : Irreducible ϖ') (u : Rˣ) (k : ℤ)
    (h : (f : K) = algebraMap R K (u : R) * (algebraMap R K ϖ') ^ k) :
    frrCanonicalOrdFun R f = k := by
  have hϖ := frrCanonicalUniformizer_irreducible R
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ'
  -- ϖ' = ϖ * w
  obtain ⟨u0, hu0⟩ := frrCanonicalOrdFun_spec (R := R) (K := K) f
  apply frrCanonical_zpow_unique (K := K) hϖ u0 (u * w ^ k) _ _
  rw [← hu0, h, ← hw, map_mul, mul_zpow, Units.val_mul, map_mul]
  have hwz : algebraMap R K (((w ^ k : Rˣ)) : R) = (algebraMap R K (w : R)) ^ k := by
    rcases Int.eq_nat_or_neg k with ⟨n, hn | hn⟩
    · subst hn; simp
    · subst hn
      rw [zpow_neg, zpow_natCast, map_units_inv (algebraMap R K),
        Units.val_pow_eq_pow_val, map_pow, zpow_neg, zpow_natCast]
  rw [hwz]
  ring

theorem frrCanonicalOrdFun_mul (f g : Kˣ) :
    frrCanonicalOrdFun R (f * g) = frrCanonicalOrdFun R f + frrCanonicalOrdFun R g := by
  obtain ⟨u, hu⟩ := frrCanonicalOrdFun_spec (R := R) (K := K) f
  obtain ⟨v, hv⟩ := frrCanonicalOrdFun_spec (R := R) (K := K) g
  apply frrCanonicalOrdFun_eq (f * g) (frrCanonicalUniformizer_irreducible R) (u * v)
  rw [Units.val_mul, hu, hv, Units.val_mul, map_mul,
    zpow_add₀ (frrCanonical_alg_ne_zero (frrCanonicalUniformizer_irreducible R))]
  ring

variable (R K)
/-- **The order homomorphism** `Kˣ → ℤ` of the DVR `R`. -/
def frrCanonicalOrd : Kˣ →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (frrCanonicalOrdFun R f)
  map_one' := by
    rw [frrCanonicalOrdFun_eq (R := R) (1 : Kˣ) (frrCanonicalUniformizer_irreducible R) 1 0
      (by simp)]
    rfl
  map_mul' f g := by
    rw [frrCanonicalOrdFun_mul]; rfl
variable {R K}

theorem frrCanonicalOrd_apply (f : Kˣ) :
    Multiplicative.toAdd (frrCanonicalOrd R K f) = frrCanonicalOrdFun R f := rfl

/-- Order zero means unit of `R`. -/
theorem frrCanonicalOrd_eq_zero_iff (f : Kˣ) :
    Multiplicative.toAdd (frrCanonicalOrd R K f) = 0 ↔ ∃ u : Rˣ, (f : K) = algebraMap R K (u : R) := by
  rw [frrCanonicalOrd_apply]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := frrCanonicalOrdFun_spec (R := R) (K := K) f
    exact ⟨u, by rw [hu, h, zpow_zero, mul_one]⟩
  · rintro ⟨u, hu⟩
    exact frrCanonicalOrdFun_eq f (frrCanonicalUniformizer_irreducible R) u 0 (by rw [hu]; simp)

/-- An irreducible element has order one. -/
theorem frrCanonicalOrd_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (f : Kˣ)
    (hf : (f : K) = algebraMap R K ϖ) : Multiplicative.toAdd (frrCanonicalOrd R K f) = 1 := by
  rw [frrCanonicalOrd_apply]
  exact frrCanonicalOrdFun_eq f hϖ 1 1 (by rw [hf]; simp)

end DVR

section Krull
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Krull's unit criterion in a UFD.** -/
theorem frrCanonical_ufd_unit_of_local (g : K) (hg : g ≠ 0)
    (H : ∀ π : R, Prime π →
      (∃ r s : R, ¬ π ∣ s ∧ g * algebraMap R K s = algebraMap R K r) ∧
      (∃ r s : R, ¬ π ∣ s ∧ g⁻¹ * algebraMap R K s = algebraMap R K r)) :
    ∃ u : Rˣ, g = algebraMap R K (u : R) := by
  have hinj := IsFractionRing.injective R K
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) g
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; exact hg (by simp)
  obtain ⟨a', b', c, hrel, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha0 b
  have hc0 : c ≠ 0 := left_ne_zero_of_mul ha0
  have ha'0 : a' ≠ 0 := right_ne_zero_of_mul ha0
  have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hb0
  have hcK : algebraMap R K c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc0)
  have ha'K : algebraMap R K a' ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha'0)
  have hb'K : algebraMap R K b' ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb'0)
  have hg' : algebraMap R K (c * a') / algebraMap R K (c * b') =
      algebraMap R K a' / algebraMap R K b' := by
    rw [map_mul, map_mul]; field_simp
  rw [hg'] at H ⊢
  -- a prime factor of `x` dividing `y * s` with `π ∤ s` contradicts coprimality
  have hb'unit : IsUnit b' := by
    by_contra hnu
    obtain ⟨π, hπirr, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb'0
    have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
    obtain ⟨⟨r, s, hs, hrs⟩, -⟩ := H π hπ
    have : a' * s = b' * r := by
      apply hinj
      rw [map_mul, map_mul, ← hrs]
      field_simp
    have hπas : π ∣ a' * s := this ▸ dvd_mul_of_dvd_left hπb r
    have hπa : π ∣ a' := (hπ.dvd_or_dvd hπas).resolve_right hs
    exact hπirr.not_isUnit (hrel hπa hπb)
  have ha'unit : IsUnit a' := by
    by_contra hnu
    obtain ⟨π, hπirr, hπa⟩ := WfDvdMonoid.exists_irreducible_factor hnu ha'0
    have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπirr
    obtain ⟨-, ⟨r, s, hs, hrs⟩⟩ := H π hπ
    have : b' * s = a' * r := by
      apply hinj
      rw [map_mul, map_mul, ← hrs]
      field_simp
    have hπbs : π ∣ b' * s := this ▸ dvd_mul_of_dvd_left hπa r
    have hπb : π ∣ b' := (hπ.dvd_or_dvd hπbs).resolve_right hs
    exact hπirr.not_isUnit (hrel hπa hπb)
  obtain ⟨ua, rfl⟩ := ha'unit
  obtain ⟨ub, rfl⟩ := hb'unit
  refine ⟨ua * ub⁻¹, ?_⟩
  rw [Units.val_mul, map_mul, div_eq_mul_inv]
  rw [map_units_inv (algebraMap R K)]

end Krull

end ArithCoh.Faltings.CanonicalCartier
