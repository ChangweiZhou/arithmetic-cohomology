module

public import Mathlib

/-!
# Integral scalar eigenterms in a Kummer algebra

The algebra `E` may be split: only its structure as a nontrivial commutative
algebra over the fraction field is used. Taking the positive `n`th power
reduces integrality of `c * alpha^i` to integrality of a scalar. Injectivity
of the fraction field in `E` and normality of the DVR identify that scalar
with the image of the base ring.

The floor criterion is proved from fraction representations and the actual
DVR divisibility/additive valuation theorems. Neither a valuation test on
`E`, a proposed integral closure, nor its desired index is a hypothesis.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

section FractionMembership

variable {R F : Type*} [CommRing R] [Field F]
  [Algebra R F] [IsFractionRing R F]

/-- Membership of a fraction in the image of the ring is actual divisibility
of its numerator by its nonzero denominator. -/
theorem fraction_mem_range_iff_dvd {x y : R} (hy : y ≠ 0) :
    algebraMap R F x / algebraMap R F y ∈ Set.range (algebraMap R F) ↔ y ∣ x := by
  have hmapy : algebraMap R F y ≠ 0 :=
    by simpa only [map_zero] using (IsFractionRing.injective R F).ne hy
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply IsFractionRing.injective R F
    rw [map_mul]
    have h := congrArg (fun z : F => z * algebraMap R F y) hr
    change algebraMap R F r * algebraMap R F y =
      (algebraMap R F x / algebraMap R F y) * algebraMap R F y at h
    rw [div_mul_cancel₀ _ hmapy] at h
    simpa only [mul_comm] using h.symm
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr, map_mul]
    field_simp

end FractionMembership

section DVRDivisibility

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The floor appears by dividing a proved inequality of actual DVR
valuations. The unit factor contributes valuation zero. -/
theorem dvr_power_divisibility_floor {x y a pi : R} (hy : y ≠ 0)
    (ha : IsUnit a) (hpi : Irreducible pi) {n : ℕ} (hn : 0 < n)
    (i k : ℕ) :
    y ^ n ∣ x ^ n * a ^ i * pi ^ k ↔ y ∣ x * pi ^ (k / n) := by
  by_cases hx : x = 0
  · simp [hx, Nat.ne_of_gt hn]
  obtain ⟨r, u, hxr⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hpi
  obtain ⟨s, v, hys⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hpi
  have hxval : IsDiscreteValuationRing.addVal R x = (r : ℕ∞) :=
    IsDiscreteValuationRing.addVal_def x u hpi r hxr
  have hyval : IsDiscreteValuationRing.addVal R y = (s : ℕ∞) :=
    IsDiscreteValuationRing.addVal_def y v hpi s hys
  have hyn : IsDiscreteValuationRing.addVal R (y ^ n) = ((n * s : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_pow, hyval]
    simp [nsmul_eq_mul]
  have hxn : IsDiscreteValuationRing.addVal R (x ^ n * a ^ i * pi ^ k) =
      ((n * r + k : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, hxval,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (ha.pow i), hpi.addVal_pow]
    simp [nsmul_eq_mul]
  have hxq : IsDiscreteValuationRing.addVal R (x * pi ^ (k / n)) =
      ((r + k / n : ℕ) : ℕ∞) := by
    rw [IsDiscreteValuationRing.addVal_mul, hxval, hpi.addVal_pow]
    simp
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, hyn, hxn, hyval, hxq]
  norm_cast
  rw [Nat.mul_comm n s, ← Nat.le_div_iff_mul_le hn, Nat.mul_add_div hn]

end DVRDivisibility

section FractionFloor

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- The scalar nth-power criterion, derived in the fraction field without
supplying a valuation membership test. -/
theorem scalar_power_mem_range_iff {a pi : R} (ha : IsUnit a)
    (hpi : Irreducible pi) {n : ℕ} (hn : 0 < n) (c : F) (i m : ℕ) :
    c ^ n * (algebraMap R F a) ^ i * (algebraMap R F pi) ^ (m * i) ∈
        Set.range (algebraMap R F) ↔
      c * (algebraMap R F pi) ^ (i * m / n) ∈ Set.range (algebraMap R F) := by
  obtain ⟨x, y, hy, hfrac⟩ := IsFractionRing.div_surjective (A := R) c
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  rw [← hfrac]
  have hleft :
      (algebraMap R F x / algebraMap R F y) ^ n *
          (algebraMap R F a) ^ i * (algebraMap R F pi) ^ (m * i) =
        algebraMap R F (x ^ n * a ^ i * pi ^ (m * i)) /
          algebraMap R F (y ^ n) := by
    simp only [div_pow, map_mul, map_pow]
    ring
  have hright :
      (algebraMap R F x / algebraMap R F y) *
          (algebraMap R F pi) ^ (i * m / n) =
        algebraMap R F (x * pi ^ (i * m / n)) / algebraMap R F y := by
    simp only [map_mul, map_pow]
    ring
  rw [hleft, hright, fraction_mem_range_iff_dvd (pow_ne_zero n hy0),
    fraction_mem_range_iff_dvd hy0]
  simpa only [Nat.mul_comm i m] using dvr_power_divisibility_floor hy0 ha hpi hn i (m * i)

end FractionFloor

section KummerTerm

variable {R F E : Type*} [CommRing R] [CommRing F] [CommRing E]
  [Algebra R F] [Algebra F E]

/-- Exact nth power of the scalar eigenterm. This is valid in a split
commutative algebra and requires no irreducible polynomial. -/
theorem kummer_term_power {n m : ℕ} {a pi : R} {alpha : E}
    (halpha : alpha ^ n =
      algebraMap F E ((algebraMap R F a) * (algebraMap R F pi) ^ m))
    (c : F) (i : ℕ) :
    (algebraMap F E c * alpha ^ i) ^ n =
      algebraMap F E (c ^ n * (algebraMap R F a) ^ i *
        (algebraMap R F pi) ^ (m * i)) := by
  have hpow : (alpha ^ i) ^ n = (alpha ^ n) ^ i := by
    simp only [← pow_mul, Nat.mul_comm i n]
  rw [mul_pow, hpow, halpha]
  simp only [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]

end KummerTerm

section IntegralTerm

variable {R F E : Type*} [CommRing R] [Field F] [Algebra R F]
  [CommRing E] [Nontrivial E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- Taking a positive power and reflecting integrality through the
injective scalar map gives an integrality criterion in the fraction field. -/
theorem term_integral_iff_power_scalar {n m : ℕ} (hn : 0 < n) {a pi : R} {alpha : E}
    (halpha : alpha ^ n =
      algebraMap F E ((algebraMap R F a) * (algebraMap R F pi) ^ m))
    (c : F) (i : ℕ) :
    IsIntegral R (algebraMap F E c * alpha ^ i) ↔
      IsIntegral R (c ^ n * (algebraMap R F a) ^ i *
        (algebraMap R F pi) ^ (m * i)) := by
  calc
    _ ↔ IsIntegral R ((algebraMap F E c * alpha ^ i) ^ n) :=
      (IsIntegral.pow_iff hn).symm
    _ ↔ IsIntegral R (algebraMap F E
        (c ^ n * (algebraMap R F a) ^ i * (algebraMap R F pi) ^ (m * i))) := by
      rw [kummer_term_power halpha c i]
    _ ↔ _ := isIntegral_algebraMap_iff (algebraMap F E).injective

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]

/-- DVR normality turns scalar integrality into literal base-ring membership. -/
theorem term_integral_iff_power_scalar_range {n m : ℕ} (hn : 0 < n)
    {a pi : R} {alpha : E}
    (halpha : alpha ^ n =
      algebraMap F E ((algebraMap R F a) * (algebraMap R F pi) ^ m))
    (c : F) (i : ℕ) :
    IsIntegral R (algebraMap F E c * alpha ^ i) ↔
      c ^ n * (algebraMap R F a) ^ i * (algebraMap R F pi) ^ (m * i) ∈
        Set.range (algebraMap R F) := by
  rw [term_integral_iff_power_scalar hn halpha c i, IsIntegrallyClosed.isIntegral_iff]
  rfl

/-- The exact scalar eigenterm criterion used to construct the normalizing
module. It is proved for every natural exponent, hence also for `i < n`. -/
theorem scaled_term_integral_iff {n m : ℕ} (hn : 0 < n)
    {a pi : R} (ha : IsUnit a) (hpi : Irreducible pi) {alpha : E}
    (halpha : alpha ^ n =
      algebraMap F E ((algebraMap R F a) * (algebraMap R F pi) ^ m))
    (c : F) (i : ℕ) :
    IsIntegral R (algebraMap F E c * alpha ^ i) ↔
      c * (algebraMap R F pi) ^ (i * m / n) ∈ Set.range (algebraMap R F) := by
  rw [term_integral_iff_power_scalar_range hn halpha c i]
  exact scalar_power_mem_range_iff ha hpi hn c i m

end IntegralTerm

end ArithCoh.Parshin.FermatTameNormalization
