module

public import RequestProject.Parshin.FermatTameNormalization.ActualIntrinsicTrace
public import RequestProject.Parshin.FermatTameNormalization.OrderIndex

/-! The intrinsic trace discriminant of the actual raw integral Kummer
quotient is computed through its actual base-change map. Its exact scalar
relation to the normalization discriminant uses the constructed integral
closure and the proved length of the actual full-fibre order quotient.
No discriminant comparison or desired exponent is a premise. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

section RawKummer

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  {n : ℕ} (hn : 0 < n) (c : R) (ζ : F)
  (hinj : Function.Injective (algebraMap R F)) (hζ : IsPrimitiveRoot ζ n)

include ζ hinj hζ in
/-- The raw quotient's intrinsic R-discriminant is derived from actual
compatible quotient bases and the computed full-fibre trace. -/
theorem kummer_integral_power_discr :
    Algebra.discr R (kummerBasis R n c hn) =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R) *
        (n : R) ^ n * c ^ (n - 1) := by
  have hbase := discr_map_of_compatible_bases
    (kummerBasis R n c hn) (kummerBasis F n (algebraMap R F c) hn)
    (kummerBaseChange R F n c) (kummerBaseChange_basis R F n c hn)
  have hb : (kummerBasis F n (algebraMap R F c) hn :
      Fin n → KummerAlgebra F n (algebraMap R F c)) =
        fun i : Fin n => kummerRoot F n (algebraMap R F c) ^ i.val := by
    funext i
    exact kummerBasis_apply F n (algebraMap R F c) hn i
  apply hinj
  rw [hbase, hb, kummer_power_discr hn (algebraMap R F c) ζ hζ]
  simp only [map_mul, map_pow, map_natCast, map_intCast]

end RawKummer

section TameRawFormula

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] (n m : ℕ) (hn : 0 < n) (a pi ζ : R)
  (hζ : IsPrimitiveRoot ζ n)

include F ζ hζ in
/-- The intrinsic discriminant of the actual raw integral full-fibre quotient
has its power exponent derived from its trace, without a raw exponent input. -/
theorem tameRaw_discr :
    Algebra.discr R (kummerBasis R n (a * pi ^ m) hn) =
      ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R) *
        (n : R) ^ n * a ^ (n - 1) * pi ^ ((n - 1) * m) := by
  rw [kummer_integral_power_discr hn (a * pi ^ m) (algebraMap R F ζ)
    (IsFractionRing.injective R F) (hζ.map_of_injective (IsFractionRing.injective R F)),
    mul_pow, ← pow_mul]
  rw [Nat.mul_comm m (n - 1)]
  ring

end TameRawFormula

section ActualTameRaw

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  (n m : ℕ) (hn : 0 < n) (a pi : R) (ha : IsUnit a) (hpi : Irreducible pi)
  (ζ invn : R) (hζ : IsPrimitiveRoot ζ n) (hinv : invn * (n : R) = 1)

include F ha hpi ζ invn hζ hinv in
/-- The actual raw R-discriminant valuation; tameness and the unit parameter
make the coefficient a unit. -/
theorem tameRaw_discr_addVal :
    IsDiscreteValuationRing.addVal R
      (Algebra.discr R (kummerBasis R n (a * pi ^ m) hn)) =
        (((n - 1) * m : ℕ) : ℕ∞) := by
  have hnunit : IsUnit (n : R) :=
    ⟨⟨(n : R), invn, by simpa only [mul_comm] using hinv, hinv⟩, rfl⟩
  have hsign : IsUnit (((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R)) :=
    (Equiv.Perm.sign (tracePartnerEquiv hn)).isUnit.map (Int.castRingHom R)
  have hu : IsUnit
      (((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R) *
        (n : R) ^ n * a ^ (n - 1)) := (hsign.mul (hnunit.pow n)).mul (ha.pow (n - 1))
  rw [tameRaw_discr (F := F) n m hn a pi ζ hζ,
    IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu,
    hpi.addVal_pow, zero_add]

/-- The exact scalar discriminant relation for the raw integral quotient and
the actual proved normalization, with the computed floor index. The same
trace-partner orientation supplies the sign on both sides. -/
theorem tameRaw_discr_eq_normalized_mul_index :
    Algebra.discr R (kummerBasis R n (a * pi ^ m) hn) =
      Algebra.discr R
        (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv) *
          pi ^ (2 * normalizationIndex n m) := by
  rw [tameRaw_discr (F := F) n m hn a pi ζ hζ,
    tameNormalization_discr n m hn a pi ha hpi ζ invn hζ hinv]
  have ht := twice_normalizationIndex hn m
  have hg : Nat.gcd n m ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)
  have he : (n - 1) * m = (n - Nat.gcd n m) + 2 * normalizationIndex n m := by
    omega
  rw [he, pow_add]
  ring

/-- The same exact scalar relation uses twice the length of the actual
quotient B/A, where A is the range of the proved injective full-fibre map. -/
theorem tameRaw_discr_eq_normalized_mul_length :
    Algebra.discr R (kummerBasis R n (a * pi ^ m) hn) =
      Algebra.discr R
        (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv) *
          pi ^ (2 * (Module.length R
            (integralClosure R (TameKummerAlgebra (F := F) n m a pi) ⧸
              (tameFiberOrder (F := F) n m hn a pi).toSubmodule)).toNat) := by
  rw [length_tameFiberOrder n m hn a pi ha hpi ζ invn hζ hinv]
  simpa only [ENat.toNat_coe] using
    tameRaw_discr_eq_normalized_mul_index (F := F) n m hn a pi ha hpi ζ invn hζ hinv

end ActualTameRaw

end ArithCoh.Parshin.FermatTameNormalization
