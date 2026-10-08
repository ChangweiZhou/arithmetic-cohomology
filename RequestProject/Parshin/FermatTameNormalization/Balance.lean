module

public import RequestProject.Parshin.FermatTameNormalization.ActualIntrinsicTrace
public import RequestProject.Parshin.FermatTameNormalization.OrderIndex

/-! The normalization correction is the length of an actual order quotient,
and the normalized discriminant uses the intrinsic trace of the actual
integral closure. Their balance is a consequence of these constructions,
not an input assigning either exponent. These are full Kummer-fiber formulas,
including split fibers; no chosen field-factor order is identified here. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

/-- The floor sum balances the normalized discriminant exponent, with no
natural-number underflow even at zero contact. -/
theorem normalizationIndex_discriminant_balance {n : ℕ} (hn : 0 < n) (m : ℕ) :
    n - Nat.gcd n m + 2 * normalizationIndex n m = (n - 1) * m := by
  have h := twice_normalizationIndex hn m
  have hg : Nat.gcd n m ≤ n := Nat.gcd_le_left m hn
  omega

section ActualBalance

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  (n m : ℕ) (hn : 0 < n) (a pi : R) (ha : IsUnit a) (hpi : Irreducible pi)
  (ζ invn : R) (hζ : IsPrimitiveRoot ζ n) (hinv : invn * (n : R) = 1)

/-- Intrinsic normalization discriminant plus twice the actual full-fiber
order quotient length equals the original contact exponent. -/
theorem tameNormalization_discr_length_balance :
    IsDiscreteValuationRing.addVal R (Algebra.discr R
        (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv)) +
      2 * Module.length R
        (integralClosure R (TameKummerAlgebra (F := F) n m a pi) ⧸
          (tameFiberOrder (F := F) n m hn a pi).toSubmodule) =
        (((n - 1) * m : ℕ) : ℕ∞) := by
  rw [tameNormalization_discr_addVal n m hn a pi ha hpi ζ invn hζ hinv,
    length_tameFiberOrder n m hn a pi ha hpi ζ invn hζ hinv]
  exact_mod_cast normalizationIndex_discriminant_balance hn m

/-- Both quantities are finite because their values were constructed and
computed. The natural-number form uses those actual quantities. -/
theorem tameNormalization_discr_length_balance_toNat :
    (IsDiscreteValuationRing.addVal R (Algebra.discr R
        (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv))).toNat +
      2 * (Module.length R
        (integralClosure R (TameKummerAlgebra (F := F) n m a pi) ⧸
          (tameFiberOrder (F := F) n m hn a pi).toSubmodule)).toNat =
        (n - 1) * m := by
  rw [tameNormalization_discr_addVal n m hn a pi ha hpi ζ invn hζ hinv,
    length_tameFiberOrder n m hn a pi ha hpi ζ invn hζ hinv]
  simpa only [ENat.toNat_coe] using normalizationIndex_discriminant_balance hn m

/-- The normalized contact identity now refers to the actual intrinsic
discriminant and actual normalization quotient, rather than assigned weights. -/
theorem tameNormalization_normalized_finite_identity :
    ((n : ℚ) - 1) / n * m =
      ((IsDiscreteValuationRing.addVal R (Algebra.discr R
        (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv))).toNat : ℚ) / n +
      2 / n * ((Module.length R
        (integralClosure R (TameKummerAlgebra (F := F) n m a pi) ⧸
          (tameFiberOrder (F := F) n m hn a pi).toSubmodule)).toNat : ℚ) := by
  rw [tameNormalization_discr_addVal n m hn a pi ha hpi ζ invn hζ hinv,
    length_tameFiberOrder n m hn a pi ha hpi ζ invn hζ hinv]
  simp only [ENat.toNat_coe]
  have hg : Nat.gcd n m ≤ n := Nat.gcd_le_left m hn
  rw [Nat.cast_sub hg, normalized_finite_identity hn m]
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end ActualBalance

end ArithCoh.Parshin.FermatTameNormalization
