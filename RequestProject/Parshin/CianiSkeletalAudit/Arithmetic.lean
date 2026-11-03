module
public import RequestProject.Parshin.CianiSkeletalAudit.Denominator
public import RequestProject.Parshin.CianiSkeletalAudit.Ledger
public import Mathlib.Data.Rat.Lemmas
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit

def numerator0 (m n : ℤ) : ℤ := 16*(m^2+12*n^2)^3
def denominatorRoot0 (m n : ℤ) : ℤ := n*(m^2-4*n^2)
def rationalJ0 (m n : ℤ) : ℚ := Rat.divInt (numerator0 m n) ((denominatorRoot0 m n)^2)

/-- The actual reduced rational denominator, not a model discriminant. -/
theorem reduced_denominator_identity (m n : ℤ) (hcop : IsCoprime m n)
    (hd : denominatorRoot0 m n ≠ 0) :
    ∃ c : ℕ, c ≤ 16 ∧
      (denominatorRoot0 m n).natAbs^2 = (rationalJ0 m n).den * 2^c := by
  obtain ⟨c,hc,hg⟩ := primitive_cancellation_power_two m n hcop
  refine ⟨c,hc,?_⟩
  have hden : (rationalJ0 m n).den =
      (denominatorRoot0 m n).natAbs^2 / 2^c := by
    unfold rationalJ0
    rw [Rat.den_divInt, if_neg (pow_ne_zero 2 hd), Int.gcd_comm]
    simpa only [numerator0, denominatorRoot0, Int.natAbs_pow, hg]
  rw [hden]
  apply (Nat.div_mul_cancel ?_).symm
  have hh := Int.gcd_dvd_right (numerator0 m n) ((denominatorRoot0 m n)^2)
  have hh' : Int.gcd (numerator0 m n) ((denominatorRoot0 m n)^2) ∣
      (denominatorRoot0 m n).natAbs^2 := by
    simpa only [Int.natAbs_pow] using (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh))
  simpa only [numerator0, denominatorRoot0, hg] using hh'

/-- Exact logarithmic cancellation accounting, proved from rational reduction. -/
theorem logarithmic_denominator_identity (m n : ℤ) (hcop : IsCoprime m n)
    (hd : denominatorRoot0 m n ≠ 0) :
    ∃ c : ℕ, c ≤ 16 ∧
      2*Real.log ((denominatorRoot0 m n).natAbs:ℝ) =
        Real.log ((rationalJ0 m n).den:ℝ)+(c:ℝ)*Real.log 2 := by
  obtain ⟨c,hc,heq⟩ := reduced_denominator_identity m n hcop hd
  have heq' : ((denominatorRoot0 m n).natAbs:ℝ)^2 =
      ((rationalJ0 m n).den:ℝ)*(2:ℝ)^c := by exact_mod_cast heq
  have hlog := congrArg Real.log heq'
  rw [Real.log_pow, Real.log_mul (by exact_mod_cast (rationalJ0 m n).den_ne_zero)
    (by positivity), Real.log_pow] at hlog
  refine ⟨c,hc,?_⟩
  norm_num at hlog
  simpa using hlog

/-- The sharp tangential cost follows when the actual stable quotient bound is
identified with this denominator. Full thickness is retained. -/
theorem primitive_tangential_cost (m n : ℤ) (hcop : IsCoprime m n)
    (hd : denominatorRoot0 m n ≠ 0) (D0 : ℝ)
    (hfinite : Real.log ((rationalJ0 m n).den:ℝ) ≤ 2*D0) :
    Real.log ((denominatorRoot0 m n).natAbs:ℝ) ≤ D0+8*Real.log 2 := by
  obtain ⟨c,hc,hledger⟩ := logarithmic_denominator_identity m n hcop hd
  exact tangential_cost _ _ _ (c:ℝ) (by exact_mod_cast hc) hledger hfinite
end ArithCoh.Parshin.CianiSkeletalAudit
