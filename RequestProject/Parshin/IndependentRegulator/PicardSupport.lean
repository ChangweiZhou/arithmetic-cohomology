import Mathlib.Tactic

/-! Exact support separation for a reduced rational Picard parameter. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IndependentRegulator

theorem picard_numerator_factors_coprime_to_denominator (m n : ℤ)
    (reduced : IsCoprime m n) :
    IsCoprime (m-n) n ∧ IsCoprime (m+n) n := by
  constructor
  · simpa using reduced.add_mul_left_left (-1)
  · simpa using reduced.add_mul_left_left 1

/-- Any common factor of the two numerator factors divides 2. The proof
uses the actual Bézout identity for the reduced numerator and denominator. -/
theorem picard_numerator_common_divisor (m n d : ℤ)
    (reduced : IsCoprime m n) (hm : d ∣ m-n) (hp : d ∣ m+n) : d ∣ 2 := by
  obtain ⟨a,b,hab⟩ := reduced
  have h2m : d ∣ 2*m := by
    convert dvd_add hm hp using 1 <;> ring
  have h2n : d ∣ 2*n := by
    convert dvd_sub hp hm using 1 <;> ring
  have h : d ∣ (2*m)*a+(2*n)*b :=
    dvd_add (dvd_mul_of_dvd_left h2m a) (dvd_mul_of_dvd_left h2n b)
  convert h using 1
  linear_combination -2*hab

theorem picard_squared_fraction_reduced (m n : ℤ)
    (reduced : IsCoprime m n) : IsCoprime (m^2-n^2) (n^2) := by
  simpa using (reduced.pow (m := 2) (n := 2)).add_mul_left_left (-1)

end ArithCoh.Parshin.IndependentRegulator
