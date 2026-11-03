import RequestProject.Parshin.ArithmeticWeierstrassContact.Cokernel
import RequestProject.Parshin.ArithmeticWeierstrassContact.LocalJet
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.EndpointJetContact
open ArithmeticWeierstrassContact PicardDirectDeligneSection

/-- Rational normalization from the implicit first derivative at the marked point.
The coefficient chain is explicit, not a theorem constructing the local chart. -/
theorem wronskian_derivative_value (r : ℚ) :
    8/24^3-24*r*(-100)*(2*r/24)/24^4 = (24+25*r^2)/41472 := by ring

theorem endpoint_arithmetic_coefficients (r : ℚ) :
    (r/1728)/2 = r/3456 ∧
    ((24+25*r^2)/41472)/6 = (24+25*r^2)/248832 := by constructor <;> ring

def jetDenominator (d : ℤ) (hd : ¬(5:ℤ) ∣ d) : Z5ˣ := denominatorUnit d hd

def wronskianValue (m : ℕ) : Z5 :=
  ((jetDenominator 1728 (by norm_num))⁻¹ : Z5ˣ)*(5:Z5)^m

def secondEndpointValue (m : ℕ) : Z5 :=
  ((jetDenominator 3456 (by norm_num))⁻¹ : Z5ˣ)*(5:Z5)^m

theorem third_numerator_prime_to_five (m : ℕ) :
    ¬(5:ℤ) ∣ 24+25*(5:ℤ)^(2*m) := by
  norm_num [Int.dvd_iff_emod_eq_zero, Int.add_emod, Int.mul_emod]

def thirdNumeratorUnit (m : ℕ) : Z5ˣ :=
  denominatorUnit (24+25*(5:ℤ)^(2*m)) (third_numerator_prime_to_five m)

def derivativeValue (m : ℕ) : Z5 :=
  ((thirdNumeratorUnit m)*(jetDenominator 41472 (by norm_num))⁻¹ : Z5ˣ)

def thirdEndpointValue (m : ℕ) : Z5 :=
  ((thirdNumeratorUnit m)*(jetDenominator 248832 (by norm_num))⁻¹ : Z5ˣ)

theorem wronskianValue_order (m : ℕ) : Ring.ord Z5 (wronskianValue m) = m := by
  rw [wronskianValue, order_unit_mul, five_power_order]

theorem secondEndpointValue_order (m : ℕ) : Ring.ord Z5 (secondEndpointValue m) = m := by
  rw [secondEndpointValue, order_unit_mul, five_power_order]

theorem derivativeValue_isUnit (m : ℕ) : IsUnit (derivativeValue m) :=
  (thirdNumeratorUnit m * (jetDenominator 41472 (by norm_num))⁻¹).isUnit

theorem thirdEndpointValue_isUnit (m : ℕ) : IsUnit (thirdEndpointValue m) :=
  (thirdNumeratorUnit m * (jetDenominator 248832 (by norm_num))⁻¹).isUnit

theorem derivativeValue_order (m : ℕ) : Ring.ord Z5 (derivativeValue m) = 0 := by
  simpa [derivativeValue, thirdEndpointValue, Ring.ord_one] using order_unit_mul
    (thirdNumeratorUnit m * (jetDenominator 41472 (by norm_num))⁻¹) (1:Z5)

theorem thirdEndpointValue_order (m : ℕ) : Ring.ord Z5 (thirdEndpointValue m) = 0 := by
  simpa [derivativeValue, thirdEndpointValue, Ring.ord_one] using order_unit_mul
    (thirdNumeratorUnit m * (jetDenominator 248832 (by norm_num))⁻¹) (1:Z5)

/-- Cleared denominators identify the actual integral values with the note's formulas. -/
theorem integral_formula_values (m : ℕ) :
    (1728:Z5)*wronskianValue m = (5:Z5)^m ∧
    (3456:Z5)*secondEndpointValue m = (5:Z5)^m ∧
    (41472:Z5)*derivativeValue m = 24+25*(5:Z5)^(2*m) ∧
    (248832:Z5)*thirdEndpointValue m = 24+25*(5:Z5)^(2*m) := by
  have hden (d : ℤ) (hd : ¬(5:ℤ)∣d) :
      (jetDenominator d hd : Z5) = (d:Z5) := denominatorUnit_value d hd
  have hnum : (thirdNumeratorUnit m : Z5) = 24+25*(5:Z5)^(2*m) := by
    simp only [thirdNumeratorUnit, denominatorUnit_value]
    push_cast
    rfl
  constructor
  · unfold wronskianValue
    have hd := hden 1728 (by norm_num)
    norm_num at hd
    rw [← hd]
    simp [mul_assoc]
  constructor
  · unfold secondEndpointValue
    have hd := hden 3456 (by norm_num)
    norm_num at hd
    rw [← hd]
    simp [mul_assoc]
  constructor
  · unfold derivativeValue
    have hd := hden 41472 (by norm_num)
    norm_num at hd
    rw [← hd, ← hnum, Units.val_mul]
    calc
      _ = (thirdNumeratorUnit m : Z5) *
          ((jetDenominator 41472 (by norm_num) : Z5) *
          ((jetDenominator 41472 (by norm_num))⁻¹ : Z5ˣ)) := by ring
      _ = _ := by simp
  · unfold thirdEndpointValue
    have hd := hden 248832 (by norm_num)
    norm_num at hd
    rw [← hd, ← hnum, Units.val_mul]
    calc
      _ = (thirdNumeratorUnit m : Z5) *
          ((jetDenominator 248832 (by norm_num) : Z5) *
          ((jetDenominator 248832 (by norm_num))⁻¹ : Z5ˣ)) := by ring
      _ = _ := by simp

/-- Unit third jets coexist with arbitrarily deep second-jet contact in Z_5.
Identifying these integral coefficients with global canonical-section jets
still requires the local geometric comparison. -/
theorem arbitrarily_deep_contact_with_unit_third_jet (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (N:ℕ∞) < Ring.ord Z5 (secondEndpointValue m) ∧
      Ring.ord Z5 (thirdEndpointValue m) = 0 := by
  refine ⟨N+1, by omega, ?_, thirdEndpointValue_order _⟩
  rw [secondEndpointValue_order]
  exact_mod_cast Nat.lt_succ_self N

end ArithCoh.Parshin.EndpointJetContact
