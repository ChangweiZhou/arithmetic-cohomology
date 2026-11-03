import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.GlobalTwist

def coverRatio (n : ℕ) : ℚ := 9/2-(3/2)*((Nat.gcd 6 n:ℚ)/n)

theorem balanced_cover_RH (n g : ℚ) :
    2*n-2*g/3=n*(4/3)+4*(n-g)/6 := by ring

theorem balanced_cover_ratio (n g : ℚ) (hn : n ≠ 0) :
    (9/4)*(2*n-2*g/3)/n=9/2-(3/2)*g/n := by
  field_simp
  <;> ring

/-- All connected covers in the tested balanced signature have ratio >=3;
the geometric existence and RH interpretation are separate from this
universal exact coefficient theorem. -/
theorem every_balanced_cover_above_three (n : ℕ) (hn : 0<n) : 3≤coverRatio n := by
  have hp : (0:ℚ)<n := by exact_mod_cast hn
  have hg : (Nat.gcd 6 n:ℚ)≤n := by exact_mod_cast Nat.gcd_le_right 6 hn
  have hd : (Nat.gcd 6 n:ℚ)/(n:ℚ)≤1 := (div_le_one hp).mpr hg
  unfold coverRatio
  nlinarith

theorem equality_exactly_divisors_of_six (n : ℕ) (hn : 0<n) :
    coverRatio n=3 ↔ n ∣ 6 := by
  have hp : (n:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold coverRatio
  constructor
  · intro h
    have he : (Nat.gcd 6 n:ℚ)/(n:ℚ)=1 := by linarith
    have hg : Nat.gcd 6 n=n := by
      exact_mod_cast (div_eq_one_iff_eq hp).mp he
    exact Nat.gcd_eq_right_iff_dvd.mp hg
  · intro h
    rw [Nat.gcd_eq_right h]
    field_simp
    <;> ring

/-- Trace-pairing discriminant of the power order for t^3=w. The theorem
checks the determinant; identifying the maximal order is a separate input. -/
theorem cubic_power_order_determinant (w : ℤ) :
    Matrix.det (!![3,0,0; 0,0,3*w; 0,3*w,0] : Matrix (Fin 3) (Fin 3) ℤ)= -27*w^2 := by
  simp [Matrix.det_fin_three]
  ring
end ArithCoh.Parshin.GlobalTwist
#print axioms ArithCoh.Parshin.GlobalTwist.balanced_cover_RH
#print axioms ArithCoh.Parshin.GlobalTwist.balanced_cover_ratio
#print axioms ArithCoh.Parshin.GlobalTwist.every_balanced_cover_above_three
#print axioms ArithCoh.Parshin.GlobalTwist.equality_exactly_divisors_of_six
#print axioms ArithCoh.Parshin.GlobalTwist.cubic_power_order_determinant
