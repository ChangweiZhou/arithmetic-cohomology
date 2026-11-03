import Mathlib.Tactic

/-! Actual integer congruence and interval obstructions. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtyTwo

theorem square_mod_eight_certificate (x : ℤ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have hx : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  have he : x^2%8=(x%8)^2%8 := by rw [pow_two,Int.mul_emod,pow_two]
  rcases hx with h | h | h | h | h | h | h | h
  all_goals rw [he,h];norm_num

theorem square_minus_one_impossible {s t : ℤ} (hs : 2≤s) : t^2≠s^2-1 := by
  intro h
  have ht : 0≤t^2 := sq_nonneg t
  have ha : |t|^2=t^2 := sq_abs t
  have hlt : |t|<s := by nlinarith [abs_nonneg t]
  have hle : |t|≤s-1 := by omega
  have hp : 0≤(s-1-|t|)*(s-1+|t|) := mul_nonneg (by omega) (by linarith [abs_nonneg t])
  nlinarith

theorem twice_square_minus_three_impossible (s t : ℤ) : t^2≠2*s^2-3 := by
  intro h
  have hsm := square_mod_eight_certificate s
  have htm := square_mod_eight_certificate t
  omega

theorem odd_twice_square_plus_one_impossible {s t : ℤ} (hs : s%2=1) : t^2≠2*s^2+1 := by
  intro h
  have hsm := square_mod_eight_certificate s
  have htm := square_mod_eight_certificate t
  have he : s^2%2=1 := by rw [pow_two,Int.mul_emod,hs];norm_num
  omega

theorem even_twice_square_minus_one_impossible {s t : ℤ} (hs : s%2=0) : t^2≠2*s^2-1 := by
  intro h
  have hsm := square_mod_eight_certificate s
  have htm := square_mod_eight_certificate t
  have he : s^2%2=0 := by rw [pow_two,Int.mul_emod,hs];norm_num
  omega

theorem square_endpoints_incompatible (s t u : ℤ) :
    ¬(t^2=2*s^2-1 ∧ u^2=2*s^2+1) := by
  rintro ⟨ht,hu⟩
  have hp : s%2=0 ∨ s%2=1 := by omega
  rcases hp with hp | hp
  · exact even_twice_square_minus_one_impossible hp ht
  · exact odd_twice_square_plus_one_impossible hp hu

def quadraticFactors (s : ℤ) : Fin 4→ℤ := ![2*s^2-1,s^2-1,2*s^2-3,2*s^2+1]

/-- At most one of the four factors can be an exact square. -/
theorem square_factor_unique {s t u : ℤ} (hs : 2≤s) {i j : Fin 4}
    (ht : t^2=quadraticFactors s i) (hu : u^2=quadraticFactors s j) : i=j := by
  fin_cases i <;> fin_cases j
  all_goals simp only [quadraticFactors] at ht hu
  all_goals first
    | rfl
    | exact False.elim (square_minus_one_impossible hs ht)
    | exact False.elim (square_minus_one_impossible hs hu)
    | exact False.elim (twice_square_minus_three_impossible s t ht)
    | exact False.elim (twice_square_minus_three_impossible s u hu)
    | exact False.elim (square_endpoints_incompatible s t u ⟨ht,hu⟩)
    | exact False.elim (square_endpoints_incompatible s u t ⟨hu,ht⟩)

end ArithCoh.Parshin.IterationThirtyTwo
