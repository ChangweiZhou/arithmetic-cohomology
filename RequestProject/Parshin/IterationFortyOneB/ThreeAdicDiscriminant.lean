import RequestProject.Parshin.IterationForty.IntegralDiscriminant
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOneB
open ArithCoh.Parshin.IterationForty
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma valuation_eq_of_exact_divisibility {p : ℕ} [Fact p.Prime] {N : ℤ}
    (hN : N≠0) {n : ℕ} (hd : (p:ℤ)^n∣N) (hnd : ¬(p:ℤ)^(n+1)∣N) :
    padicValInt p N=n := by
  have hlo := ((padicValInt_dvd_iff n N).mp hd).resolve_left hN
  have hhi : ¬n+1≤padicValInt p N := by
    intro h; exact hnd ((padicValInt_dvd_iff (n+1) N).mpr (Or.inr h))
  omega

lemma cubic_factor_not_divisible_nine (u : ℤ) : ¬(9:ℤ)∣256*u^3-1 := by
  have hfinite : ∀ x : ZMod 9, (256*x^3-1)≠0 := by decide
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (256*u^3-1) 9).mpr h
  exact hfinite (u:ZMod 9) (by simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one] using hz)

lemma cubic_factor_divisible_three (u : ℤ) :
    (3:ℤ)∣256*u^3-1 ↔ (u:ZMod 3)=1 := by
  have hfinite : ∀ x : ZMod 3, (256*x^3-1)=0 ↔ x=1 := by decide
  have hc : ((256*u^3-1:ℤ):ZMod 3)=256*(u:ZMod 3)^3-1 := by push_cast;rfl
  constructor
  · intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (256*u^3-1) 3).mpr hd
    rw [hc] at hz
    exact (hfinite _).mp hz
  · intro hu
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (256*u^3-1) 3).mp
    rw [hc]
    exact (hfinite _).mpr hu

/-- Every integral parameter, not just 3-adic-unit parameters, is covered. -/
theorem three_adic_multiple (u : ℤ) :
    padicValInt 3 (integralDelta (3*u))=if (u:ZMod 3)=1 then 4 else 3 := by
  have hf := cubic_factor_not_divisible_nine u
  have hf0 : 256*u^3-1≠0 := by intro h;exact hf (by rw [h];exact dvd_zero _)
  have he : integralDelta (3*u)=27*(256*u^3-1) := by unfold integralDelta;ring
  rw [he,padicValInt.mul (by norm_num) hf0]
  have h27 : padicValInt 3 (27:ℤ)=3 :=
    valuation_eq_of_exact_divisibility (p:=3) (by norm_num) (by norm_num) (by norm_num)
  rw [h27]
  split_ifs with hu
  · have hval := valuation_eq_of_exact_divisibility hf0
      (n:=1) (by simpa using (cubic_factor_divisible_three u).mpr hu)
      (by simpa using hf)
    rw [hval]
  · rw [padicValInt.eq_zero_of_not_dvd (by
      intro hd;exact hu ((cubic_factor_divisible_three u).mp hd))]

/-- Exact possible values of the genuine integer 3-adic discriminant. -/
theorem three_adic_census (t : ℤ) :
    padicValInt 3 (integralDelta t)=0 ∨ padicValInt 3 (integralDelta t)=3 ∨
      padicValInt 3 (integralDelta t)=4 := by
  by_cases ht : (3:ℤ)∣t
  · obtain ⟨u,rfl⟩ := ht
    rw [three_adic_multiple]
    split_ifs <;> simp
  · exact Or.inl (exceptional_prime_valuations ht).2

/-- This expression is the proposed plane-discriminant specialization; its
identification with the actual ternary discriminant remains external. -/
def planeDiscriminantExpression (t : ℤ) : ℤ := -(3^9)*(integralDelta t)^2

theorem plane_discriminant_census (t : ℤ) :
    padicValInt 3 (planeDiscriminantExpression t)=9 ∨
    padicValInt 3 (planeDiscriminantExpression t)=15 ∨
    padicValInt 3 (planeDiscriminantExpression t)=17 := by
  have hn := discriminant_nonzero t
  have he : planeDiscriminantExpression t= -(3^9)*(integralDelta t*integralDelta t) := by
    unfold planeDiscriminantExpression;ring
  rw [he,padicValInt.mul (by norm_num) (mul_ne_zero hn hn),padicValInt.mul hn hn]
  have h9 : padicValInt 3 (-(3^9):ℤ)=9 :=
    valuation_eq_of_exact_divisibility (p:=3) (by norm_num) (by norm_num) (by norm_num)
  rw [h9]
  rcases three_adic_census t with h|h|h <;> rw [h] <;> simp
end ArithCoh.Parshin.IterationFortyOneB
