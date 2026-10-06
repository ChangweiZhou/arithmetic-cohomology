module
public import RequestProject.Parshin.Tangential.Mixed
set_option autoImplicit false
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Tangential
open ArithCoh.Parshin.Horikawa

theorem normal_factor_unit {p : ℕ} (hp : p.Prime) {s c : ℤ} (hs : (p:ℤ) ∣ s) :
    ¬ (p:ℤ) ∣ 1-c*s^2 := by
  intro h
  have hd := dvd_mul_of_dvd_right (dvd_pow hs (by norm_num : (2:ℕ) ≠ 0)) c
  have h1 : (p:ℤ) ∣ 1 := by have hh := dvd_add h hd; simpa using hh
  have hn : p ∣ 1 := by exact_mod_cast h1
  exact hp.not_dvd_one hn

theorem mixed_tangent_unit {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {b : ℤ}
    (hb : (p:ℤ) ∣ b) : ¬ (p:ℤ) ∣ b+4 := by
  intro h
  have h4 : (p:ℤ) ∣ 4 := by have hh := dvd_sub h hb; simpa using hh
  have hn : p ∣ 2^2 := by exact_mod_cast h4
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hn))

theorem mixed_discriminant_factor (s b : ℤ) :
    planeDisc s (2+b) = 2^28*s^28*b^4*(b+4)^4*(1-(b+4)*s^2)^2*(1-b*s^2)^2 := by
  unfold planeDisc boundaryShape; ring

theorem list_product_order {p : ℕ} (hp : p.Prime) (l : List ℤ)
    (hn : ∀ z ∈ l, z ≠ 0) : padicValInt p l.prod = (l.map (padicValInt p)).sum := by
  letI : Fact p.Prime := ⟨hp⟩
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := hn z (by simp)
    have hl : ∀ x ∈ l, x ≠ 0 := fun x hx => hn x (by simp [hx])
    have hprod : l.prod ≠ 0 := List.prod_ne_zero (fun h => hl 0 h rfl)
    simp only [List.prod_cons,List.map_cons,List.sum_cons]
    rw [padicValInt.mul hz hprod,ih hl]

/-- Every odd prime and arbitrary positive independent rates, with actual
polynomial valuations. No finite-grid regression supplies this theorem. -/
theorem mixed_discriminant_order {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    {s b : ℤ} (hs0 : s ≠ 0) (hb0 : b ≠ 0)
    (hs : (p:ℤ) ∣ s) (hb : (p:ℤ) ∣ b) :
    padicValInt p (planeDisc s (2+b)) = 28*padicValInt p s+4*padicValInt p b := by
  have ht := mixed_tangent_unit hp hodd hb
  have hf := normal_factor_unit hp (c := b+4) hs
  have hg := normal_factor_unit hp (c := b) hs
  have ht0 : b+4 ≠ 0 := by intro h; apply ht; rw [h]; exact dvd_zero _
  have hf0 : 1-(b+4)*s^2 ≠ 0 := by intro h; apply hf; rw [h]; exact dvd_zero _
  have hg0 : 1-b*s^2 ≠ 0 := by intro h; apply hg; rw [h]; exact dvd_zero _
  let l : List ℤ := [2^28,s^28,b^4,(b+4)^4,(1-(b+4)*s^2)^2,(1-b*s^2)^2]
  have hn : ∀ z ∈ l, z ≠ 0 := by
    intro z hz
    simp [l] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · norm_num
    · exact pow_ne_zero _ hs0
    · exact pow_ne_zero _ hb0
    · exact pow_ne_zero _ ht0
    · exact pow_ne_zero _ hf0
    · exact pow_ne_zero _ hg0
  have hh := list_product_order hp l hn
  have he : l.prod = planeDisc s (2+b) := by rw [mixed_discriminant_factor]; simp [l]; ring
  rw [he] at hh
  simp only [l,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hh
  rw [integer_power_order hp (by norm_num : (2:ℤ) ≠ 0),integer_power_order hp hs0,
    integer_power_order hp hb0,integer_power_order hp ht0,integer_power_order hp hf0,
    integer_power_order hp hg0,odd_prime_two_order hp hodd,
    padicValInt.eq_zero_of_not_dvd ht,padicValInt.eq_zero_of_not_dvd hf,padicValInt.eq_zero_of_not_dvd hg] at hh
  omega
end ArithCoh.Parshin.Tangential
