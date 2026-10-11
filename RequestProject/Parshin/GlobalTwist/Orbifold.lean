import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.GlobalTwist
open scoped BigOperators

def excess (e m : ℕ) : ℚ := ((m:ℚ)-Nat.gcd m e)/e

theorem local_RH_identity (e m : ℕ) :
    ((m:ℚ)-1)+(1-(Nat.gcd m e:ℚ)/e)-m*(1-1/(e:ℚ))=excess e m := by
  unfold excess
  ring

theorem excess_nonnegative (e m : ℕ) (hm : 0<m) : 0≤excess e m := by
  have hg : (Nat.gcd m e:ℚ)≤m := by exact_mod_cast Nat.gcd_le_left e hm
  unfold excess
  exact div_nonneg (sub_nonneg.mpr hg) (Nat.cast_nonneg e)

theorem excess_zero_iff (e m : ℕ) (he : 0<e) : excess e m=0 ↔ m ∣ e := by
  have heq : (e:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  unfold excess
  rw [div_eq_zero_iff]
  simp only [heq,or_false,sub_eq_zero]
  constructor
  · intro h
    have hn : m=Nat.gcd m e := by exact_mod_cast h
    exact (Nat.gcd_eq_left_iff_dvd).mp hn.symm
  · intro h
    exact_mod_cast (Nat.gcd_eq_left h).symm

/-- The natural residual monodromy order really has the reciprocal used
in the local coefficient calculation. -/
theorem residual_reciprocal (e m : ℕ) (he : 0<e) :
    1/((e/Nat.gcd e m:ℕ):ℚ)=(Nat.gcd e m:ℚ)/e := by
  have hg : 0<Nat.gcd e m := Nat.gcd_pos_of_pos_left m he
  have heq : (e:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt he)
  have hgq : (Nat.gcd e m:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  rw [Nat.cast_div_charZero (Nat.gcd_dvd_left e m)]
  field_simp

/-- Universal finite-sum base-change identity. RH and the degree-weighted
fiber pushforward are geometric hypotheses, explicitly supplied here. -/
theorem global_RH_identity {ι : Type*} (s : Finset ι)
    (e m : ι → ℕ) (g g' n baseCost : ℚ)
    (hRH : 2*g'-2=n*(2*g-2)+∑ x ∈ s, ((m x:ℚ)-1))
    (hpush : (∑ x ∈ s, (m x:ℚ)*(1-1/(e x:ℚ)))=n*baseCost) :
    2*g'-2+(∑ x ∈ s, (1-(Nat.gcd (m x) (e x):ℚ)/(e x)))=
    n*(2*g-2+baseCost)+∑ x ∈ s, excess (e x) (m x) := by
  have hs : (∑ x ∈ s, (((m x:ℚ)-1)+(1-(Nat.gcd (m x) (e x):ℚ)/(e x))-
      (m x:ℚ)*(1-1/(e x:ℚ))))=∑ x ∈ s, excess (e x) (m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact local_RH_identity (e x) (m x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hs
  simp only [Finset.sum_sub_distrib] at hRH ⊢
  nlinarith

theorem total_excess_nonnegative {ι : Type*} (s : Finset ι) (e m : ι → ℕ)
    (hm : ∀ x ∈ s, 0<m x) : 0≤∑ x ∈ s, excess (e x) (m x) := by
  apply Finset.sum_nonneg
  intro x hx
  exact excess_nonnegative (e x) (m x) (hm x hx)

theorem ratio_increment (H delta k n R : ℝ) (hH : H ≠ 0) (hn : n ≠ 0) :
    (2*(n*delta)+(9/4)*(n*k+R))/(n*H)=
    (2*delta+(9/4)*k)/H+(9/4)*R/(n*H) := by
  field_simp
  <;> ring

theorem ratio_cannot_decrease (H delta k n R : ℝ)
    (hH : 0<H) (hn : 0<n) (hR : 0≤R) :
    (2*delta+(9/4)*k)/H≤(2*(n*delta)+(9/4)*(n*k+R))/(n*H) := by
  rw [ratio_increment H delta k n R (ne_of_gt hH) (ne_of_gt hn)]
  have hp : 0≤(9/4)*R/(n*H) := by positivity
  linarith

theorem saturation_cannot_increase (H delta k n R : ℝ)
    (ha : 0≤H-2*delta) (hk : 0<k) (hn : 0<n) (hR : 0≤R) :
    (n*H-2*(n*delta))/(3*(n*k+R))≤(H-2*delta)/(3*k) := by
  have hd : 0<3*(n*k+R) := by positivity
  rw [div_le_div_iff₀ hd (by positivity : 0<3*k)]
  have hp := mul_nonneg ha hR
  nlinarith
end ArithCoh.Parshin.GlobalTwist
#print axioms ArithCoh.Parshin.GlobalTwist.local_RH_identity
#print axioms ArithCoh.Parshin.GlobalTwist.excess_nonnegative
#print axioms ArithCoh.Parshin.GlobalTwist.excess_zero_iff
#print axioms ArithCoh.Parshin.GlobalTwist.residual_reciprocal
#print axioms ArithCoh.Parshin.GlobalTwist.global_RH_identity
#print axioms ArithCoh.Parshin.GlobalTwist.total_excess_nonnegative
#print axioms ArithCoh.Parshin.GlobalTwist.ratio_increment
#print axioms ArithCoh.Parshin.GlobalTwist.ratio_cannot_decrease
#print axioms ArithCoh.Parshin.GlobalTwist.saturation_cannot_increase
