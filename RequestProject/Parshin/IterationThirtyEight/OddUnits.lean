import RequestProject.Parshin.IterationThirtyEight.DyadicRigidity
import RequestProject.Parshin.IterationThirtySeven.LegendrePolynomial
import Mathlib.RingTheory.Algebraic.Defs
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyEight
open Polynomial ArithCoh.Parshin.IterationThirtySeven
variable {K : Type*} [Field K] [CharZero K]

theorem nat_cast_value_nonnegative (v : AddValuation K (WithTop ℚ)) (n : ℕ) :
    0≤v (n:K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [Nat.cast_add,Nat.cast_one] using v.map_le_add ih
      (show (0:WithTop ℚ)≤v (1:K) by simp)

theorem int_cast_value_nonnegative (v : AddValuation K (WithTop ℚ)) (j : ℤ) :
    0≤v (j:K) := by
  cases j with
  | ofNat n => simpa using nat_cast_value_nonnegative v n
  | negSucc n =>
    rw [show ((Int.negSucc n:ℤ):K)=-((n+1:ℕ):K) by push_cast;ring,v.map_neg]
    exact nat_cast_value_nonnegative v (n+1)

/-- Every odd integer is proved to be a unit for the actual normalized
valuation, rather than assuming v(j)=0 in the odd-j corollary. -/
theorem odd_int_value_zero (v : AddValuation K (WithTop ℚ)) (h2 : v 2=1)
    {j : ℤ} (hj : Odd j) : v (j:K)=0 := by
  obtain ⟨k,hk⟩ := hj
  have he : (j:K)=2*(k:K)+1 := by exact_mod_cast hk
  have hk0 := int_cast_value_nonnegative v k
  have hgt : (0:WithTop ℚ)<v (2*(k:K)) := by
    rw [v.map_mul,h2]
    have hge : (1:WithTop ℚ)≤1+v (k:K) := by simpa only [add_zero,zero_add,add_comm] using add_le_add_left hk0 1
    exact lt_of_lt_of_le (by norm_num) hge
  rw [he,v.map_add_eq_of_lt_right (by simpa using hgt),v.map_one]

theorem odd_j_cross_ratio_rigidity (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {j : ℤ} (hj : Odd j) {l : K}
    (he : legendreJ l=(j:K)) :
    (v l=4 ∧ v (1-l)=0) ∨ (v l=0 ∧ v (1-l)=4) ∨
      (v l=(-4:ℚ) ∧ v (1-l)=(-4:ℚ)) := by
  have hJ : v (legendreJ l)=0 := by rw [he,odd_int_value_zero v h2 hj]
  have hc := legendre_unit_avoids_cusps v hJ
  exact dyadic_cross_ratio_rigidity v hc.1 hc.2 h2 hJ

/-- The degree-six equation really proves algebraicity over Q in any
characteristic-zero field, independently of the valuation. -/
theorem legendre_solution_algebraic {j : ℤ} {l : K}
    (h0 : l≠0) (h1 : l≠1) (he : legendreJ l=(j:K)) : IsAlgebraic ℚ l := by
  have hp : legendreParameterEquation (j:ℚ)≠0 := by
    intro hz
    have hd := legendreParameterEquation_degree (j:ℚ)
    rw [hz,natDegree_zero] at hd
    norm_num at hd
  refine ⟨legendreParameterEquation (j:ℚ),hp,?_⟩
  have hd : l^2*(1-l)^2≠0 :=
    mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1.symm))
  have heq : 256*(1-l+l^2)^3=(j:K)*(l^2*(1-l)^2) := by
    apply (div_eq_iff hd).mp
    exact he
  simp only [legendreParameterEquation,legendreNumerator,legendreDenominator,
    map_sub,map_add,map_mul,map_pow,map_one,aeval_C,aeval_X,map_ofNat,map_intCast]
  norm_num only [Rat.cast_intCast,Int.cast_ofNat] at *
  exact sub_eq_zero.mpr heq
end ArithCoh.Parshin.IterationThirtyEight
