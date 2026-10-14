import RequestProject.Parshin.KummerStrictLoss.RationalIdentities
import RequestProject.Parshin.KummerStrictLoss.ValuationLaws
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArithCoh.Parshin.KummerStrictLoss.Local
open Algebra Valuation
variable {F : Type*} [Field F] [CharZero F]
variable (v : AddValuation F (WithTop ℝ))
variable (h2 : ord v (2:F)=0) (h3 : ord v (3:F)=0)

include h2 h3 in
theorem unit_monomial (m n : ℕ) : ord v ((2:F)^m*3^n)=0 := by
  rw [ord_mul v (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    ord_pow v (by norm_num),ord_pow v (by norm_num),h2,h3]
  ring
include h2 h3 in
theorem units : ord v (16:F)=0 ∧ ord v (48:F)=0 ∧ ord v (144:F)=0 ∧
    ord v (64:F)=0 ∧ ord v (192:F)=0 ∧ ord v (128:F)=0 ∧
    ord v (256:F)=0 ∧ ord v (2304:F)=0 ∧ ord v (8192:F)=0 ∧ ord v (73728:F)=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert unit_monomial v h2 h3 4 0 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 4 1 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 4 2 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 6 0 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 6 1 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 7 0 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 8 0 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 8 2 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 13 0 using 1 <;> norm_num
  · convert unit_monomial v h2 h3 13 2 using 1 <;> norm_num

def localCoefficient (z : F) : ℝ := max 0 (-ord v (xDouble z))/2

theorem source_order (z k : F) (hz : z ≠ 0) (hB : B z ≠ 0) (hC : C z ≠ 0)
    (hk : k^2=w z) : 2*ord v k=ord v z+ord v (C z)-ord v (B z) := by
  have hkne : k ≠ 0 := by
    intro h
    have hw : w z ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hz) hC) hB
    apply hw
    simpa [h] using hk.symm
  have ho := congrArg (ord v) hk
  rw [ord_pow v hkne,w,ord_div v (mul_ne_zero (neg_ne_zero.mpr hz) hC) hB,
    ord_mul v (neg_ne_zero.mpr hz) hC,ord_neg] at ho
  simpa using ho

theorem cusp_order (z k : F) (hA : A z ≠ 0) (hB : B z ≠ 0) (hk : k^2=w z) :
    ord v (k^4-432)=3*ord v (A z)-2*ord v (B z) := by
  rw [k_cusp_identity z k hB hk,cusp,
    ord_div v (pow_ne_zero _ hA) (pow_ne_zero _ hB),ord_pow v hA,ord_pow v hB]
  norm_num

include h2 h3 in
theorem double_order (z : F) (hz : z ≠ 0) (hA : A z ≠ 0)
    (hB : B z ≠ 0) (hC : C z ≠ 0) (hN : N z ≠ 0) :
    ord v (xDouble z)=2*ord v (N z)-ord v z-ord v (A z)-ord v (B z)-ord v (C z) := by
  have hn := pow_ne_zero 2 hN
  have h64 : (64:F) ≠ 0 := by norm_num
  have hminus3 : (-3:F) ≠ 0 := by norm_num
  unfold xDouble
  rw [ord_div v (mul_ne_zero hminus3 hn)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h64 hz) hA) hB) hC)]
  rw [ord_mul v hminus3 hn,ord_neg,ord_pow v hN,h3]
  rw [ord_mul v (mul_ne_zero (mul_ne_zero (mul_ne_zero h64 hz) hA) hB) hC,
    ord_mul v (mul_ne_zero (mul_ne_zero h64 hz) hA) hB,
    ord_mul v (mul_ne_zero h64 hz) hA,ord_mul v h64 hz,(units v h2 h3).2.2.2.1]
  push_cast
  ring

theorem quadratic_nonneg (z : F) (hz : z ≠ 0) (ht : 0 ≤ ord v z) :
    0 ≤ ord v (A z) ∧ 0 ≤ ord v (B z) ∧ 0 ≤ ord v (C z) := by
  have hsq : 0 ≤ ord v (z^2) := by rw [ord_pow v hz]; positivity
  exact ⟨sub_nonneg v hsq (nat_nonneg v 48),sum_nonneg v hsq (nat_nonneg v 16),
    sum_nonneg v hsq (nat_nonneg v 144)⟩

theorem pair_exclusion {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdiff : y-x ≠ 0) (hunit : ord v (y-x)=0) : ¬(0<ord v x ∧ 0<ord v y) := by
  intro h
  have hm := v.map_sub (x:=y) (y:=x)
  rw [← finite_value v hx,← finite_value v hy,← finite_value v hdiff] at hm
  have hc' : min (ord v y) (ord v x) ≤ ord v (y-x) := by
    exact_mod_cast hm
  rw [hunit] at hc'
  have hmin : 0<min (ord v y) (ord v x) := lt_min h.2 h.1
  linarith

theorem quadratic_negative (z c : F) (hz : z ≠ 0) (hc : c ≠ 0)
    (hcu : ord v c=0) (ht : ord v z<0) : ord v (z^2+c)=2*ord v z := by
  rw [sum_eq_left v (pow_ne_zero _ hz) hc (by rw [ord_pow v hz,hcu]; norm_num; linarith),ord_pow v hz]
  norm_num
theorem quadratic_positive (z c : F) (hz : z ≠ 0) (hc : c ≠ 0)
    (hcu : ord v c=0) (ht : 0<ord v z) : ord v (z^2+c)=0 := by
  rw [sum_eq_right v (pow_ne_zero _ hz) hc (by rw [ord_pow v hz,hcu]; norm_num; linarith),hcu]

theorem positive_times_integral_unit (x y c : F) (hx : 0<ord v x)
    (hy : 0 ≤ ord v y) (hc : c ≠ 0) (hcu : ord v c=0) : ord v (x*y+c)=0 := by
  by_cases hy0 : y=0
  · simp [hy0,hcu]
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  rw [sum_eq_right v (mul_ne_zero hx0 hy0) hc (by rw [ord_mul v hx0 hy0,hcu]; linarith),hcu]

theorem positive_product_plus_unit_ne (x y c : F) (hx : 0<ord v x)
    (hy : 0 ≤ ord v y) (hc : c ≠ 0) (hcu : ord v c=0) : x*y+c ≠ 0 := by
  intro h
  have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx
  have hy0 : y ≠ 0 := by intro h0; simp [h0] at h; exact hc h
  have he : x*y= -c := eq_neg_of_add_eq_zero_left h
  have ho := congrArg (ord v) he
  rw [ord_mul v hx0 hy0,ord_neg,hcu] at ho
  linarith

include h2 h3 in
theorem numerator_ne_B (z : F) (hz : z ≠ 0) (ht : 0 ≤ ord v z)
    (hb : 0<ord v (B z)) : N z ≠ 0 := by
  rw [numerator_at_B]
  apply positive_product_plus_unit_ne v _ _ _ hb
  · apply sub_nonneg v
    · rw [ord_pow v hz]; positivity
    · exact nat_nonneg v 368
  · norm_num
  · exact (units v h2 h3).2.2.2.2.2.2.2.2.1
include h2 h3 in
theorem numerator_ne_C (z : F) (hz : z ≠ 0) (ht : 0 ≤ ord v z)
    (hc : 0<ord v (C z)) : N z ≠ 0 := by
  rw [numerator_at_C]
  apply positive_product_plus_unit_ne v _ _ _ hc
  · apply sub_nonneg v
    · rw [ord_pow v hz]; positivity
    · exact nat_nonneg v 496
  · norm_num
  · exact (units v h2 h3).2.2.2.2.2.2.2.2.2

include h2 h3 in
theorem numerator_ne_z (z : F) (hz : z ≠ 0) (ht : 0<ord v z) : N z ≠ 0 := by
  rw [numerator_expansion,show z^4-352*z^2+2304=z^2*(z^2-352)+2304 by ring]
  apply positive_product_plus_unit_ne
  · rw [ord_pow v hz]; positivity
  · apply sub_nonneg v
    · rw [ord_pow v hz]; positivity
    · exact nat_nonneg v 352
  · norm_num
  · exact (units v h2 h3).2.2.2.2.2.2.2.1

include h2 h3 in
theorem numerator_ne_A (z : F) (hz : z ≠ 0) (hA : A z ≠ 0)
    (ht : ord v z=0) (ha : 0<ord v (A z)) : N z ≠ 0 := by
  intro h
  rw [numerator_at_A,sub_eq_zero] at h
  have ho := congrArg (ord v) h
  rw [ord_pow v hA,ord_mul v (by norm_num) (pow_ne_zero _ hz),ord_pow v hz,
    ht,(units v h2 h3).2.2.2.2.2.2.1] at ho
  norm_num at ho
  linarith

theorem numerator_nonneg (z : F) (hz : z ≠ 0) (ht : 0 ≤ ord v z) : 0 ≤ ord v (N z) := by
  unfold N
  have hsq : 0 ≤ ord v (z^2) := by rw [ord_pow v hz]; positivity
  have h16 : 0 ≤ ord v ((16:F)*z) := by
    rw [ord_mul v (by norm_num) hz]
    have hnat := nat_nonneg v 16
    norm_num only [Nat.cast_ofNat] at hnat
    linarith
  have h1 := sub_nonneg v (sub_nonneg v hsq h16) (nat_nonneg v 48)
  have h2' := sub_nonneg v (sum_nonneg v hsq h16) (nat_nonneg v 48)
  norm_num only [Nat.cast_ofNat] at h1 h2'
  by_cases hleft : z^2-16*z-48=0
  · simp [hleft]
  by_cases hright : z^2+16*z-48=0
  · simp [hright]
  rw [ord_mul v hleft hright]
  linarith

include h2 h3 in
theorem numerator_unit_z (z : F) (hz : z ≠ 0) (ht : 0<ord v z) : ord v (N z)=0 := by
  rw [numerator_expansion]
  have hfactor : z^4-352*z^2+2304=z^2*(z^2-352)+2304 := by ring
  rw [hfactor]
  apply positive_times_integral_unit
  · rw [ord_pow v hz]; positivity
  · apply sub_nonneg v
    · rw [ord_pow v hz]; positivity
    · exact nat_nonneg v 352
  · norm_num
  · exact (units v h2 h3).2.2.2.2.2.2.2.1

include h2 h3 in
theorem numerator_unit_A (z : F) (hz : z ≠ 0) (hA : A z ≠ 0)
    (ht : ord v z=0) (ha : 0<ord v (A z)) : ord v (N z)=0 := by
  rw [numerator_at_A]
  have hu : ord v ((256:F)*z^2)=0 := by
    rw [ord_mul v (by norm_num) (pow_ne_zero _ hz),ord_pow v hz,ht,(units v h2 h3).2.2.2.2.2.2.1]
    ring
  rw [sub_eq_right v (pow_ne_zero _ hA) (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
    (by rw [hu,ord_pow v hA]; norm_num; linarith),hu]

include h2 h3 in
theorem numerator_unit_B (z : F) (hz : z ≠ 0) (ht : 0 ≤ ord v z)
    (hb : 0<ord v (B z)) : ord v (N z)=0 := by
  rw [numerator_at_B]
  apply positive_times_integral_unit v (B z) (z^2-368) 8192 hb
  · apply sub_nonneg v
    · rw [ord_pow v hz]; positivity
    · exact nat_nonneg v 368
  · norm_num
  · exact (units v h2 h3).2.2.2.2.2.2.2.2.1

include h2 h3 in
theorem numerator_unit_C (z : F) (hz : z ≠ 0) (ht : 0 ≤ ord v z)
    (hc : 0<ord v (C z)) : ord v (N z)=0 := by
  rw [numerator_at_C]
  apply positive_times_integral_unit v (C z) (z^2-496) 73728 hc
  · apply sub_nonneg v
    · rw [ord_pow v hz]; positivity
    · exact nat_nonneg v 496
  · norm_num
  · exact (units v h2 h3).2.2.2.2.2.2.2.2.2

include h2 h3 in
theorem numerator_negative (z : F) (hz : z ≠ 0) (hA : A z ≠ 0)
    (ht : ord v z<0) (ha : ord v (A z)=2*ord v z) : ord v (N z)=4*ord v z := by
  rw [numerator_at_A]
  have hu : ord v ((256:F)*z^2)=2*ord v z := by
    rw [ord_mul v (by norm_num) (pow_ne_zero _ hz),ord_pow v hz,(units v h2 h3).2.2.2.2.2.2.1]
    norm_num
  rw [sub_eq_left v (pow_ne_zero _ hA) (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
    (by rw [hu,ord_pow v hA,ha]; norm_num; linarith),ord_pow v hA,ha]
  norm_num
  ring
end ArithCoh.Parshin.KummerStrictLoss.Local
