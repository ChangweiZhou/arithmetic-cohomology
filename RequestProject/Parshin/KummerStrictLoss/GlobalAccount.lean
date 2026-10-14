import RequestProject.Parshin.KummerStrictLoss.ValuationTheorem
import RequestProject.Parshin.KummerStrictLoss.ActualKummerPoint
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArithCoh.Parshin.KummerStrictLoss.Global
open Algebra Valuation Local
variable {F : Type*} [Field F] [CharZero F]

theorem int_nonneg (v : AddValuation F (WithTop ℝ)) (n : ℤ) : 0 ≤ ord v (n:F) := by
  cases n with
  | ofNat n => simpa using nat_nonneg v n
  | negSucc n =>
    rw [show ((Int.negSucc n:ℤ):F)= -((n+1:ℕ):F) by push_cast; ring,ord_neg]
    exact nat_nonneg v (n+1)

theorem coprime_orders (val : AddValuation F (WithTop ℝ)) (u v : ℕ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hcop : Nat.Coprime u v) :
    ord val (u:F)=0 ∨ ord val (v:F)=0 := by
  have hnu : 0 ≤ ord val (u:F) := nat_nonneg val u
  have hnv : 0 ≤ ord val (v:F) := nat_nonneg val v
  by_cases hu0 : ord val (u:F)=0
  · exact Or.inl hu0
  right
  by_contra hv0
  have hup : 0<val (u:F) := by
    rw [← finite_value val (by exact_mod_cast hu)]
    exact_mod_cast (lt_of_le_of_ne hnu (Ne.symm hu0))
  have hvp : 0<val (v:F) := by
    rw [← finite_value val (by exact_mod_cast hv)]
    exact_mod_cast (lt_of_le_of_ne hnv (Ne.symm hv0))
  obtain ⟨a,b,hbez⟩ := hcop.isCoprime
  have hcast : (a:F)*(u:F)+(b:F)*(v:F)=1 := by exact_mod_cast hbez
  have ha : 0 ≤ val (a:F) := WithTop.untop₀_nonneg.mp (int_nonneg val a)
  have hb : 0 ≤ val (b:F) := WithTop.untop₀_nonneg.mp (int_nonneg val b)
  have h1 : 0<val ((a:F)*(u:F)) := by rw [val.map_mul]; exact lt_of_lt_of_le hup (le_add_of_nonneg_left ha)
  have h2 : 0<val ((b:F)*(v:F)) := by rw [val.map_mul]; exact lt_of_lt_of_le hvp (le_add_of_nonneg_left hb)
  have hh := val.map_lt_add h1 h2
  rw [hcast,val.map_one] at hh
  exact lt_irrefl _ hh

/-- For a primitive rational parameter the good local account is exactly
the numerator, denominator and cusp integer orders, with multiplicities. -/
theorem rational_local_account (val : AddValuation F (WithTop ℝ))
    (h2 : ord val (2:F)=0) (h3 : ord val (3:F)=0)
    (u v : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) (hcop : Nat.Coprime u v)
    (hDelta : (v:F)^4-432*(u:F)^4 ≠ 0)
    (z : F) (hz : z ≠ 0) (hA : A z ≠ 0) (hB : B z ≠ 0) (hC : C z ≠ 0)
    (hk : ((v:F)/(u:F))^2=w z) :
    localCoefficient val z=ord val (u:F)+ord val (v:F)+
      (1/6)*ord val ((v:F)^4-432*(u:F)^4) := by
  have hun : (u:F) ≠ 0 := by exact_mod_cast hu
  have hvn : (v:F) ≠ 0 := by exact_mod_cast hv
  have hnu := nat_nonneg val u
  have hnv := nat_nonneg val v
  have h432 : ord val (432:F)=0 := by
    convert unit_monomial val h2 h3 4 3 using 1 <;> norm_num
  have hDeltaNonneg : 0 ≤ ord val ((v:F)^4-432*(u:F)^4) := by
    apply sub_nonneg val
    · rw [ord_pow val hvn]; positivity
    · rw [ord_mul val (by norm_num) (pow_ne_zero _ hun),ord_pow val hun,h432]; positivity
  have hquot : ((v:F)/(u:F))^4-432=((v:F)^4-432*(u:F)^4)/(u:F)^4 := by field_simp
  rw [exact_local_contact val h2 h3 z ((v:F)/(u:F)) hz hA hB hC hk,
    ord_div val hvn hun,hquot,ord_div val hDelta (pow_ne_zero _ hun),ord_pow val hun]
  rcases coprime_orders val u v hu hv hcop with hu0 | hv0
  · simp [hu0,abs_of_nonneg hnv,max_eq_right hDeltaNonneg]
  · by_cases hu0 : ord val (u:F)=0
    · simp [hu0,hv0,max_eq_right hDeltaNonneg]
    have hup : 0<ord val (u:F) := lt_of_le_of_ne hnu (Ne.symm hu0)
    have hd0 : ord val ((v:F)^4-432*(u:F)^4)=0 := by
      rw [sub_eq_left val (pow_ne_zero _ hvn)
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hun))]
      · rw [ord_pow val hvn,hv0]; ring
      · rw [ord_pow val hvn,hv0,ord_mul val (by norm_num) (pow_ne_zero _ hun),ord_pow val hun,h432]
        norm_num
        linarith
    simp [hv0,hd0,abs_of_nonpos (by linarith : -ord val (u:F) ≤ 0),
      max_eq_left (by linarith : -(4*ord val (u:F)) ≤ 0)]

theorem weighted_local_account {ι : Type*} (places : Finset ι) (weight : ι → ℝ)
    (lambda uOrder vOrder deltaOrder : ι → ℝ)
    (hloc : ∀ i ∈ places, lambda i=uOrder i+vOrder i+(1/6)*deltaOrder i) :
    (∑ i ∈ places, weight i*lambda i)=
      (∑ i ∈ places, weight i*uOrder i)+(∑ i ∈ places, weight i*vOrder i)+
        (1/6)*(∑ i ∈ places, weight i*deltaOrder i) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hloc i hi]
  ring

theorem normalized_place_collapse {ι : Type*} (places : Finset ι) (weight : ι → ℝ)
    (coefficient : ℝ) (hweights : ∑ i ∈ places, weight i=1) :
    (∑ i ∈ places, weight i*coefficient)=coefficient := by rw [← Finset.sum_mul,hweights,one_mul]

/-- The canonical height decomposition is an external Neron-theory input;
the exceptional finite and archimedean contribution is kept as a parameter. -/
theorem exact_global_height_account (hP hDouble good exceptional uLog vLog deltaLog : ℝ)
    (hquad : hDouble=4*hP) (hdecomposition : hDouble=good+exceptional)
    (hgood : good=uLog+vLog+(1/6)*deltaLog) :
    4*hP=uLog+vLog+(1/6)*deltaLog+exceptional := by linarith

theorem source_contact_bound (hP exceptional uLog vLog deltaLog lower : ℝ)
    (haccount : 4*hP=uLog+vLog+(1/6)*deltaLog+exceptional)
    (hLower : lower ≤ exceptional) (hv : 0 ≤ vLog) (hdelta : 0 ≤ deltaLog) :
    uLog ≤ 4*hP-lower := by linarith

theorem conditional_cycle_height_transfer (c hR hQ good exceptional : ℝ)
    (hc : c ≠ 0) (hidentified : hQ=c^2*hR)
    (haccount : 4*hR=good+exceptional) : (4/c^2)*hQ=good+exceptional := by
  rw [hidentified]
  field_simp
  nlinarith [sq_pos_of_ne_zero hc]

theorem primitive_row : Nat.Coprime 451080529 9184114578 := by decide +kernel
theorem row_numerator : (451080529:ℤ)=29*15554501 := by norm_num
theorem row_denominator : (9184114578:ℤ)=6*17*90040339 := by norm_num
theorem row_cusp : (9184114578:ℤ)^4-432*451080529^4=
    2^5*3^3*(229*1091*11471254229291)^2 := by norm_num
theorem row_good_log_account :
    Real.log (451080529:ℝ)+Real.log ((9184114578:ℝ)/6)+
      (1/6)*Real.log ((229*1091*11471254229291:ℝ)^2)=
    Real.log (451080529:ℝ)+Real.log ((9184114578:ℝ)/6)+
      (1/3)*Real.log (229*1091*11471254229291:ℝ) := by rw [Real.log_pow]; ring
end ArithCoh.Parshin.KummerStrictLoss.Global
