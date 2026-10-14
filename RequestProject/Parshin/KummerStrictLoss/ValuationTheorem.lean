import RequestProject.Parshin.KummerStrictLoss.LocalContact
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ArithCoh.Parshin.KummerStrictLoss.Local
open Algebra Valuation
variable {F : Type*} [Field F] [CharZero F]

/-- Universal valuation formula for the specified Kummer coordinate, with
only the tame unit conditions on 2 and 3. No bound on depth or ramification
and no case classification is supplied as a hypothesis. -/
theorem exact_local_contact (v : AddValuation F (WithTop ℝ))
    (h2 : ord v (2:F)=0) (h3 : ord v (3:F)=0)
    (z k : F) (hz : z ≠ 0) (hA : A z ≠ 0) (hB : B z ≠ 0) (hC : C z ≠ 0)
    (hk : k^2=w z) :
    localCoefficient v z=|ord v k|+(1/6)*max 0 (ord v (k^4-432)) := by
  have hu := units v h2 h3
  have hs := source_order v z k hz hB hC hk
  have hc := cusp_order v z k hA hB hk
  by_cases htneg : ord v z<0
  · have ha : ord v (A z)=2*ord v z := by
      simpa [A,sub_eq_add_neg] using quadratic_negative v z (-48) hz (by norm_num) (by simpa using hu.2.1) htneg
    have hb : ord v (B z)=2*ord v z := quadratic_negative v z 16 hz (by norm_num) hu.1 htneg
    have hcc : ord v (C z)=2*ord v z := quadratic_negative v z 144 hz (by norm_num) hu.2.2.1 htneg
    have hn := numerator_negative v h2 h3 z hz hA htneg ha
    have hnne : N z ≠ 0 := by intro h; rw [h,ord_zero] at hn; linarith
    have ho := double_order v h2 h3 z hz hA hB hC hnne
    rw [ha,hb,hcc,hn] at ho
    rw [hb,hcc] at hs
    rw [ha,hb] at hc
    have hko : ord v k=ord v z/2 := by linarith
    have hco : ord v (k^4-432)=2*ord v z := by linarith
    have hxo : ord v (xDouble z)=ord v z := by linarith
    simp only [localCoefficient,hko,hco,hxo,max_eq_left (by linarith : 2*ord v z ≤ 0),
      max_eq_right (by linarith : 0 ≤ -ord v z),abs_of_neg (by linarith : ord v z/2<0)]
    ring
  have ht : 0 ≤ ord v z := le_of_not_gt htneg
  obtain ⟨ha,hb,hcc⟩ := quadratic_nonneg v z hz ht
  by_cases htpos : 0<ord v z
  · have hao : ord v (A z)=0 := by
      simpa [A,sub_eq_add_neg] using quadratic_positive v z (-48) hz (by norm_num) (by simpa using hu.2.1) htpos
    have hbo : ord v (B z)=0 := quadratic_positive v z 16 hz (by norm_num) hu.1 htpos
    have hcco : ord v (C z)=0 := quadratic_positive v z 144 hz (by norm_num) hu.2.2.1 htpos
    have hn := numerator_unit_z v h2 h3 z hz htpos
    have ho := double_order v h2 h3 z hz hA hB hC (numerator_ne_z v h2 h3 z hz htpos)
    rw [hao,hbo,hcco,hn] at ho
    rw [hbo,hcco] at hs
    rw [hao,hbo] at hc
    have hko : ord v k=ord v z/2 := by linarith
    have hco : ord v (k^4-432)=0 := by linarith
    have hxo : ord v (xDouble z)= -ord v z := by linarith
    simp only [localCoefficient,hko,hco,hxo,neg_neg,max_self,
      max_eq_right ht,abs_of_pos (by linarith : 0<ord v z/2)]
    ring
  have ht0 : ord v z=0 := by linarith
  have hab := pair_exclusion v hA hB (by rw [A_B_difference]; norm_num) (by rw [A_B_difference]; exact hu.2.2.2.1)
  have hac := pair_exclusion v hA hC (by rw [A_C_difference]; norm_num) (by rw [A_C_difference]; exact hu.2.2.2.2.1)
  have hbc := pair_exclusion v hB hC (by rw [B_C_difference]; norm_num) (by rw [B_C_difference]; exact hu.2.2.2.2.2.1)
  by_cases hapos : 0<ord v (A z)
  · have hb0 : ord v (B z)=0 := by
      have hh : ¬0<ord v (B z) := fun h => hab ⟨hapos,h⟩
      exact le_antisymm (le_of_not_gt hh) hb
    have hc0 : ord v (C z)=0 := by
      have hh : ¬0<ord v (C z) := fun h => hac ⟨hapos,h⟩
      exact le_antisymm (le_of_not_gt hh) hcc
    have hn := numerator_unit_A v h2 h3 z hz hA ht0 hapos
    have ho := double_order v h2 h3 z hz hA hB hC (numerator_ne_A v h2 h3 z hz hA ht0 hapos)
    rw [ht0,hb0,hc0,hn] at ho
    rw [ht0,hb0,hc0] at hs
    rw [hb0] at hc
    have hk0 : ord v k=0 := by linarith
    have hxo : ord v (xDouble z)= -ord v (A z) := by linarith
    have hco : ord v (k^4-432)=3*ord v (A z) := by linarith
    simp only [localCoefficient,hk0,hxo,hco,abs_zero,zero_add,neg_neg,
      max_eq_right ha,max_eq_right (by linarith : 0 ≤ 3*ord v (A z))]
    ring
  have ha0 : ord v (A z)=0 := by linarith
  by_cases hbpos : 0<ord v (B z)
  · have hc0 : ord v (C z)=0 := by
      have hh : ¬0<ord v (C z) := fun h => hbc ⟨hbpos,h⟩
      exact le_antisymm (le_of_not_gt hh) hcc
    have hn := numerator_unit_B v h2 h3 z hz ht hbpos
    have ho := double_order v h2 h3 z hz hA hB hC (numerator_ne_B v h2 h3 z hz ht hbpos)
    rw [ht0,ha0,hc0,hn] at ho
    rw [ht0,hc0] at hs
    rw [ha0] at hc
    have hko : ord v k= -ord v (B z)/2 := by linarith
    have hxo : ord v (xDouble z)= -ord v (B z) := by linarith
    have hco : ord v (k^4-432)= -2*ord v (B z) := by linarith
    simp only [localCoefficient,hko,hxo,hco,neg_neg,max_eq_right hb,
      max_eq_left (by linarith : -2*ord v (B z) ≤ 0),abs_of_neg (by linarith : -ord v (B z)/2<0)]
    ring
  have hb0 : ord v (B z)=0 := by linarith
  by_cases hcpos : 0<ord v (C z)
  · have hn := numerator_unit_C v h2 h3 z hz ht hcpos
    have ho := double_order v h2 h3 z hz hA hB hC (numerator_ne_C v h2 h3 z hz ht hcpos)
    rw [ht0,ha0,hb0,hn] at ho
    rw [ht0,hb0] at hs
    rw [ha0,hb0] at hc
    have hko : ord v k=ord v (C z)/2 := by linarith
    have hxo : ord v (xDouble z)= -ord v (C z) := by linarith
    have hco : ord v (k^4-432)=0 := by linarith
    simp only [localCoefficient,hko,hxo,hco,neg_neg,max_self,max_eq_right hcc,
      abs_of_pos (by linarith : 0<ord v (C z)/2)]
    ring
  have hc0 : ord v (C z)=0 := by linarith
  have hk0 : ord v k=0 := by rw [ht0,hb0,hc0] at hs; linarith
  have hco : ord v (k^4-432)=0 := by rw [ha0,hb0] at hc; linarith
  have hlocal : localCoefficient v z=0 := by
    by_cases hn0 : N z=0
    · simp [localCoefficient,xDouble,hn0]
    · have ho := double_order v h2 h3 z hz hA hB hC hn0
      rw [ht0,ha0,hb0,hc0] at ho
      have hn := numerator_nonneg v z hz ht
      have hge : 0 ≤ ord v (xDouble z) := by linarith
      simp [localCoefficient,max_eq_left (neg_nonpos.mpr hge)]
  simp [hlocal,hk0,hco]

theorem root_independence (v : AddValuation F (WithTop ℝ))
    (h2 : ord v (2:F)=0) (h3 : ord v (3:F)=0) (z z' k : F)
    (hz : z ≠ 0) (hA : A z ≠ 0) (hB : B z ≠ 0) (hC : C z ≠ 0) (hk : k^2=w z)
    (hz' : z' ≠ 0) (hA' : A z' ≠ 0) (hB' : B z' ≠ 0) (hC' : C z' ≠ 0) (hk' : k^2=w z') :
    localCoefficient v z=localCoefficient v z' := by
  rw [exact_local_contact v h2 h3 z k hz hA hB hC hk,
    exact_local_contact v h2 h3 z' k hz' hA' hB' hC' hk']
end ArithCoh.Parshin.KummerStrictLoss.Local
