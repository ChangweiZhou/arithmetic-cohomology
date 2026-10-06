module
public import RequestProject.Parshin.Atlas.Sturm
public import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.K4Pencil

theorem no_rational_root (q : ℚ) : D (q:ℝ) ≠ 0 := by
  rw [Rat.cast_def]
  exact rational_parameter_nonzero (Rat.isCoprime_num_den q) (by exact_mod_cast q.den_ne_zero)

theorem real_root_irrational {x : ℝ} (hx : D x = 0) : Irrational x := by
  intro h
  rcases h with ⟨q,hq⟩
  subst x
  exact no_rational_root q hx

theorem real_root_simple {x : ℝ} (hx : D x = 0) : parameterDerivative x ≠ 0 := by
  intro hd
  have h0 : sturm0 x = 0 := by rw [(sturm_initial x).1,hx]
  have h1 : sturm1 x = 0 := by rw [(sturm_initial x).2,hd]
  have h2 : sturm2 x = 0 := by
    have h := sturm_step0 x
    rw [h0,h1,mul_zero,mul_zero] at h
    linarith
  have h3 : sturm3 x = 0 := by
    have h := sturm_step1 x
    rw [h1,h2,mul_zero,mul_zero] at h
    linarith
  have h4 : sturm4 x = 0 := by
    have h := sturm_step2 x
    rw [h2,h3,mul_zero,mul_zero] at h
    linarith
  have h5 : sturm5 x = 0 := by
    have h := sturm_step3 x
    rw [h3,h4,mul_zero,mul_zero] at h
    linarith
  have h6 : sturm6 x = 0 := by
    have h := sturm_step4 x
    rw [h4,h5,mul_zero,mul_zero] at h
    linarith
  have h7 : sturm7 x = 0 := by
    have h := sturm_step5 x
    rw [h5,h6,mul_zero,mul_zero] at h
    linarith
  have h8 : sturm8 x = 0 := by
    have h := sturm_step6 x
    rw [h6,h7,mul_zero,mul_zero] at h
    linarith
  have h9 : sturm9 x = 0 := by
    have h := sturm_step7 x
    rw [h7,h8,mul_zero,mul_zero] at h
    linarith
  have h10 : sturm10 x = 0 := by
    have h := sturm_step8 x
    rw [h8,h9,mul_zero,mul_zero] at h
    linarith
  have h11 : sturm11 x = 0 := by
    have h := sturm_step9 x
    rw [h9,h10,mul_zero,mul_zero] at h
    linarith
  have h12 : sturm12 x = 0 := by
    have h := sturm_step10 x
    rw [h10,h11,mul_zero,mul_zero] at h
    linarith
  have h13 : sturm13 x = 0 := by
    have h := sturm_step11 x
    rw [h11,h12,mul_zero,mul_zero] at h
    linarith
  have h14 : sturm14 x = 0 := by
    have h := sturm_step12 x
    rw [h12,h13,mul_zero,mul_zero] at h
    linarith
  have h15 : sturm15 x = 0 := by
    have h := sturm_step13 x
    rw [h13,h14,mul_zero,mul_zero] at h
    linarith
  have h16 : sturm16 x = 0 := by
    have h := sturm_step14 x
    rw [h14,h15,mul_zero,mul_zero] at h
    linarith
  have h17 : sturm17 x = 0 := by
    have h := sturm_step15 x
    rw [h15,h16,mul_zero,mul_zero] at h
    linarith
  have h18 : sturm18 x = 0 := by
    have h := sturm_step16 x
    rw [h16,h17,mul_zero,mul_zero] at h
    linarith
  have h19 : sturm19 x = 0 := by
    have h := sturm_step17 x
    rw [h17,h18,mul_zero,mul_zero] at h
    linarith
  have h20 : sturm20 x = 0 := by
    have h := sturm_step18 x
    rw [h18,h19,mul_zero,mul_zero] at h
    linarith
  have h21 : sturm21 x = 0 := by
    have h := sturm_step19 x
    rw [h19,h20,mul_zero,mul_zero] at h
    linarith
  norm_num [sturm21] at h21

def intervalLeft (i : Fin 7) : ℝ := ![-82,-56,-29,-2,3,4,5] i
def intervalRight (i : Fin 7) : ℝ := ![-81,-55,-28,-1,4,5,6] i

theorem interval_order (i : Fin 7) : intervalLeft i < intervalRight i := by
  fin_cases i <;> norm_num [intervalLeft,intervalRight]

theorem interval_sign_change (i : Fin 7) : D (intervalLeft i)*D (intervalRight i) < 0 := by
  fin_cases i <;> norm_num [intervalLeft,intervalRight,D]

theorem sign_change_root {a b : ℝ} (hab : a < b) (hs : D a*D b < 0) :
    ∃ x ∈ Set.Ioo a b, D x = 0 := by
  have hc : Continuous (fun x : ℝ => D x) := by unfold D; fun_prop
  have ha0 : D a ≠ 0 := by intro h; rw [h,zero_mul] at hs; linarith
  have hb0 : D b ≠ 0 := by intro h; rw [h,mul_zero] at hs; linarith
  have hex : ∃ x ∈ Set.Icc a b, D x = 0 := by
    by_cases ha : D a < 0
    · have hb : 0 < D b := by nlinarith
      exact intermediate_value_Icc hab.le hc.continuousOn ⟨ha.le,hb.le⟩
    · have ha : 0 < D a := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm ha0)
      have hb : D b < 0 := by nlinarith
      exact intermediate_value_Icc' hab.le hc.continuousOn ⟨hb.le,ha.le⟩
  rcases hex with ⟨x,hx,hD⟩
  refine ⟨x,⟨?_,?_⟩,hD⟩
  · exact lt_of_le_of_ne hx.1 (by intro h; subst x; exact ha0 hD)
  · exact lt_of_le_of_ne hx.2 (by intro h; subst x; exact hb0 hD)

theorem seven_real_root_intervals (i : Fin 7) :
    ∃ x ∈ Set.Ioo (intervalLeft i) (intervalRight i), D x = 0 ∧
      Irrational x ∧ parameterDerivative x ≠ 0 := by
  rcases sign_change_root (interval_order i) (interval_sign_change i) with ⟨x,hx,hD⟩
  exact ⟨x,hx,hD,real_root_irrational hD,real_root_simple hD⟩
end ArithCoh.Parshin.Atlas
