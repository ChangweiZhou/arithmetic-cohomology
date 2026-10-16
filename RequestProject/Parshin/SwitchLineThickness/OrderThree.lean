import RequestProject.Parshin.IntrinsicDescent.EvenRamification
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Three

/-- Genus-three RH with a degree-three quotient and invariant H1 dimension
four would require minus one fixed point. -/
theorem RH_forbids_four_invariants (q r : ℤ) (hr : 0 ≤ r)
    (hinv : 2*q=4) (hRH : 4=3*(2*q-2)+2*r) : False := by omega

theorem four_invariants_force_negative_fixed_count (q r : ℤ)
    (hinv : 2*q=4) (hRH : 4=3*(2*q-2)+2*r) : r= -1 := by omega

/-- A geometric trace/invariant-dimension realization excludes BOTH
nontrivial powers. The exclusion is not inferred from a mod-2 matrix. -/
theorem stable_form_requires_three {R A : Type*} [Group R] [Group A]
    (rho : A →* R) (tau : R) (htau : tau^3=1)
    (hforbid1 : ∀ a, rho a ≠ tau) (hforbid2 : ∀ a, rho a ≠ tau^2)
    (a : A) (e : ℕ) (hstable : rho a*tau^e=1) : 3 ∣ e := by
  have hp : tau^e=tau^(e % 3) := by
    conv_lhs => rw [show e=3*(e/3)+e % 3 by omega]
    rw [pow_add,pow_mul,htau,one_pow,one_mul]
  have hm : e % 3<3 := Nat.mod_lt _ (by norm_num)
  have hcases : e % 3=0 ∨ e % 3=1 ∨ e % 3=2 := by omega
  rcases hcases with h|h|h
  · exact Nat.dvd_of_mod_eq_zero h
  · have hpow : tau^e=tau := by rw [hp,h,pow_one]
    have hrel : rho a=tau^2 := by
      calc
        rho a = rho a*(tau*tau^2) := by rw [← pow_succ',htau,mul_one]
        _ = (rho a*tau)*tau^2 := by group
        _ = tau^2 := by rw [← hpow,hstable,one_mul]
    exact (hforbid2 a hrel).elim
  · have hpow : tau^e=tau^2 := by rw [hp,h]
    have hrel : rho a=tau := by
      calc
        rho a = rho a*(tau^2*tau) := by rw [← pow_succ,htau,mul_one]
        _ = (rho a*tau^2)*tau := by group
        _ = tau := by rw [← hpow,hstable,one_mul]
    exact (hforbid1 a hrel).elim

theorem triple_different_mass (e d : ℕ) (he : 0<e) (hthree : 3 ∣ e)
    (hd : e-1 ≤ d) : (2/3:ℝ)*e ≤ d := by
  have h3 : 3 ≤ e := Nat.le_of_dvd he hthree
  have hnat : 2*e ≤ 3*d := by omega
  have hr : (2:ℝ)*e ≤ 3*d := by exact_mod_cast hnat
  linarith

theorem triple_completion_sum {W : Type*} (s : Finset W) (e f d : W → ℕ) (degree : ℕ)
    (he : ∀ w ∈ s, 0<e w ∧ 3 ∣ e w)
    (hd : ∀ w ∈ s, e w-1 ≤ d w)
    (hdegree : ∑ w ∈ s,e w*f w=degree) :
    (2/3:ℝ)*degree ≤ ∑ w ∈ s,(f w:ℝ)*(d w:ℝ) := by
  have hh : ∀ w ∈ s, (2/3:ℝ)*(f w:ℝ)*(e w:ℝ) ≤ (f w:ℝ)*(d w:ℝ) := by
    intro w hw
    have ht := triple_different_mass (e w) (d w) (he w hw).1 (he w hw).2 (hd w hw)
    have hf : (0:ℝ) ≤ f w := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht hf]
  have hs := Finset.sum_le_sum hh
  have hc : (∑ w ∈ s,(f w:ℝ)*(e w:ℝ))=(degree:ℝ) := by
    exact_mod_cast (show (∑ w ∈ s,f w*e w)=degree by simpa [mul_comm] using hdegree)
  simpa only [mul_assoc,← Finset.mul_sum,hc] using hs
end ArithCoh.Parshin.SwitchLineThickness.Three
