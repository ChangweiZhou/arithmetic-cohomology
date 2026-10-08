import RequestProject.Parshin.HodgeUniform.Equation

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.HodgeUniform
open HodgePatch

/-- A uniform central root is constructed, not assumed and not read from CAS. -/
theorem center_root {t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) : ∃! v : ℂ, ‖v-1‖ ≤ 1/5 ∧ center t u v = 0 := by
  obtain ⟨ha, hb3, hc, hm, he⟩ := center_coefficients ht hb hu
  have hm0 : centerM t u ≠ 0 := by
    intro h; rw [h, norm_zero] at hm; norm_num at hm
  have hmap : ‖1-(t:ℂ)^4‖*((1:ℝ)/5)^4+
      ‖4*(1-(t:ℂ)^4)-(t:ℂ)^3‖*(1/5)^3+
      ‖6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u‖*(1/5)^2+
      ‖(0:ℂ)‖*(1/5)+‖centerE t u‖ ≤ (1/5)*‖centerM t u‖ := by
    norm_num only [norm_zero]; nlinarith
  have hder : 4*‖1-(t:ℂ)^4‖*((1:ℝ)/5)^3+
      3*‖4*(1-(t:ℂ)^4)-(t:ℂ)^3‖*(1/5)^2+
      2*‖6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u‖*(1/5)+‖(0:ℂ)‖ ≤
      (9/10)*‖centerM t u‖ := by
    norm_num only [norm_zero]; nlinarith
  obtain ⟨z,hz,huniq⟩ := quartic_contraction_root (1-(t:ℂ)^4)
    (4*(1-(t:ℂ)^4)-(t:ℂ)^3) (6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u)
    0 (centerE t u) (centerM t u) (by norm_num) hm0
    (9/10:NNReal) (by norm_num) hmap hder
  refine ⟨1+z, ⟨by simpa using hz.1, ?_⟩, ?_⟩
  · rw [center_taylor]; exact hz.2
  · intro v hv
    have heq : 1+(v-1) = v := by ring
    have h := huniq (v-1) ⟨hv.1, by rw [← center_taylor, heq]; exact hv.2⟩
    linear_combination h

theorem plus_coefficients {t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) :
    ‖(t:ℂ)^8*(1-(t:ℂ)^4)‖ ≤ (1/20:ℝ)^8 ∧
    ‖-(t:ℂ)^8‖ ≤ (1/20:ℝ)^8 ∧
    ‖-2*(Complex.I+u*(t:ℂ)^2)‖ ≤ 4001/2000 ∧
    ‖-linearError (u*(t:ℂ)^2)‖ ≤ 1/3000 ∧
    ‖-(2*Complex.I*u+u^2*(t:ℂ)^2)^2‖ ≤ 41/1000 := by
  obtain ⟨hn,h2,h3,h4,h6,h8⟩ := small_powers ht hb
  have ha := leading_bound ht hb
  have hl : ‖u*(t:ℂ)^2‖ ≤ 1/4000 := by
    rw [norm_mul, norm_pow, hn]
    calc _ ≤ (1/10:ℝ)*(1/20)^2 := by gcongr
         _ = _ := by norm_num
  have hx : ‖Complex.I+u*(t:ℂ)^2‖ ≤ 4001/4000 :=
    (norm_add_le _ _).trans (by simp only [Complex.norm_I]; linarith)
  have hd := quarticEval_norm_le 0 1 (3*Complex.I) (-1) 0
    (u*(t:ℂ)^2) (by norm_num) hl
  have heq : quarticEval 0 1 (3*Complex.I) (-1) 0 (u*(t:ℂ)^2) = linearError (u*(t:ℂ)^2) := by
    unfold quarticEval linearError; ring
  rw [heq] at hd
  norm_num [norm_mul] at hd
  have he : ‖2*Complex.I*u+u^2*(t:ℂ)^2‖ ≤ 2*(1/10:ℝ)+(1/10)^2*(1/20)^2 := by
    calc _ ≤ ‖2*Complex.I*u‖+‖u^2*(t:ℂ)^2‖ := norm_add_le _ _
         _ = 2*‖u‖+‖u‖^2*t^2 := by norm_num only [norm_mul,norm_pow,Complex.norm_I,Complex.norm_ofNat,hn]
         _ ≤ _ := by
           have hs : ‖u‖^2*t^2 ≤ (1/10:ℝ)^2*(1/20)^2 := by gcongr
           linarith only [hu,hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [norm_mul,norm_pow,hn]
    calc _ ≤ t^8*1 := by gcongr
         _ ≤ _ := by simpa using h8
  · simpa only [norm_neg,norm_pow,hn] using h8
  · norm_num only [norm_mul,norm_neg,Complex.norm_ofNat]; linarith
  · simpa only [norm_neg] using (show ‖linearError (u*(t:ℂ)^2)‖ ≤ 1/3000 by linarith)
  · rw [norm_neg,norm_pow]
    have hsq : ‖2*Complex.I*u+u^2*(t:ℂ)^2‖^2 ≤ (2*(1/10:ℝ)+(1/10)^2*(1/20)^2)^2 := by gcongr
    norm_num at hsq ⊢; linarith

/-- Uniform branch above the i-patch; the equation is the actual scaled quartic. -/
theorem plus_root {t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) : ∃! z : ℂ, ‖z‖ ≤ 1/20 ∧ plus t u z = 0 := by
  obtain ⟨ha,hb3,hc,hd,he⟩ := plus_coefficients ht hb hu
  have hm : 3 ≤ ‖-(3+Complex.I)‖ := by
    simp only [norm_neg]; simpa using Complex.re_le_norm ((3:ℂ)+Complex.I)
  have hm0 : -(3+Complex.I) ≠ 0 := by intro h; rw [h,norm_zero] at hm; norm_num at hm
  have hmap : ‖(t:ℂ)^8*(1-(t:ℂ)^4)‖*((1:ℝ)/20)^4+
      ‖-(t:ℂ)^8‖*(1/20)^3+‖-2*(Complex.I+u*(t:ℂ)^2)‖*(1/20)^2+
      ‖-linearError (u*(t:ℂ)^2)‖*(1/20)+‖-(2*Complex.I*u+u^2*(t:ℂ)^2)^2‖ ≤
      (1/20)*‖-(3+Complex.I)‖ := by linarith
  have hder : 4*‖(t:ℂ)^8*(1-(t:ℂ)^4)‖*((1:ℝ)/20)^3+
      3*‖-(t:ℂ)^8‖*(1/20)^2+2*‖-2*(Complex.I+u*(t:ℂ)^2)‖*(1/20)+
      ‖-linearError (u*(t:ℂ)^2)‖ ≤ (1/10)*‖-(3+Complex.I)‖ := by linarith
  have h := quartic_contraction_root ((t:ℂ)^8*(1-(t:ℂ)^4)) (-(t:ℂ)^8)
    (-2*(Complex.I+u*(t:ℂ)^2)) (-linearError (u*(t:ℂ)^2))
    (-(2*Complex.I*u+u^2*(t:ℂ)^2)^2) (-(3+Complex.I))
    (by norm_num) hm0 (1/10:NNReal) (by norm_num) hmap hder
  have heq (z : ℂ) : quarticEval ((t:ℂ)^8*(1-(t:ℂ)^4)) (-(t:ℂ)^8)
      (-2*(Complex.I+u*(t:ℂ)^2)) (-linearError (u*(t:ℂ)^2))
      (-(2*Complex.I*u+u^2*(t:ℂ)^2)^2) z+ (-(3+Complex.I))*z = plus t u z := by
    unfold quarticEval plus; ring
  simpa only [heq] using h

end ArithCoh.Parshin.HodgeUniform
