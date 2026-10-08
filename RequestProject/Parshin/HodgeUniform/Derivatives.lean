import RequestProject.Parshin.HodgeUniform.Roots

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.HodgeUniform
open HodgePatch

def centerFy (t : ℝ) (u v : ℂ) : ℂ :=
  quarticDerivative (1-(t:ℂ)^4) (-(t:ℂ)^3) (-2*u) (-(t:ℂ)*centerA t u) v

def plusFy (t : ℝ) (u z : ℂ) : ℂ :=
  quarticDerivative ((t:ℂ)^8*(1-(t:ℂ)^4)) (-(t:ℂ)^8)
    (-2*(Complex.I+u*(t:ℂ)^2)) (-linearError (u*(t:ℂ)^2)) z-(3+Complex.I)

theorem centerFy_bound {t : ℝ} {u v : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) (hv : ‖v-1‖ ≤ 1/5) : ‖centerFy t u v‖ < 8 := by
  obtain ⟨hn,h2,h3,h4,h6,h8⟩ := small_powers ht hb
  have ha := leading_bound ht hb
  have hA := centerA_bound ht hb hu
  have hvn : ‖v‖ ≤ 6/5 := (norm_le_insert 1 v).trans (by rw [norm_sub_rev]; norm_num; linarith)
  have h := quarticDerivative_norm_le (1-(t:ℂ)^4) (-(t:ℂ)^3) (-2*u)
    (-(t:ℂ)*centerA t u) v (by norm_num) hvn
  have htA : t*‖centerA t u‖ ≤ (1/20:ℝ)*(3001/1000) := by gcongr
  norm_num only [norm_neg,norm_mul,norm_pow,Complex.norm_ofNat,hn] at h
  change ‖centerFy t u v‖ < 8
  unfold centerFy
  linarith

theorem centerFy_ne {t : ℝ} {u v : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) (hv : ‖v-1‖ ≤ 1/5) : centerFy t u v ≠ 0 := by
  obtain ⟨ha,hb3,hc,hm,_⟩ := center_coefficients ht hb hu
  have hm0 : centerM t u ≠ 0 := by intro h; rw [h,norm_zero] at hm; norm_num at hm
  have hder : 4*‖1-(t:ℂ)^4‖*((1:ℝ)/5)^3+
      3*‖4*(1-(t:ℂ)^4)-(t:ℂ)^3‖*(1/5)^2+
      2*‖6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u‖*(1/5)+‖(0:ℂ)‖ ≤ (9/10)*‖centerM t u‖ := by
    norm_num only [norm_zero]; linarith
  have h := quartic_contraction_derivative_ne (1-(t:ℂ)^4)
    (4*(1-(t:ℂ)^4)-(t:ℂ)^3) (6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u)
    0 (centerM t u) (v-1) (by norm_num) hm0 (by norm_num : (9/10:ℝ)<1) hv hder
  have he : quarticDerivative (1-(t:ℂ)^4) (4*(1-(t:ℂ)^4)-(t:ℂ)^3)
      (6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u) 0 (v-1)+centerM t u = centerFy t u v := by
    simp only [quarticDerivative,centerM,centerFy]; ring
  rwa [he] at h

theorem plusFy_bounds {t : ℝ} {u z : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) (hz : ‖z‖ ≤ 1/20) : ‖plusFy t u z‖ < 5 ∧ plusFy t u z ≠ 0 := by
  obtain ⟨ha,hb3,hc,hd,_⟩ := plus_coefficients ht hb hu
  have h := quarticDerivative_norm_le ((t:ℂ)^8*(1-(t:ℂ)^4)) (-(t:ℂ)^8)
    (-2*(Complex.I+u*(t:ℂ)^2)) (-linearError (u*(t:ℂ)^2)) z (by norm_num) hz
  have hm : 3 ≤ ‖-(3+Complex.I)‖ := by simp only [norm_neg]; simpa using Complex.re_le_norm ((3:ℂ)+Complex.I)
  have hm0 : -(3+Complex.I) ≠ 0 := by intro h; rw [h,norm_zero] at hm; norm_num at hm
  have hmup : ‖3+Complex.I‖ ≤ 4 := by
    have h := norm_add_le (3:ℂ) Complex.I
    norm_num at h; exact h
  have hder : 4*‖(t:ℂ)^8*(1-(t:ℂ)^4)‖*((1:ℝ)/20)^3+
      3*‖-(t:ℂ)^8‖*(1/20)^2+2*‖-2*(Complex.I+u*(t:ℂ)^2)‖*(1/20)+
      ‖-linearError (u*(t:ℂ)^2)‖ ≤ (1/10)*‖-(3+Complex.I)‖ := by linarith
  constructor
  · unfold plusFy
    have hh := norm_sub_le
      (quarticDerivative ((t:ℂ)^8*(1-(t:ℂ)^4)) (-(t:ℂ)^8)
        (-2*(Complex.I+u*(t:ℂ)^2)) (-linearError (u*(t:ℂ)^2)) z) (3+Complex.I)
    linarith
  · have h := quartic_contraction_derivative_ne ((t:ℂ)^8*(1-(t:ℂ)^4)) (-(t:ℂ)^8)
      (-2*(Complex.I+u*(t:ℂ)^2)) (-linearError (u*(t:ℂ)^2)) (-(3+Complex.I)) z
      (by norm_num) hm0 (by norm_num : (1/10:ℝ)<1) hz hder
    simpa only [plusFy,sub_eq_add_neg] using h

theorem fy_center_actual {t : ℝ} (ht : t ≠ 0) (u v : ℂ) :
    (t:ℂ)*fy (t⁻¹^2) (u*(t:ℂ)^2) ((t:ℂ)*v) = centerFy t u v := by
  unfold fy centerFy quarticDerivative centerA
  push_cast
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp; ring

theorem fy_plus_actual {t : ℝ} (ht : t ≠ 0) (u z : ℂ) :
    fy (t⁻¹^2) (Complex.I+u*(t:ℂ)^2) (z*(t:ℂ)^4) = plusFy t u z := by
  unfold fy plusFy quarticDerivative linearError
  push_cast
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring_nf
  simp [Complex.I_sq,Complex.I_pow_three]
  ring

@[simp] theorem equation_star (k : ℝ) (x y : ℂ) :
    equation k (star x) (star y) = star (equation k x y) := by simp [equation]
@[simp] theorem fy_star (k : ℝ) (x y : ℂ) : fy k (star x) (star y) = star (fy k x y) := by simp [fy]

/-- Three actual roots with physical coordinate bounds, uniformly for t>0. -/
theorem actual_three_roots {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/20)
    {up um u0 : ℂ} (hp : ‖up‖ ≤ 1/10) (hm : ‖um‖ ≤ 1/10) (h0 : ‖u0‖ ≤ 1/10) :
    (∃ y : ℂ, ‖y‖ ≤ t^4/20 ∧ equation (t⁻¹^2) (Complex.I+up*(t:ℂ)^2) y=0) ∧
    (∃ y : ℂ, ‖y‖ ≤ t^4/20 ∧ equation (t⁻¹^2) (-Complex.I+um*(t:ℂ)^2) y=0) ∧
    (∃ y : ℂ, ‖y/(t:ℂ)-1‖ ≤ 1/5 ∧ equation (t⁻¹^2) (u0*(t:ℂ)^2) y=0) := by
  have hn : ‖(t:ℂ)‖ = t := (small_powers ht.le hb).1
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  obtain ⟨zp,hzp,_⟩ := plus_root ht.le hb hp
  obtain ⟨zm,hzm,_⟩ := plus_root ht.le hb (by simpa using hm : ‖star um‖ ≤ 1/10)
  obtain ⟨v,hv,_⟩ := center_root ht.le hb h0
  refine ⟨⟨zp*(t:ℂ)^4, ?_, ?_⟩, ⟨star zm*(t:ℂ)^4, ?_, ?_⟩, ⟨(t:ℂ)*v, ?_, ?_⟩⟩
  · rw [norm_mul,norm_pow,hn]; nlinarith [pow_nonneg ht.le 4]
  · rw [plus_actual (ne_of_gt ht),hzp.2,mul_zero]
  · rw [norm_mul,norm_pow,norm_star,hn]; nlinarith [pow_nonneg ht.le 4]
  · have h := congrArg star (plus_actual (ne_of_gt ht) (star um) zm)
    rw [hzm.2,mul_zero,star_zero] at h
    simpa [equation] using h
  · simpa [htc] using hv.1
  · rw [center_actual (ne_of_gt ht)]; exact hv.2

end ArithCoh.Parshin.HodgeUniform
