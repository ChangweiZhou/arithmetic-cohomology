import RequestProject.Parshin.HodgePatch.C3Branches

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section

namespace ArithCoh.Parshin.HodgeUniform
open HodgePatch

/-- The actual affine plane quartic, with real family parameter. -/
def equation (k : ℝ) (x y : ℂ) : ℂ :=
  ((k:ℂ)^2-1)*y^4-y^3-2*(k:ℂ)^2*x*y^2-(x^3+2*x+3)*y-(x^2+1)^2

def fy (k : ℝ) (x y : ℂ) : ℂ :=
  4*((k:ℂ)^2-1)*y^3-3*y^2-4*(k:ℂ)^2*x*y-(x^3+2*x+3)

/-- Small parameter t=1/sqrt(k); rescale x=u*t² and y=t*v. -/
def center (t : ℝ) (u v : ℂ) : ℂ :=
  (1-(t:ℂ)^4)*v^4-(t:ℂ)^3*v^3-2*u*v^2-
    (t:ℂ)*((t:ℂ)^6*u^3+2*(t:ℂ)^2*u+3)*v-(1+(t:ℂ)^4*u^2)^2

def centerA (t : ℝ) (u : ℂ) : ℂ := (t:ℂ)^6*u^3+2*(t:ℂ)^2*u+3

def centerM (t : ℝ) (u : ℂ) : ℂ :=
  4*(1-(t:ℂ)^4)-3*(t:ℂ)^3-4*u-(t:ℂ)*centerA t u

def centerE (t : ℝ) (u : ℂ) : ℂ :=
  -(t:ℂ)^4-(t:ℂ)^3-2*u-(t:ℂ)*centerA t u-2*(t:ℂ)^4*u^2-(t:ℂ)^8*u^4

/-- Rescale x=i+u*t² and y=z*t⁴. No division by t occurs in this polynomial. -/
def plus (t : ℝ) (u z : ℂ) : ℂ :=
  (t:ℂ)^8*(1-(t:ℂ)^4)*z^4-(t:ℂ)^8*z^3-2*(Complex.I+u*(t:ℂ)^2)*z^2-
    HodgePatch.linearError (u*(t:ℂ)^2)*z-(2*Complex.I*u+u^2*(t:ℂ)^2)^2-(3+Complex.I)*z

theorem center_actual {t : ℝ} (ht : t ≠ 0) (u v : ℂ) :
    equation (t⁻¹^2) (u*(t:ℂ)^2) ((t:ℂ)*v) = center t u v := by
  unfold equation center
  push_cast
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

theorem plus_actual {t : ℝ} (ht : t ≠ 0) (u z : ℂ) :
    equation (t⁻¹^2) (Complex.I+u*(t:ℂ)^2) (z*(t:ℂ)^4) = (t:ℂ)^4*plus t u z := by
  unfold equation plus HodgePatch.linearError
  push_cast
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring_nf
  simp [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
  ring

theorem center_taylor (t : ℝ) (u z : ℂ) :
    center t u (1+z) = quarticEval (1-(t:ℂ)^4)
      (4*(1-(t:ℂ)^4)-(t:ℂ)^3)
      (6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u) 0 (centerE t u) z + centerM t u*z := by
  unfold center quarticEval centerM centerE centerA
  ring

theorem small_powers {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/20) :
    ‖(t:ℂ)‖ = t ∧ t^2 ≤ (1/20:ℝ)^2 ∧ t^3 ≤ (1/20:ℝ)^3 ∧
    t^4 ≤ (1/20:ℝ)^4 ∧ t^6 ≤ (1/20:ℝ)^6 ∧ t^8 ≤ (1/20:ℝ)^8 := by
  refine ⟨by simp [Complex.norm_real, abs_of_nonneg ht], ?_, ?_, ?_, ?_, ?_⟩ <;> gcongr

theorem leading_bound {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/20) :
    ‖1-(t:ℂ)^4‖ ≤ 1 := by
  have h4 := (small_powers ht hb).2.2.2.1
  have he : 1-(t:ℂ)^4 = ((1-t^4:ℝ):ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [pow_nonneg ht 4])]
  nlinarith [pow_nonneg ht 4]

theorem centerA_bound {t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) : ‖centerA t u‖ ≤ 3001/1000 := by
  obtain ⟨hn, h2, _, _, h6, _⟩ := small_powers ht hb
  have h := quarticEval_norm_le 0 ((t:ℂ)^6) 0 (2*(t:ℂ)^2) 3 u (by norm_num) hu
  have he : quarticEval 0 ((t:ℂ)^6) 0 (2*(t:ℂ)^2) 3 u = centerA t u := by
    unfold quarticEval centerA; ring
  rw [he] at h
  norm_num only [norm_mul, norm_pow, norm_zero, norm_one, Complex.norm_ofNat, hn, zero_mul, zero_add, add_zero] at h
  linarith

theorem center_coefficients {t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hu : ‖u‖ ≤ 1/10) :
    ‖1-(t:ℂ)^4‖ ≤ 1 ∧
    ‖4*(1-(t:ℂ)^4)-(t:ℂ)^3‖ ≤ 4001/1000 ∧
    ‖6*(1-(t:ℂ)^4)-3*(t:ℂ)^3-2*u‖ ≤ 6201/1000 ∧
    86/25 ≤ ‖centerM t u‖ ∧ ‖centerE t u‖ ≤ 351/1000 := by
  obtain ⟨hn, h2, h3, h4, h6, h8⟩ := small_powers ht hb
  have ha := leading_bound ht hb
  have hA := centerA_bound ht hb hu
  have hb3 := norm_sub_le (4*(1-(t:ℂ)^4)) ((t:ℂ)^3)
  have hc := (norm_sub_le (6*(1-(t:ℂ)^4)-3*(t:ℂ)^3) (2*u)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  norm_num only [norm_mul, norm_pow, Complex.norm_ofNat, hn] at hb3 hc
  have hm : ‖centerM t u-4‖ ≤ 4*t^4+3*t^3+4*‖u‖+t*‖centerA t u‖ := by
    have he : centerM t u-4 = -4*(t:ℂ)^4-3*(t:ℂ)^3-4*u-(t:ℂ)*centerA t u := by
      unfold centerM; ring
    rw [he]
    calc
      _ ≤ ‖-4*(t:ℂ)^4-3*(t:ℂ)^3-4*u‖+‖(t:ℂ)*centerA t u‖ := norm_sub_le _ _
      _ ≤ (‖-4*(t:ℂ)^4-3*(t:ℂ)^3‖+‖4*u‖)+‖(t:ℂ)*centerA t u‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((‖-4*(t:ℂ)^4‖+‖3*(t:ℂ)^3‖)+‖4*u‖)+‖(t:ℂ)*centerA t u‖ := by gcongr; exact norm_sub_le _ _
      _ = _ := by norm_num only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, hn]
  have hi := norm_le_insert (centerM t u) (4:ℂ)
  norm_num at hi
  have htA : t*‖centerA t u‖ ≤ (1/20:ℝ)*(3001/1000) := by gcongr
  have he : ‖centerE t u‖ ≤ t^4+t^3+2*‖u‖+t*‖centerA t u‖+2*t^4*‖u‖^2+t^8*‖u‖^4 := by
    unfold centerE
    calc
      _ ≤ ‖-(t:ℂ)^4-(t:ℂ)^3-2*u-(t:ℂ)*centerA t u-2*(t:ℂ)^4*u^2‖+‖(t:ℂ)^8*u^4‖ := norm_sub_le _ _
      _ ≤ (‖-(t:ℂ)^4-(t:ℂ)^3-2*u-(t:ℂ)*centerA t u‖+‖2*(t:ℂ)^4*u^2‖)+‖(t:ℂ)^8*u^4‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((‖-(t:ℂ)^4-(t:ℂ)^3-2*u‖+‖(t:ℂ)*centerA t u‖)+‖2*(t:ℂ)^4*u^2‖)+‖(t:ℂ)^8*u^4‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (((‖-(t:ℂ)^4-(t:ℂ)^3‖+‖2*u‖)+‖(t:ℂ)*centerA t u‖)+‖2*(t:ℂ)^4*u^2‖)+‖(t:ℂ)^8*u^4‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((((‖-(t:ℂ)^4‖+‖(t:ℂ)^3‖)+‖2*u‖)+‖(t:ℂ)*centerA t u‖)+‖2*(t:ℂ)^4*u^2‖)+‖(t:ℂ)^8*u^4‖ := by gcongr; exact norm_sub_le _ _
      _ = _ := by norm_num only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, hn]
  have hp2 : 2*t^4*‖u‖^2 ≤ 2*((1/20:ℝ)^4)*(1/10)^2 := by gcongr
  have hp4 : t^8*‖u‖^4 ≤ ((1/20:ℝ)^8)*(1/10)^4 := by gcongr
  refine ⟨ha, ?_, ?_, ?_, ?_⟩ <;> linarith

end ArithCoh.Parshin.HodgeUniform
