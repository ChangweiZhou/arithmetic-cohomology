import RequestProject.Parshin.HodgePatch.QuarticContraction
import RequestProject.Parshin.HodgePatch.C3Estimates

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section

namespace ArithCoh.Parshin.HodgePatch

def linearError (u : ℂ) : ℂ := -u+3*Complex.I*u^2+u^3

theorem plus_coefficient_bounds {u : ℂ} (hu : ‖u‖ ≤ 1/10) :
    ‖Complex.I+u‖ ≤ 11/10 ∧ ‖linearError u‖ ≤ 131/1000 ∧
    ‖(2*Complex.I*u+u^2)^2‖ ≤ (21/100)^2 := by
  have hx : ‖Complex.I+u‖ ≤ 11/10 := by
    calc _ ≤ ‖Complex.I‖+‖u‖ := norm_add_le _ _
         _ ≤ _ := by simp only [Complex.norm_I]; linarith
  have he : linearError u = quarticEval 0 1 (3*Complex.I) (-1) 0 u := by
    unfold linearError quarticEval; ring
  have hlin : ‖linearError u‖ ≤ 131/1000 := by
    rw [he]
    have h := quarticEval_norm_le 0 1 (3*Complex.I) (-1) 0 u (by norm_num) hu
    norm_num [norm_mul] at h
    exact h
  have hinside : ‖2*Complex.I*u+u^2‖ ≤ 21/100 := by
    have he : 2*Complex.I*u+u^2 = quarticEval 0 0 1 (2*Complex.I) 0 u := by
      unfold quarticEval; ring
    rw [he]
    have h := quarticEval_norm_le 0 0 1 (2*Complex.I) 0 u (by norm_num) hu
    norm_num [norm_mul] at h
    exact h
  refine ⟨hx, hlin, ?_⟩
  rw [norm_pow]
  gcongr

/-- The actual quartic has a unique small root for every x in the closed i-disc.
This is a Banach fixed-point construction, rather than an assumed Rouché result. -/
theorem c3_plus_root {u : ℂ} (hu : ‖u‖ ≤ 1/10) :
    ∃! y : ℂ, ‖y‖ ≤ 3/100 ∧ c3Equation (Complex.I+u) y = 0 := by
  obtain ⟨hx, hd, he⟩ := plus_coefficient_bounds hu
  have hm : 3 ≤ ‖-(3+Complex.I)‖ := by
    rw [norm_neg]
    simpa only [Complex.add_re, Complex.natCast_re, Complex.I_re, add_zero] using
      Complex.re_le_norm (3+Complex.I)
  have hm0 : -(3+Complex.I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hm; norm_num at hm
  have hc : ‖-18*(Complex.I+u)‖ ≤ 18*(11/10) := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 18)
  have hmap : ‖(8:ℂ)‖*((3:ℝ)/100)^4+‖(-1:ℂ)‖*(3/100)^3+
      ‖-18*(Complex.I+u)‖*(3/100)^2+‖-linearError u‖*(3/100)+
      ‖-(2*Complex.I*u+u^2)^2‖ ≤ (3/100)*‖-(3+Complex.I)‖ := by
    norm_num only [norm_neg, Complex.norm_ofNat, norm_one]
    simp only [norm_neg] at hm
    nlinarith
  have hder : 4*‖(8:ℂ)‖*((3:ℝ)/100)^3+3*‖(-1:ℂ)‖*(3/100)^2+
      2*‖-18*(Complex.I+u)‖*(3/100)+‖-linearError u‖ ≤
      (1/2)*‖-(3+Complex.I)‖ := by
    norm_num only [norm_neg, Complex.norm_ofNat, norm_one]
    simp only [norm_neg] at hm
    nlinarith
  have h := quartic_contraction_root 8 (-1) (-18*(Complex.I+u)) (-linearError u)
    (-(2*Complex.I*u+u^2)^2) (-(3+Complex.I)) (by norm_num) hm0
    (1/2 : NNReal) (by norm_num) hmap hder
  have eqn (y : ℂ) : quarticEval 8 (-1) (-18*(Complex.I+u)) (-linearError u)
      (-(2*Complex.I*u+u^2)^2) y + (-(3+Complex.I))*y = c3Equation (Complex.I+u) y := by
    rw [c3_taylor_i]
    unfold quarticEval linearError
    ring
  simpa only [eqn] using h

/-- The derivative upper bound is proved from the actual equation. -/
theorem c3_plus_Fy_bound {u y : ℂ} (hu : ‖u‖ ≤ 1/10) (hy : ‖y‖ ≤ 3/100) :
    ‖c3Fy (Complex.I+u) y‖ < 5 := by
  obtain ⟨hx, hd, _⟩ := plus_coefficient_bounds hu
  have hcenter : ‖(3:ℂ)+Complex.I‖ ≤ 16/5 := by
    have hs : ‖(3:ℂ)+Complex.I‖^2 = 10 := by
      rw [Complex.sq_norm]; norm_num [Complex.normSq_apply]
    nlinarith [norm_nonneg ((3:ℂ)+Complex.I)]
  have he : (Complex.I+u)^3+2*(Complex.I+u)+3 = (3+Complex.I)+linearError u := by
    unfold linearError
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_three]
    ring
  have hA : ‖(Complex.I+u)^3+2*(Complex.I+u)+3‖ ≤ 16/5+131/1000 := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hcenter hd)
  have hc : ‖-18*(Complex.I+u)‖ ≤ 18*(11/10) := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 18)
  have hEq : c3Fy (Complex.I+u) y = quarticDerivative 8 (-1) (-18*(Complex.I+u))
      (-((Complex.I+u)^3+2*(Complex.I+u)+3)) y := by
    unfold c3Fy quarticDerivative; ring
  rw [hEq]
  have h := quarticDerivative_norm_le 8 (-1) (-18*(Complex.I+u))
    (-((Complex.I+u)^3+2*(Complex.I+u)+3)) y (by norm_num) hy
  norm_num only [norm_neg, Complex.norm_ofNat, norm_one] at h
  nlinarith

/-- Bounds on the center-disc Taylor coefficients are derived from the actual
root interval and the parameter radius. -/
theorem center_coefficient_bounds {a : ℝ} {x : ℂ}
    (ha : 21/25 ≤ a) (hb : a ≤ 43/50) (hx : ‖x‖ ≤ 9/200) :
    ‖(32*(a:ℂ)-1)‖ ≤ 27 ∧
    ‖48*(a:ℂ)^2-3*a-18*x‖ ≤ 33+18*(9/200) ∧
    ‖-36*x*a-x^3-2*x‖ ≤ 36*(9/200)*(43/50)+(9/200)^3+2*(9/200) ∧
    ‖-18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4-2*x^2‖ ≤
      18*(9/200)*(43/50)^2+((9/200)^3+2*(9/200))*(43/50)+(9/200)^4+2*(9/200)^2 := by
  obtain ⟨_, h2pos, h2, h3pos, h3⟩ := central_coefficients ha hb
  have hap : 0 ≤ a := by linarith
  have han : ‖(a:ℂ)‖ = a := by simp [Complex.norm_real, abs_of_nonneg hap]
  have hn3 : ‖(32*(a:ℂ)-1)‖ ≤ 27 := by
    have he : (32*(a:ℂ)-1) = ((32*a-1:ℝ):ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3pos]
    exact h3
  have hn2 : ‖48*(a:ℂ)^2-3*a‖ ≤ 33 := by
    have he : (48*(a:ℂ)^2-3*a) = ((48*a^2-3*a:ℝ):ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2pos]
    exact h2
  have hc : ‖48*(a:ℂ)^2-3*a-18*x‖ ≤ 33+18*(9/200) := by
    calc _ ≤ ‖48*(a:ℂ)^2-3*a‖+‖18*x‖ := norm_sub_le _ _
         _ ≤ _ := by simp only [norm_mul, Complex.norm_ofNat]; gcongr
  have hd : ‖-36*x*a-x^3-2*x‖ ≤ 36*(9/200)*(43/50)+(9/200)^3+2*(9/200) := by
    calc _ ≤ ‖-36*x*a-x^3‖+‖2*x‖ := norm_sub_le _ _
         _ ≤ (‖-36*x*a‖+‖x^3‖)+‖2*x‖ := by gcongr; exact norm_sub_le _ _
         _ ≤ _ := by simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, han]; gcongr
  have he : ‖-18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4-2*x^2‖ ≤
      18*(9/200)*(43/50)^2+((9/200)^3+2*(9/200))*(43/50)+(9/200)^4+2*(9/200)^2 := by
    have hx3 : ‖x^3+2*x‖ ≤ (9/200)^3+2*(9/200) := by
      calc _ ≤ ‖x^3‖+‖2*x‖ := norm_add_le _ _
           _ ≤ _ := by simp only [norm_mul, norm_pow, Complex.norm_ofNat]; gcongr
    calc _ ≤ ‖-18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4‖+‖2*x^2‖ := norm_sub_le _ _
         _ ≤ (‖-18*x*(a:ℂ)^2-(x^3+2*x)*a‖+‖x^4‖)+‖2*x^2‖ := by
           gcongr; exact norm_sub_le _ _
         _ ≤ ((‖-18*x*(a:ℂ)^2‖+‖(x^3+2*x)*a‖)+‖x^4‖)+‖2*x^2‖ := by
           gcongr; exact norm_sub_le _ _
         _ ≤ _ := by simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, han]; gcongr
  exact ⟨hn3, hc, hd, he⟩

/-- The center branch root is constructed uniformly on the closed x-disc. -/
theorem c3_center_root {a : ℝ} {x : ℂ}
    (ha : 21/25 ≤ a) (hb : a ≤ 43/50) (hroot : centralPolynomial a = 0)
    (hx : ‖x‖ ≤ 9/200) :
    ∃! y : ℂ, ‖y-(a:ℂ)‖ ≤ 2/25 ∧ c3Equation x y = 0 := by
  obtain ⟨hgp, _, _, _, _⟩ := central_coefficients ha hb
  obtain ⟨hb3, hb2, hb1, hb0⟩ := center_coefficient_bounds ha hb hx
  have hgpPos : 0 < centralDerivative a := by linarith
  have hm : (centralDerivative a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hgpPos
  have hmn : ‖(centralDerivative a : ℂ)‖ = centralDerivative a := by
    simp [Complex.norm_real, abs_of_pos hgpPos]
  have hmap : ‖(8:ℂ)‖*((2:ℝ)/25)^4+‖32*(a:ℂ)-1‖*(2/25)^3+
      ‖48*(a:ℂ)^2-3*a-18*x‖*(2/25)^2+‖-36*x*a-x^3-2*x‖*(2/25)+
      ‖-18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4-2*x^2‖ ≤
      (2/25)*‖(centralDerivative a : ℂ)‖ := by
    norm_num only [Complex.norm_ofNat]
    rw [hmn]
    nlinarith
  have hder : 4*‖(8:ℂ)‖*((2:ℝ)/25)^3+3*‖32*(a:ℂ)-1‖*(2/25)^2+
      2*‖48*(a:ℂ)^2-3*a-18*x‖*(2/25)+‖-36*x*a-x^3-2*x‖ ≤
      (3/5)*‖(centralDerivative a : ℂ)‖ := by
    norm_num only [Complex.norm_ofNat]
    rw [hmn]
    nlinarith
  obtain ⟨z, hz, huniq⟩ := quartic_contraction_root 8 (32*(a:ℂ)-1)
    (48*(a:ℂ)^2-3*a-18*x) (-36*x*a-x^3-2*x)
    (-18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4-2*x^2) (centralDerivative a)
    (by norm_num) hm (3/5 : NNReal) (by norm_num) hmap hder
  have he (z : ℂ) : quarticEval 8 (32*(a:ℂ)-1) (48*(a:ℂ)^2-3*a-18*x)
      (-36*x*a-x^3-2*x) (-18*x*(a:ℂ)^2-(x^3+2*x)*a-x^4-2*x^2) z +
      (centralDerivative a)*z = c3Equation x ((a:ℂ)+z) := by
    rw [c3_taylor_center hroot]
    unfold quarticEval
    ring
  refine ⟨(a:ℂ)+z, ⟨by simpa using hz.1, ?_⟩, ?_⟩
  · rw [← he]; exact hz.2
  · intro y hy
    have hyEq : y = (a:ℂ)+(y-(a:ℂ)) := by ring
    have hzy : y-(a:ℂ) = z := huniq (y-(a:ℂ)) ⟨hy.1, by rw [he, ← hyEq]; exact hy.2⟩
    rw [hyEq, hzy]

/-- The actual y-derivative is uniformly bounded on the center branch disc. -/
theorem c3_center_Fy_bound {a : ℝ} {x y : ℂ}
    (ha : 21/25 ≤ a) (hb : a ≤ 43/50) (hx : ‖x‖ ≤ 9/200)
    (hy : ‖y-(a:ℂ)‖ ≤ 2/25) : ‖c3Fy x y‖ < 34 := by
  have hap : 0 ≤ a := by linarith
  have han : ‖(a:ℂ)‖ = a := by simp [Complex.norm_real, abs_of_nonneg hap]
  have hyn : ‖y‖ ≤ 47/50 := by
    have h := norm_le_insert (a:ℂ) y
    rw [han] at h
    have hrev := norm_sub_rev (a:ℂ) y
    rw [hrev] at h
    linarith
  have hA : ‖x^3+2*x+3‖ ≤ (9/200)^3+2*(9/200)+3 := by
    calc _ ≤ ‖x^3+2*x‖+‖(3:ℂ)‖ := norm_add_le _ _
         _ ≤ (‖x^3‖+‖2*x‖)+‖(3:ℂ)‖ := by gcongr; exact norm_add_le _ _
         _ ≤ _ := by simp only [norm_mul, norm_pow, Complex.norm_ofNat]; gcongr
  have hc : ‖-18*x‖ ≤ 18*(9/200) := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 18)
  have he : c3Fy x y = quarticDerivative 8 (-1) (-18*x) (-(x^3+2*x+3)) y := by
    unfold c3Fy quarticDerivative; ring
  rw [he]
  have h := quarticDerivative_norm_le 8 (-1) (-18*x) (-(x^3+2*x+3)) y (by norm_num) hyn
  norm_num only [norm_neg, Complex.norm_ofNat, norm_one] at h
  nlinarith

/-- The derivative cannot vanish on the i-disc, independently of any assumed
analytic branch or root equation. -/
theorem c3_plus_Fy_ne {u y : ℂ} (hu : ‖u‖ ≤ 1/10) (hy : ‖y‖ ≤ 3/100) :
    c3Fy (Complex.I+u) y ≠ 0 := by
  obtain ⟨hx, hd, _⟩ := plus_coefficient_bounds hu
  have hc : ‖-18*(Complex.I+u)‖ ≤ 18*(11/10) := by
    simpa [norm_mul] using mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 18)
  have he : c3Fy (Complex.I+u) y+(3+Complex.I) =
      quarticDerivative 8 (-1) (-18*(Complex.I+u)) (-linearError u) y := by
    unfold c3Fy quarticDerivative linearError
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_three]
    ring
  have hbound := quarticDerivative_norm_le 8 (-1) (-18*(Complex.I+u)) (-linearError u)
    y (by norm_num) hy
  norm_num only [norm_neg, Complex.norm_ofNat, norm_one] at hbound
  intro hzero
  rw [← he, hzero, zero_add] at hbound
  have hm : 3 ≤ ‖(3:ℂ)+Complex.I‖ := by
    simpa using Complex.re_le_norm ((3:ℂ)+Complex.I)
  nlinarith

@[simp] theorem c3Equation_star (x y : ℂ) :
    c3Equation (star x) (star y) = star (c3Equation x y) := by
  simp [c3Equation]

@[simp] theorem c3Fy_star (x y : ℂ) :
    c3Fy (star x) (star y) = star (c3Fy x y) := by
  simp [c3Fy]

/-- The conjugate disc has its own unique root on the same actual curve. -/
theorem c3_minus_root {x : ℂ} (hx : ‖x+Complex.I‖ ≤ 1/10) :
    ∃! y : ℂ, ‖y‖ ≤ 3/100 ∧ c3Equation x y = 0 := by
  have he : Complex.I+(star x-Complex.I) = star x := by ring
  have hu : ‖star x-Complex.I‖ ≤ 1/10 := by
    have he : star x-Complex.I = star (x+Complex.I) := by simp [sub_eq_add_neg]
    rw [he, norm_star]
    exact hx
  obtain ⟨y, hy, huniq⟩ := c3_plus_root hu
  rw [he] at hy huniq
  refine ⟨star y, ⟨by simpa using hy.1, ?_⟩, ?_⟩
  · have h := (c3Equation_star (star x) y).trans (congrArg star hy.2)
    simpa only [star_star, star_zero] using h
  · intro z hz
    have hz' : ‖star z‖ ≤ 3/100 ∧ c3Equation (star x) (star z) = 0 := by
      exact ⟨by simpa using hz.1, by rw [c3Equation_star, hz.2, star_zero]⟩
    have h := congrArg star (huniq (star z) hz')
    simpa using h

theorem c3_minus_Fy_bound {x y : ℂ} (hx : ‖x+Complex.I‖ ≤ 1/10)
    (hy : ‖y‖ ≤ 3/100) : ‖c3Fy x y‖ < 5 := by
  have hu : ‖star x-Complex.I‖ ≤ 1/10 := by
    have he : star x-Complex.I = star (x+Complex.I) := by simp [sub_eq_add_neg]
    rw [he, norm_star]
    exact hx
  have h := c3_plus_Fy_bound hu (by simpa using hy : ‖star y‖ ≤ 3/100)
  have he : Complex.I+(star x-Complex.I) = star x := by ring
  rw [he, c3Fy_star, norm_star] at h
  exact h

theorem c3_minus_Fy_ne {x y : ℂ} (hx : ‖x+Complex.I‖ ≤ 1/10)
    (hy : ‖y‖ ≤ 3/100) : c3Fy x y ≠ 0 := by
  have hu : ‖star x-Complex.I‖ ≤ 1/10 := by
    have he : star x-Complex.I = star (x+Complex.I) := by simp [sub_eq_add_neg]
    rw [he, norm_star]
    exact hx
  have h := c3_plus_Fy_ne hu (by simpa using hy : ‖star y‖ ≤ 3/100)
  have he : Complex.I+(star x-Complex.I) = star x := by ring
  rw [he, c3Fy_star] at h
  intro hz
  exact h (by rw [hz, star_zero])

/-- No critical point of the x-projection occurs anywhere in the center disc. -/
theorem c3_center_Fy_ne {a : ℝ} {x y : ℂ}
    (ha : 21/25 ≤ a) (hb : a ≤ 43/50) (hx : ‖x‖ ≤ 9/200)
    (hy : ‖y-(a:ℂ)‖ ≤ 2/25) : c3Fy x y ≠ 0 := by
  obtain ⟨hgp, _, _, _, _⟩ := central_coefficients ha hb
  obtain ⟨hb3, hb2, hb1, _⟩ := center_coefficient_bounds ha hb hx
  have he : c3Fy x y-(centralDerivative a : ℂ) =
      quarticDerivative 8 (32*(a:ℂ)-1) (48*(a:ℂ)^2-3*a-18*x)
        (-36*x*a-x^3-2*x) (y-(a:ℂ)) := by
    unfold c3Fy centralDerivative quarticDerivative
    push_cast
    ring
  have hbound := quarticDerivative_norm_le 8 (32*(a:ℂ)-1)
    (48*(a:ℂ)^2-3*a-18*x) (-36*x*a-x^3-2*x) (y-(a:ℂ)) (by norm_num) hy
  norm_num only [Complex.norm_ofNat] at hbound
  intro hzero
  rw [← he, hzero, zero_sub, norm_neg] at hbound
  have hp : 0 < centralDerivative a := by linarith
  have hn : ‖(centralDerivative a:ℂ)‖ = centralDerivative a := by
    simp [Complex.norm_real, abs_of_pos hp]
  rw [hn] at hbound
  nlinarith

end ArithCoh.Parshin.HodgePatch
