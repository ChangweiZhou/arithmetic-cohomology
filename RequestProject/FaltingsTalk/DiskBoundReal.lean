import Mathlib

/-! # Faltings talk §3, M4: the real-variable core of the embedded-disk bound

The potential-theoretic step (`DiskGreenRotationBound`) and the Bergman step
(`DiskBergmanBound`) of `EmbeddedDiskBound.lean` give, for every radius `0 < r < 1`,
  `log ‖dz‖(x) ≥ log r + (1/g) log (1 − r²)`.
This file does the optimization in `r`, and the comparison with the talk's constant:

* `diskBoundConst g = ½ log (g/(g+2)) + (1/g) log (2/(g+2))`;
* `le_diskBoundConst`: `log r + (1/g) log(1−r²) ≤ diskBoundConst g` for every `0 < r < 1`
  (so `diskBoundConst g` is the best constant this route gives);
* `diskBoundConst_eq`: it is attained at `r² = g/(g+2)`;
* `talk_lt_diskBoundConst`: `−2(1 + log g)/g < diskBoundConst g` for every real `g ≥ 1`;
* `hasSum_diskModes`: `Σ_{n ≥ 0} r^{2n+2}/(2(n+1)) = −½ log(1 − r²)` (the Fourier-mode sum
  behind the Bergman step: mode `zⁿ` contributes `r^{2n+2}/(2(n+1))`);
* `integral_diskBergmanKernel`: `∫₀ʳ s log(r/s) (1−s²)⁻² ds = −¼ log(1−r²)`, i.e. integrating
  the disk Bergman kernel `1/(π(1−|z|²)²)` against `log(r/|z|)` over `|z| < r` gives
  `−½ log(1−r²)`, exactly the right side of `DiskBergmanBound` times `g`.
-/

noncomputable section
set_option autoImplicit false

namespace ArithCoh.FaltingsTalk

open Real

/-- The constant of the embedded-disk bound obtained here (repo conventions). -/
def diskBoundConst (g : ℝ) : ℝ := (1 / 2) * log (g / (g + 2)) + (1 / g) * log (2 / (g + 2))

/-- The optimization: for `g > 0` and `0 < r < 1`, `log r + (1/g) log(1 − r²) ≤ diskBoundConst g`. -/
theorem le_diskBoundConst {g r : ℝ} (hg : 0 < g) (hr0 : 0 < r) (hr1 : r < 1) :
    log r + (1 / g) * log (1 - r ^ 2) ≤ diskBoundConst g := by
  have hg2 : 0 < g + 2 := by linarith
  set t0 := g / (g + 2) with ht0
  have ht0p : 0 < t0 := div_pos hg hg2
  have h1t0 : 1 - t0 = 2 / (g + 2) := by rw [ht0]; field_simp; ring
  have h1t0p : 0 < 1 - t0 := by rw [h1t0]; positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2' : 0 < 1 - r ^ 2 := by nlinarith
  have hlogr : log r = (1 / 2) * log (r ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  have ha : log (r ^ 2 / t0) ≤ r ^ 2 / t0 - 1 := Real.log_le_sub_one_of_pos (div_pos hr2 ht0p)
  have hb : log ((1 - r ^ 2) / (1 - t0)) ≤ (1 - r ^ 2) / (1 - t0) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr2' h1t0p)
  rw [Real.log_div hr2.ne' ht0p.ne'] at ha
  rw [Real.log_div hr2'.ne' h1t0p.ne'] at hb
  unfold diskBoundConst
  rw [← h1t0, hlogr]
  have hkey : (1 / 2) * (r ^ 2 / t0 - 1) + (1 / g) * ((1 - r ^ 2) / (1 - t0) - 1) = 0 := by
    rw [h1t0, ht0]; field_simp; ring
  have hg' : 0 < 1 / g := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb hg'.le]

/-- The optimum is attained at `r = √(g/(g+2))`. -/
theorem diskBoundConst_eq {g : ℝ} (hg : 0 < g) :
    log (Real.sqrt (g / (g + 2))) + (1 / g) * log (1 - Real.sqrt (g / (g + 2)) ^ 2) =
      diskBoundConst g := by
  have hg2 : 0 < g + 2 := by linarith
  have hsq : Real.sqrt (g / (g + 2)) ^ 2 = g / (g + 2) := Real.sq_sqrt (div_pos hg hg2).le
  have h1 : 1 - g / (g + 2) = 2 / (g + 2) := by field_simp; ring
  rw [hsq, h1, Real.log_sqrt (div_pos hg hg2).le, diskBoundConst]
  ring

theorem sqrt_ratio_mem {g : ℝ} (hg : 0 < g) :
    0 < Real.sqrt (g / (g + 2)) ∧ Real.sqrt (g / (g + 2)) < 1 := by
  have hg2 : 0 < g + 2 := by linarith
  refine ⟨Real.sqrt_pos.mpr (div_pos hg hg2), ?_⟩
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hg2]
  linarith

/-- **The talk's constant is weaker**: for `g ≥ 1`, `−2(1 + log g)/g < diskBoundConst g`. -/
theorem talk_lt_diskBoundConst {g : ℝ} (hg : 1 ≤ g) :
    -2 * (1 + log g) / g < diskBoundConst g := by
  have hg0 : 0 < g := by linarith
  have hg2 : 0 < g + 2 := by linarith
  -- (g/2) log(g/(g+2)) ≥ -1
  have hA : -1 ≤ (g / 2) * log (g / (g + 2)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hg2 hg0)
    have he : log (g / (g + 2)) = -log ((g + 2) / g) := by
      rw [← Real.log_inv, inv_div]
    rw [he]
    have : (g + 2) / g - 1 = 2 / g := by field_simp; ring
    rw [this] at h
    have : (g / 2) * (2 / g) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ g / 2)]
  -- log((g+2)/2) < 1 + 2 log g
  have hB : log ((g + 2) / 2) < 1 + 2 * log g := by
    have hlt : (g + 2) / 2 < Real.exp 1 * g ^ 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ g ^ 2 by nlinarith) (Real.exp_pos 1).le]
    have h := Real.log_lt_log (by positivity) hlt
    rwa [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow] at h
  have hC : log (2 / (g + 2)) = -log ((g + 2) / 2) := by rw [← Real.log_inv, inv_div]
  unfold diskBoundConst
  rw [hC, div_lt_iff₀ hg0]
  have : ((1 / 2) * log (g / (g + 2)) + 1 / g * -log ((g + 2) / 2)) * g =
      (g / 2) * log (g / (g + 2)) - log ((g + 2) / 2) := by field_simp; ring
  rw [this]
  linarith

/-- The Fourier-mode sum of the Bergman step. -/
theorem hasSum_diskModes {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => r ^ (2 * n + 2) / (2 * (n + 1))) (-(1 / 2) * log (1 - r ^ 2)) := by
  have hx : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left (1 / 2)
  convert h using 1
  · funext n
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring]
    field_simp
  · ring

/-- Antiderivative of the Bergman radial integrand (written to be continuous at `0`). -/
def bergmanRadialPrimitive (r s : ℝ) : ℝ :=
  (s ^ 2 * log r - s * (s * log s)) / (2 * (1 - s ^ 2)) - (1 / 4) * log (1 - s ^ 2)

theorem bergmanRadial_integrand_eq {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    s * log (r / s) / (1 - s ^ 2) ^ 2 = (s * log r - s * log s) / (1 - s ^ 2) ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [Real.log_div hr hs]; ring

/-- **The disk Bergman kernel integral**: `∫₀ʳ s log(r/s)/(1−s²)² ds = −¼ log(1 − r²)`. -/
theorem integral_diskBergmanKernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in (0 : ℝ)..r, s * log (r / s) / (1 - s ^ 2) ^ 2 = -(1 / 4) * log (1 - r ^ 2) := by
  have hden : ∀ s ∈ Set.Icc (0 : ℝ) r, 1 - s ^ 2 ≠ 0 := by
    intro s hs; nlinarith [hs.1, hs.2]
  simp_rw [bergmanRadial_integrand_eq hr0.ne']
  have hcF : ContinuousOn (bergmanRadialPrimitive r) (Set.Icc 0 r) := by
    unfold bergmanRadialPrimitive
    apply ContinuousOn.sub
    · refine ContinuousOn.div (Continuous.continuousOn ?_) (by fun_prop) ?_
      · exact ((continuous_pow 2).mul continuous_const).sub
          (continuous_id.mul Real.continuous_mul_log)
      · intro s hs; exact mul_ne_zero two_ne_zero (hden s hs)
    · exact continuousOn_const.mul (ContinuousOn.log (by fun_prop) hden)
  have hcf : ContinuousOn (fun s : ℝ => (s * log r - s * log s) / (1 - s ^ 2) ^ 2) (Set.Icc 0 r) := by
    apply ContinuousOn.div
    · exact (Continuous.continuousOn
        ((continuous_id.mul continuous_const).sub Real.continuous_mul_log))
    · fun_prop
    · intro s hs; exact pow_ne_zero 2 (hden s hs)
  have hd : ∀ s ∈ Set.Ioo (0 : ℝ) r, HasDerivAt (bergmanRadialPrimitive r)
      ((s * log r - s * log s) / (1 - s ^ 2) ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h1 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hN : HasDerivAt (fun s : ℝ => s ^ 2 * log r - s * (s * log s))
        (2 * s * log r - (1 * (s * log s) + s * (1 * log s + s * s⁻¹))) s := by
      have := (((hasDerivAt_pow 2 s).mul_const (log r)).sub
        ((hasDerivAt_id s).mul ((hasDerivAt_id s).mul (Real.hasDerivAt_log hs0))))
      convert this using 1
      simp
    have hD : HasDerivAt (fun s : ℝ => 2 * (1 - s ^ 2)) (2 * (0 - 2 * s)) s := by
      have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).const_mul 2
      convert this using 2; simp
    have hL : HasDerivAt (fun s : ℝ => (1 / 4) * log (1 - s ^ 2))
        ((1 / 4) * ((0 - 2 * s) / (1 - s ^ 2))) s := by
      have := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).log h1).const_mul (1 / 4)
      convert this using 3; simp
    have := (hN.div hD (mul_ne_zero two_ne_zero h1)).sub hL
    unfold bergmanRadialPrimitive
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0.le hcF hd
    (hcf.intervalIntegrable_of_Icc hr0.le)]
  unfold bergmanRadialPrimitive
  have : r ^ 2 * log r - r * (r * log r) = 0 := by ring
  rw [this]
  simp

end ArithCoh.FaltingsTalk
