module

public import RequestProject.Jorgenson.Gluing.CollarDtNFourier

/-!
# The collar annulus minimizer: attainment of the mode Dirichlet principle (B4b/B6)

For boundary mode values `xₙ` (at `s = 0`) and `yₙ` (at `s = L`) with
`Σₙ (1 + |n|)(|xₙ| + |yₙ|) < ∞`, the explicit section

  `G(s, θ) = Σₙ Uₙ(s) e^{i(n+τ)θ}`,   `Uₙ = ` the solution of `u'' = κₙ² u`, `u(0) = xₙ`, `u(L) = yₙ`,

(`κₙ = collarKappa (n+τ) μ`; `Uₙ = (sinh κₙ(L−s) xₙ + sinh κₙ s yₙ) / sinh κₙL` on `[0, L]`,
`modeSol`, continued `C¹` and bounded outside `[0, L]` by `extProfile`) is in the regularity
class `CylinderC1 τ (-1) (L+1)` (`cylinderC1_annulusMinimizer`), has mode values `Uₙ`
(`cylMode_annulusMinimizer`, hence boundary modes `xₙ`, `yₙ`), and attains:

  `(2π)⁻¹ · cylEnergy μ L G = modeQuad τ μ L x y`   (`cylEnergy_annulusMinimizer`).

With the lower bound `modeQuad_le_cylEnergy` (`CollarDtNFourier`) this is the **mode Dirichlet
principle on the cylinder** (`cylinder_dirichlet_principle`, an `IsLeast`), and for trace data
`φ ∈ TwoCircleTraceSpace` with summable weighted mode values,
`annulusModeQuad_isLeast`.

Ingredients: `fourierCoeffOn_exp_int` (coefficients of characters), `fourierCoeffOn_tsum`
(coefficients of uniformly convergent series), `cylMode_series`, the complex mode-energy identity
`modeEnergy_eq_quad` (from `spin_mode_energy_eq_block`), and the `C¹` gluing `hasDerivAt_piecewise3`.
-/

@[expose] public noncomputable section

open scoped Real Topology Interval
open Set MeasureTheory Filter intervalIntegral
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Fourier coefficients of characters and of uniformly convergent series -/

theorem fchar_mul_exp (n m : ℤ) (θ : ℝ) :
    fchar n θ * Complex.exp ((m : ℂ) * θ * Complex.I) =
      Complex.exp (((m - n : ℤ) : ℂ) * Complex.I * θ) := by
  rw [fchar_eq, ← Complex.exp_add]
  congr 1
  have h2 : ((π - -π : ℝ) : ℂ) = 2 * π := by push_cast; ring
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [h2]
  push_cast
  field_simp
  ring

theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in -π..π, Complex.exp ((k : ℂ) * Complex.I * θ) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast; ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((k : ℂ) * Complex.I * (π : ℝ)) =
        Complex.exp ((k : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨k, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

/-- **Fourier coefficients of a character**: `ĉₙ(e^{imθ}) = δₘₙ`. -/
theorem fourierCoeffOn_exp_int (m n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ : ℝ => Complex.exp ((m : ℂ) * θ * Complex.I)) n =
      if m = n then 1 else 0 := by
  rw [fourierCoeffOn_eq]
  simp_rw [smul_eq_mul, fchar_mul_exp, integral_exp_int_mul_I, sub_eq_zero]
  split_ifs
  · rw [Complex.real_smul]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    push_cast
    field_simp
    ring
  · simp

/-- **Fourier coefficients of a uniformly convergent series** are the sums of the coefficients. -/
theorem fourierCoeffOn_tsum {f : ℤ → ℝ → ℂ} (hf : ∀ m, Continuous (f m)) {u : ℤ → ℝ}
    (hu : Summable u) (hb : ∀ m θ, ‖f m θ‖ ≤ u m) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => ∑' m, f m θ) n =
      ∑' m, fourierCoeffOn neg_pi_lt_pi (f m) n := by
  simp_rw [fourierCoeffOn_eq]
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := fun m θ => fchar n θ • f m θ)
    (f := fun θ => fchar n θ • ∑' m, f m θ) (fun m _ => u m)
    (fun m => ((continuous_fchar n).smul (hf m)).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun θ _ => by rw [norm_smul, norm_fchar, one_mul]; exact hb m θ)
    (Eventually.of_forall fun _ _ => hu) intervalIntegral.intervalIntegrable_const
    (Eventually.of_forall fun θ _ =>
      ((Summable.of_norm_bounded hu fun m => hb m θ).hasSum).const_smul (fchar n θ))
  exact ((H.const_smul (1 / (π - -π) : ℝ)).tsum_eq).symm

/-! ### Series in twisted characters -/

/-- The twisted character `e^{i(m+τ)θ}`. -/
def twChar (τ : ℝ) (m : ℤ) (θ : ℝ) : ℂ := Complex.exp ((((m : ℝ) + τ : ℝ) : ℂ) * θ * Complex.I)

theorem norm_twChar (τ : ℝ) (m : ℤ) (θ : ℝ) : ‖twChar τ m θ‖ = 1 := by
  rw [twChar, show ((((m : ℝ) + τ : ℝ) : ℂ) * θ * Complex.I) = ((((m : ℝ) + τ) * θ : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem continuous_twChar (τ : ℝ) (m : ℤ) : Continuous (twChar τ m) := by
  unfold twChar; fun_prop

theorem hasDerivAt_twChar (τ : ℝ) (m : ℤ) (θ : ℝ) :
    HasDerivAt (twChar τ m) ((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I * twChar τ m θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (((m : ℝ) + τ : ℝ) : ℂ) * θ * Complex.I)
      ((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) θ := by
    have := ((hasDerivAt_id θ).ofReal_comp.const_mul ((((m : ℝ) + τ : ℝ) : ℂ))).mul_const
      Complex.I
    simpa using this
  convert h1.cexp using 1
  rw [twChar]; ring

theorem untwist_mul_twChar (τ : ℝ) (m : ℤ) (θ : ℝ) :
    untwist τ θ * twChar τ m θ = Complex.exp ((m : ℂ) * θ * Complex.I) := by
  rw [untwist, twChar, ← Complex.exp_add]; congr 1; push_cast; ring

theorem twChar_pi (τ : ℝ) (m : ℤ) : twChar τ m π = twistPhase τ * twChar τ m (-π) := by
  rw [twChar, twChar, twistPhase, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by push_cast; ring⟩

/-- `Σₘ e^{i(m+τ)θ} Vₘ(s)`. -/
def seriesFn (τ : ℝ) (V : ℤ → ℝ → ℂ) (s θ : ℝ) : ℂ := ∑' m, twChar τ m θ * V m s

/-- **The modes of a twisted series are its coefficients.** -/
theorem cylMode_series (τ : ℝ) (V : ℤ → ℝ → ℂ) {s : ℝ} {u : ℤ → ℝ} (hu : Summable u)
    (hb : ∀ m, ‖V m s‖ ≤ u m) (n : ℤ) :
    cylMode τ (seriesFn τ V) n s = V n s := by
  have e : (fun θ => untwist τ θ * seriesFn τ V s θ) =
      fun θ : ℝ => ∑' m : ℤ, Complex.exp ((m : ℂ) * θ * Complex.I) * V m s := by
    funext θ
    rw [seriesFn, ← tsum_mul_left]
    congr 1; funext m
    rw [← mul_assoc, untwist_mul_twChar]
  rw [cylMode, e, fourierCoeffOn_tsum (u := u)
    (f := fun (m : ℤ) (θ : ℝ) => Complex.exp ((m : ℂ) * θ * Complex.I) * V m s)
    (fun m : ℤ => (by fun_prop : Continuous fun θ : ℝ => Complex.exp ((m : ℂ) * θ * Complex.I)).mul
      continuous_const) hu (fun (m : ℤ) θ => by
        rw [norm_mul, show ((m : ℂ) * θ * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hb m)]
  simp_rw [mul_comm _ (V _ s), fourierCoeffOn_const_mul' _ (V _ s), fourierCoeffOn_exp_int,
    mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq]

/-! ### The mode solution -/

/-- The solution of `u'' = κ² u` on `[0, L]` with `u(0) = x`, `u(L) = y`. -/
def modeSol (κ L : ℝ) (x y : ℂ) (s : ℝ) : ℂ :=
  ((Real.sinh (κ * (L - s)) : ℂ) * x + (Real.sinh (κ * s) : ℂ) * y) / (Real.sinh (κ * L) : ℂ)

/-- Its derivative. -/
def modeSolD (κ L : ℝ) (x y : ℂ) (s : ℝ) : ℂ :=
  (κ : ℂ) * ((-(Real.cosh (κ * (L - s)) : ℂ)) * x + (Real.cosh (κ * s) : ℂ) * y) /
    (Real.sinh (κ * L) : ℂ)

section ModeSol

variable {κ L : ℝ} (x y : ℂ)

theorem hasDerivAt_sinh_lin (κ c d s : ℝ) :
    HasDerivAt (fun s => Real.sinh (κ * (c + d * s))) (Real.cosh (κ * (c + d * s)) * (κ * d)) s := by
  have h : HasDerivAt (fun s : ℝ => κ * (c + d * s)) (κ * d) s := by
    simpa using (((hasDerivAt_id s).const_mul d).const_add c).const_mul κ
  exact (Real.hasDerivAt_sinh _).comp s h

theorem hasDerivAt_cosh_lin (κ c d s : ℝ) :
    HasDerivAt (fun s => Real.cosh (κ * (c + d * s))) (Real.sinh (κ * (c + d * s)) * (κ * d)) s := by
  have h : HasDerivAt (fun s : ℝ => κ * (c + d * s)) (κ * d) s := by
    simpa using (((hasDerivAt_id s).const_mul d).const_add c).const_mul κ
  exact (Real.hasDerivAt_cosh _).comp s h

theorem hasDerivAt_modeSol (s : ℝ) : HasDerivAt (modeSol κ L x y) (modeSolD κ L x y s) s := by
  have h1 := (hasDerivAt_sinh_lin κ L (-1) s).ofReal_comp
  have h2 := (hasDerivAt_sinh_lin κ 0 1 s).ofReal_comp
  have h := ((h1.mul_const x).add (h2.mul_const y)).div_const (Real.sinh (κ * L) : ℂ)
  convert h using 1
  · funext t; simp only [modeSol, Pi.add_apply]; ring_nf
  · simp only [modeSolD]; push_cast; ring_nf

theorem hasDerivAt_modeSolD (s : ℝ) :
    HasDerivAt (modeSolD κ L x y) (((κ ^ 2 : ℝ) : ℂ) * modeSol κ L x y s) s := by
  have h1 := (hasDerivAt_cosh_lin κ L (-1) s).ofReal_comp
  have h2 := (hasDerivAt_cosh_lin κ 0 1 s).ofReal_comp
  have h := ((((h1.neg).mul_const x).add (h2.mul_const y)).const_mul (κ : ℂ)).div_const
    (Real.sinh (κ * L) : ℂ)
  convert h using 1
  · funext t; simp only [modeSolD, Pi.add_apply, Pi.neg_apply]; ring_nf
  · simp only [modeSol]; push_cast; ring_nf

theorem continuous_modeSolD : Continuous (modeSolD κ L x y) := by
  unfold modeSolD; fun_prop

variable (hκ : 0 < κ) (hL : 0 < L)
include hκ hL

theorem sinh_kL_pos : 0 < Real.sinh (κ * L) := Real.sinh_pos_iff.mpr (mul_pos hκ hL)

theorem modeSol_zero : modeSol κ L x y 0 = x := by
  have h := (sinh_kL_pos hκ hL).ne'
  have h' : (Real.sinh (κ * L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  simp only [modeSol, sub_zero, mul_zero, Real.sinh_zero, Complex.ofReal_zero, zero_mul, add_zero]
  field_simp

theorem modeSol_L : modeSol κ L x y L = y := by
  have h := (sinh_kL_pos hκ hL).ne'
  have h' : (Real.sinh (κ * L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  simp only [modeSol, sub_self, mul_zero, Real.sinh_zero, Complex.ofReal_zero, zero_mul, zero_add]
  field_simp

theorem norm_modeSol_le {s : ℝ} (hs : s ∈ Icc 0 L) : ‖modeSol κ L x y s‖ ≤ ‖x‖ + ‖y‖ := by
  have hS := sinh_kL_pos hκ hL
  have a0 : 0 ≤ Real.sinh (κ * (L - s)) := Real.sinh_nonneg_iff.mpr (by nlinarith [hs.2])
  have a1 : Real.sinh (κ * (L - s)) ≤ Real.sinh (κ * L) := Real.sinh_le_sinh.mpr (by nlinarith [hs.1])
  have b0 : 0 ≤ Real.sinh (κ * s) := Real.sinh_nonneg_iff.mpr (by nlinarith [hs.1])
  have b1 : Real.sinh (κ * s) ≤ Real.sinh (κ * L) := Real.sinh_le_sinh.mpr (by nlinarith [hs.2])
  rw [modeSol, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le, div_le_iff₀ hS]
  calc _ ≤ ‖(Real.sinh (κ * (L - s)) : ℂ) * x‖ + ‖(Real.sinh (κ * s) : ℂ) * y‖ := norm_add_le _ _
    _ = Real.sinh (κ * (L - s)) * ‖x‖ + Real.sinh (κ * s) * ‖y‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a0,
          Real.norm_of_nonneg b0]
    _ ≤ _ := by nlinarith [norm_nonneg x, norm_nonneg y]

/-- `κ coth(κL) ≤ κ + 1/L`. -/
theorem mul_cosh_div_sinh_le : κ * Real.cosh (κ * L) / Real.sinh (κ * L) ≤ κ + 1 / L := by
  have hS := sinh_kL_pos hκ hL
  have hc : Real.cosh (κ * L) = Real.sinh (κ * L) + Real.exp (-(κ * L)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have he : Real.exp (-(κ * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hs : κ * L ≤ Real.sinh (κ * L) := Real.self_le_sinh_iff.mpr (by positivity)
  rw [div_le_iff₀ hS, hc]
  have : κ * Real.exp (-(κ * L)) ≤ 1 / L * Real.sinh (κ * L) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL]
    nlinarith [Real.exp_pos (-(κ * L))]
  nlinarith

theorem norm_modeSolD_le {s : ℝ} (hs : s ∈ Icc 0 L) :
    ‖modeSolD κ L x y s‖ ≤ (κ + 1 / L) * (‖x‖ + ‖y‖) := by
  have hS := sinh_kL_pos hκ hL
  have a1 : Real.cosh (κ * (L - s)) ≤ Real.cosh (κ * L) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (by nlinarith [hs.2]), abs_of_nonneg (by positivity)]; nlinarith [hs.1])
  have b1 : Real.cosh (κ * s) ≤ Real.cosh (κ * L) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (by nlinarith [hs.1]), abs_of_nonneg (by positivity)]; nlinarith [hs.2])
  have a0 := Real.cosh_pos (κ * (L - s))
  have b0 := Real.cosh_pos (κ * s)
  have key : ‖modeSolD κ L x y s‖ ≤ κ * Real.cosh (κ * L) / Real.sinh (κ * L) * (‖x‖ + ‖y‖) := by
    rw [modeSolD, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      Complex.norm_real, Real.norm_of_nonneg hS.le, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    calc _ ≤ ‖(-(Real.cosh (κ * (L - s)) : ℂ)) * x‖ + ‖(Real.cosh (κ * s) : ℂ) * y‖ :=
          norm_add_le _ _
      _ = Real.cosh (κ * (L - s)) * ‖x‖ + Real.cosh (κ * s) * ‖y‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg a0.le, Real.norm_of_nonneg b0.le]
      _ ≤ _ := by nlinarith [norm_nonneg x, norm_nonneg y]
  exact key.trans (mul_le_mul_of_nonneg_right (mul_cosh_div_sinh_le hκ hL) (by positivity))

end ModeSol

/-! ### `C¹` gluing of three pieces -/

theorem hasDerivAt_piecewise3 {L : ℝ} (hL : 0 < L) {f₁ f₂ f₃ f₁' f₂' f₃' : ℝ → ℂ}
    (h₁ : ∀ s ≤ 0, HasDerivAt f₁ (f₁' s) s) (h₂ : ∀ s ∈ Icc 0 L, HasDerivAt f₂ (f₂' s) s)
    (h₃ : ∀ s, L ≤ s → HasDerivAt f₃ (f₃' s) s)
    (e₀ : f₁ 0 = f₂ 0) (e₀' : f₁' 0 = f₂' 0) (eL : f₂ L = f₃ L) (eL' : f₂' L = f₃' L) (s : ℝ) :
    HasDerivAt (fun s => if s ≤ 0 then f₁ s else if s ≤ L then f₂ s else f₃ s)
      (if s ≤ 0 then f₁' s else if s ≤ L then f₂' s else f₃' s) s := by
  set P := fun s => if s ≤ 0 then f₁ s else if s ≤ L then f₂ s else f₃ s with hP
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [if_pos hs.le]
    refine (h₁ s hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    simp [hP, if_pos (le_of_lt (show t < 0 from ht))]
  · rw [if_pos le_rfl]
    have hl : HasDerivWithinAt P (f₁' 0) (Iic 0) 0 :=
      (h₁ 0 le_rfl).hasDerivWithinAt.congr (fun t ht => by simp [hP, if_pos (show t ≤ 0 from ht)])
        (by simp [hP])
    have hr : HasDerivWithinAt P (f₁' 0) (Ici 0) 0 := by
      rw [e₀']
      refine (h₂ 0 ⟨le_rfl, hL.le⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hP, e₀])
      filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hL)] with t ht
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht.1) with h | h
      · subst h; simp [hP, e₀]
      · simp [hP, if_neg (not_le.mpr h), if_pos (le_of_lt (show t < L from ht.2))]
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.mpr hs)]
    rcases lt_trichotomy s L with hsL | rfl | hsL
    · rw [if_pos hsL.le]
      refine (h₂ s ⟨hs.le, hsL.le⟩).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs hsL] with t ht
      simp [hP, if_neg (not_le.mpr ht.1), if_pos (le_of_lt (show t < L from ht.2))]
    · rw [if_pos le_rfl]
      have hl : HasDerivWithinAt P (f₂' s) (Iic s) s := by
        refine (h₂ s ⟨hs.le, le_rfl⟩).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by simp [hP, if_neg (not_le.mpr hs)])
        filter_upwards [inter_mem_nhdsWithin (Iic s) (Ioi_mem_nhds hs)] with t ht
        simp [hP, if_neg (not_le.mpr (show (0 : ℝ) < t from ht.2)), if_pos (show t ≤ s from ht.1)]
      have hr : HasDerivWithinAt P (f₂' s) (Ici s) s := by
        rw [eL']
        refine (h₃ s le_rfl).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by simp [hP, if_neg (not_le.mpr hs), eL])
        filter_upwards [inter_mem_nhdsWithin (Ici s) (Ioi_mem_nhds hs)] with t ht
        rcases eq_or_lt_of_le (show s ≤ t from ht.1) with h | h
        · subst h; simp [hP, if_neg (not_le.mpr hs), eL]
        · simp [hP, if_neg (not_le.mpr (show (0 : ℝ) < t from ht.2)), if_neg (not_le.mpr h)]
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · rw [if_neg (not_le.mpr hsL)]
      refine (h₃ s hsL.le).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hsL] with t ht
      simp [hP, if_neg (not_le.mpr (hL.trans (show L < t from ht))),
        if_neg (not_le.mpr (show L < t from ht))]

/-! ### The bounded `C¹` continuation of a profile off `[0, L]` -/

/-- Continue `g` from `[0, L]` by `g(0) + g'(0) (e^{κs} − 1)/κ` (left) and
`g(L) + g'(L) (1 − e^{−κ(s−L)})/κ` (right): `C¹`, and bounded with bounded derivative. -/
def extProfile (κ L : ℝ) (g g' : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s ≤ 0 then g 0 + g' 0 * (((Real.exp (κ * s) - 1) / κ : ℝ) : ℂ)
  else if s ≤ L then g s else g L + g' L * (((1 - Real.exp (-(κ * (s - L)))) / κ : ℝ) : ℂ)

def extProfileD (κ L : ℝ) (g' : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s ≤ 0 then g' 0 * (Real.exp (κ * s) : ℂ)
  else if s ≤ L then g' s else g' L * (Real.exp (-(κ * (s - L))) : ℂ)

section Ext

variable {κ L : ℝ} {g g' : ℝ → ℂ}

theorem extProfile_eqOn (_hL : 0 ≤ L) : EqOn (extProfile κ L g g') g (Icc 0 L) := by
  intro s hs
  unfold extProfile
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simp
  · rw [if_neg (not_le.mpr h), if_pos hs.2]

theorem extProfileD_eqOn (_hL : 0 ≤ L) : EqOn (extProfileD κ L g') g' (Icc 0 L) := by
  intro s hs
  unfold extProfileD
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simp
  · rw [if_neg (not_le.mpr h), if_pos hs.2]

theorem hasDerivAt_extProfile (hκ : 0 < κ) (hL : 0 < L)
    (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (s : ℝ) :
    HasDerivAt (extProfile κ L g g') (extProfileD κ L g' s) s := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have d1 : ∀ s, HasDerivAt (fun s => g 0 + g' 0 * (((Real.exp (κ * s) - 1) / κ : ℝ) : ℂ))
      (g' 0 * (Real.exp (κ * s) : ℂ)) s := by
    intro s
    have h : HasDerivAt (fun s : ℝ => (Real.exp (κ * s) - 1) / κ) (Real.exp (κ * s) * κ / κ) s := by
      have := ((Real.hasDerivAt_exp (κ * s)).comp s
        ((hasDerivAt_id s).const_mul κ)).sub_const 1
      simpa using this.div_const κ
    have h' := (h.ofReal_comp.const_mul (g' 0)).const_add (g 0)
    convert h' using 1
    rw [mul_div_cancel_right₀ _ hκ.ne']
  have d3 : ∀ s, HasDerivAt
      (fun s => g L + g' L * (((1 - Real.exp (-(κ * (s - L)))) / κ : ℝ) : ℂ))
      (g' L * (Real.exp (-(κ * (s - L))) : ℂ)) s := by
    intro s
    have hin : HasDerivAt (fun s : ℝ => -(κ * (s - L))) (-(κ * 1)) s :=
      (((hasDerivAt_id s).sub_const L).const_mul κ).neg
    have h : HasDerivAt (fun s : ℝ => (1 - Real.exp (-(κ * (s - L)))) / κ)
        (-(Real.exp (-(κ * (s - L))) * -(κ * 1)) / κ) s :=
      (((Real.hasDerivAt_exp _).comp s hin).const_sub 1).div_const κ
    have h' := (h.ofReal_comp.const_mul (g' L)).const_add (g L)
    convert h' using 1
    congr 1
    rw [mul_one, show -(Real.exp (-(κ * (s - L))) * -κ) / κ = Real.exp (-(κ * (s - L))) by
      field_simp]
  unfold extProfile extProfileD
  exact hasDerivAt_piecewise3 hL (fun s _ => d1 s) hg (fun s _ => d3 s) (by simp) (by simp)
    (by simp) (by simp) s

theorem continuous_extProfileD (hL : 0 ≤ L) (hg' : Continuous g') :
    Continuous (extProfileD κ L g') := by
  unfold extProfileD
  refine Continuous.if_le (by fun_prop) (Continuous.if_le hg' (by fun_prop) continuous_id
    continuous_const fun s hs => by simp [hs]) continuous_id continuous_const fun s hs => ?_
  subst hs; simp [hL]

theorem norm_extProfile_le (hκ : 0 < κ) {A B : ℝ} (hA : ∀ t ∈ Icc 0 L, ‖g t‖ ≤ A)
    (hB : ∀ t ∈ Icc 0 L, ‖g' t‖ ≤ B) (hL : 0 ≤ L) (s : ℝ) :
    ‖extProfile κ L g g' s‖ ≤ A + B / κ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hL⟩)
  unfold extProfile
  split_ifs with h1 h2
  · have e1 : |(Real.exp (κ * s) - 1) / κ| ≤ 1 / κ := by
      rw [abs_div, abs_of_pos hκ, div_le_div_iff_of_pos_right hκ, abs_le]
      have := Real.exp_pos (κ * s)
      have := Real.exp_le_one_iff.mpr (show κ * s ≤ 0 by nlinarith)
      constructor <;> linarith
    calc _ ≤ ‖g 0‖ + ‖g' 0‖ * |(Real.exp (κ * s) - 1) / κ| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ A + B * (1 / κ) := by
          gcongr
          · exact hA 0 ⟨le_rfl, hL⟩
          · exact hB 0 ⟨le_rfl, hL⟩
      _ = _ := by ring
  · have := hA s ⟨(not_le.mp h1).le, h2⟩
    have : 0 ≤ B / κ := by positivity
    linarith
  · have e1 : |(1 - Real.exp (-(κ * (s - L)))) / κ| ≤ 1 / κ := by
      rw [abs_div, abs_of_pos hκ, div_le_div_iff_of_pos_right hκ, abs_le]
      have := Real.exp_pos (-(κ * (s - L)))
      have := Real.exp_le_one_iff.mpr (show -(κ * (s - L)) ≤ 0 by nlinarith [not_le.mp h2])
      constructor <;> linarith
    calc _ ≤ ‖g L‖ + ‖g' L‖ * |(1 - Real.exp (-(κ * (s - L)))) / κ| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ A + B * (1 / κ) := by
          gcongr
          · exact hA L ⟨hL, le_rfl⟩
          · exact hB L ⟨hL, le_rfl⟩
      _ = _ := by ring

theorem norm_extProfileD_le (hκ : 0 < κ) {B : ℝ} (hB : ∀ t ∈ Icc 0 L, ‖g' t‖ ≤ B)
    (hL : 0 ≤ L) (s : ℝ) : ‖extProfileD κ L g' s‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hL⟩)
  unfold extProfileD
  split_ifs with h1 h2
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := Real.exp_le_one_iff.mpr (show κ * s ≤ 0 by nlinarith)
    have := hB 0 ⟨le_rfl, hL⟩
    nlinarith [norm_nonneg (g' 0), Real.exp_pos (κ * s)]
  · exact hB s ⟨(not_le.mp h1).le, h2⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := Real.exp_le_one_iff.mpr (show -(κ * (s - L)) ≤ 0 by nlinarith [not_le.mp h2])
    have := hB L ⟨hL, le_rfl⟩
    nlinarith [norm_nonneg (g' L), Real.exp_pos (-(κ * (s - L)))]

end Ext


/-! ### The complex mode-energy identity -/

/-- **Energy of a complex mode solution** = the block form of its boundary values. -/
theorem modeEnergy_eq_quad {L : ℝ} (hL : 0 < L) (ν : ℝ) {μ : ℝ} (hμ : 0 < μ) {u u' : ℝ → ℂ}
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (((collarKappa ν μ ^ 2 : ℝ) : ℂ) * u t) t) :
    modeEnergy ν μ L u u' = quad (spinAnnulusBlock ν μ L) (u 0).re (u L).re +
      quad (spinAnnulusBlock ν μ L) (u 0).im (u L).im := by
  have hre : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (u t).re) (u' t).re t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have him : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (u t).im) (u' t).im t := fun t ht =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have hre' : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (u' t).re)
      (collarKappa ν μ ^ 2 * (u t).re) t := fun t ht =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu' t ht)).congr_deriv (by
      rw [Complex.reCLM_apply, Complex.re_ofReal_mul])
  have him' : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (u' t).im)
      (collarKappa ν μ ^ 2 * (u t).im) t := fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu' t ht)).congr_deriv (by
      rw [Complex.imCLM_apply, Complex.im_ofReal_mul])
  have h1 := spin_mode_energy_eq_block hL ν hμ hre hre'
  have h2 := spin_mode_energy_eq_block hL ν hμ him him'
  have huc : ContinuousOn u (Icc 0 L) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hu'c : ContinuousOn u' (Icc 0 L) := fun t ht =>
    (hu' t ht).continuousAt.continuousWithinAt
  have greC := Complex.continuous_re.comp_continuousOn huc
  have gimC := Complex.continuous_im.comp_continuousOn huc
  have hrec := Complex.continuous_re.comp_continuousOn hu'c
  have himc := Complex.continuous_im.comp_continuousOn hu'c
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => hf.intervalIntegrable_of_Icc hL.le
  have hs1 : ∀ t, ‖u' t - (ν : ℂ) * u t‖ ^ 2 =
      ((u' t).re - ν * (u t).re) ^ 2 + ((u' t).im - ν * (u t).im) ^ 2 := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hs2 : ∀ t, ‖u t‖ ^ 2 = (u t).re ^ 2 + (u t).im ^ 2 := by
    intro t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  unfold modeEnergy
  simp_rw [hs1, hs2]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · linarith
  · exact ii (greC.pow 2)
  · exact ii (gimC.pow 2)
  · exact ii ((hrec.sub (continuousOn_const.mul greC)).pow 2)
  · exact ii ((himc.sub (continuousOn_const.mul gimC)).pow 2)

theorem modeEnergy_congr {ν μ L : ℝ} (hL : 0 ≤ L) {g₁ g₂ g₁' g₂' : ℝ → ℂ}
    (h : EqOn g₁ g₂ (Icc 0 L)) (h' : EqOn g₁' g₂' (Icc 0 L)) :
    modeEnergy ν μ L g₁ g₁' = modeEnergy ν μ L g₂ g₂' := by
  unfold modeEnergy
  have e1 : ∫ t in (0 : ℝ)..L, ‖g₁' t - (ν : ℂ) * g₁ t‖ ^ 2 =
      ∫ t in (0 : ℝ)..L, ‖g₂' t - (ν : ℂ) * g₂ t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hL] at ht; simp only [h ht, h' ht]
  have e2 : ∫ t in (0 : ℝ)..L, ‖g₁ t‖ ^ 2 = ∫ t in (0 : ℝ)..L, ‖g₂ t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hL] at ht; simp only [h ht]
  rw [e1, e2]

/-! ### Series calculus -/

section SeriesCalc

variable {τ : ℝ} {V V' : ℤ → ℝ → ℂ} {u u' : ℤ → ℝ}

theorem continuous_uncurry_seriesFn (hV : ∀ m, Continuous (V m)) (hu : Summable u)
    (hb : ∀ m s, ‖V m s‖ ≤ u m) : Continuous (Function.uncurry (seriesFn τ V)) := by
  show Continuous fun p : ℝ × ℝ => ∑' m, twChar τ m p.2 * V m p.1
  refine continuous_tsum (fun m => ((continuous_twChar τ m).comp continuous_snd).mul
    ((hV m).comp continuous_fst)) hu fun m p => ?_
  rw [norm_mul, norm_twChar, one_mul]; exact hb m p.1

theorem hasDerivAt_seriesFn_s (hV : ∀ m s, HasDerivAt (V m) (V' m s) s) (hu : Summable u)
    (hb : ∀ m s, ‖V m s‖ ≤ u m) (hu' : Summable u') (hb' : ∀ m s, ‖V' m s‖ ≤ u' m)
    (s θ : ℝ) : HasDerivAt (fun s => seriesFn τ V s θ) (seriesFn τ V' s θ) s := by
  refine hasDerivAt_tsum (y₀ := s) hu' (g := fun (m : ℤ) (s : ℝ) => twChar τ m θ * V m s)
    (g' := fun (m : ℤ) (s : ℝ) => twChar τ m θ * V' m s) (fun (m : ℤ) (s : ℝ) => (hV m s).const_mul _)
    (fun (m : ℤ) (s : ℝ) => by rw [norm_mul, norm_twChar, one_mul]; exact hb' m s) ?_ s
  exact Summable.of_norm_bounded hu fun m => by rw [norm_mul, norm_twChar, one_mul]; exact hb m s

theorem hasDerivAt_seriesFn_θ (s : ℝ) (hu : Summable u) (hb : ∀ m, ‖V m s‖ ≤ u m)
    (hu' : Summable u')
    (hb' : ∀ m : ℤ, ‖((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) * V m s‖ ≤ u' m) (θ : ℝ) :
    HasDerivAt (seriesFn τ V s)
      (seriesFn τ (fun (m : ℤ) (s : ℝ) => ((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) * V m s) s θ) θ := by
  refine hasDerivAt_tsum (y₀ := θ) hu' (g := fun (m : ℤ) (θ : ℝ) => twChar τ m θ * V m s)
    (g' := fun (m : ℤ) (θ : ℝ) => twChar τ m θ * (((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) * V m s))
    (fun (m : ℤ) (θ : ℝ) => ((hasDerivAt_twChar τ m θ).mul_const (V m s)).congr_deriv (by ring))
    (fun (m : ℤ) (θ : ℝ) => by rw [norm_mul, norm_twChar, one_mul]; exact hb' m) ?_ θ
  exact Summable.of_norm_bounded hu fun m => by rw [norm_mul, norm_twChar, one_mul]; exact hb m

theorem seriesFn_twist (V : ℤ → ℝ → ℂ) (s : ℝ) :
    seriesFn τ V s π = twistPhase τ * seriesFn τ V s (-π) := by
  unfold seriesFn
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [twChar_pi, mul_assoc]

end SeriesCalc

/-! ### The minimizer -/

section Minimizer

variable (τ μ L : ℝ) (x y : ℤ → ℂ)

/-- `κₙ = √((n+τ)² + 4μ)`. -/
def minKappa (n : ℤ) : ℝ := collarKappa ((n : ℝ) + τ) μ

/-- The `n`-th profile of the minimizer. -/
def minProfile (n : ℤ) : ℝ → ℂ :=
  extProfile (minKappa τ μ n) L (modeSol (minKappa τ μ n) L (x n) (y n))
    (modeSolD (minKappa τ μ n) L (x n) (y n))

def minProfileD (n : ℤ) : ℝ → ℂ :=
  extProfileD (minKappa τ μ n) L (modeSolD (minKappa τ μ n) L (x n) (y n))

/-- **The annulus minimizer** `G(s, θ) = Σₙ Uₙ(s) e^{i(n+τ)θ}`. -/
def annulusMinimizer : ℝ → ℝ → ℂ := seriesFn τ (minProfile τ μ L x y)

def annulusMinimizerS : ℝ → ℝ → ℂ := seriesFn τ (minProfileD τ μ L x y)

def annulusMinimizerθ : ℝ → ℝ → ℂ :=
  seriesFn τ (fun n s => ((((n : ℝ) + τ : ℝ) : ℂ) * Complex.I) * minProfile τ μ L x y n s)

variable {τ μ L x y}

/-- Weighted boundary size `(1 + |n|)(|xₙ| + |yₙ|)`. -/
def bdryWeight (x y : ℤ → ℂ) (n : ℤ) : ℝ := (1 + |(n : ℝ)|) * (‖x n‖ + ‖y n‖)

variable (hL : 0 < L) (hμ : 0 < μ)
include hL hμ

theorem minKappa_pos (n : ℤ) : 0 < minKappa τ μ n := collarKappa_pos _ hμ

theorem sqrt_four_mu_le_minKappa (n : ℤ) : Real.sqrt (4 * μ) ≤ minKappa τ μ n :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((n : ℝ) + τ)])

theorem minKappa_le (n : ℤ) : minKappa τ μ n ≤ |(n : ℝ)| + |τ| + Real.sqrt (4 * μ) := by
  have ha := Real.sqrt_nonneg (4 * μ)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 4 * μ by positivity)
  have hν : |(n : ℝ) + τ| ≤ |(n : ℝ)| + |τ| := abs_add_le _ _
  have h1 : minKappa τ μ n ≤ |(n : ℝ) + τ| + Real.sqrt (4 * μ) := by
    unfold minKappa collarKappa
    rw [show |(n : ℝ) + τ| + Real.sqrt (4 * μ) =
      Real.sqrt ((|(n : ℝ) + τ| + Real.sqrt (4 * μ)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have := sq_abs ((n : ℝ) + τ)
    nlinarith [abs_nonneg ((n : ℝ) + τ)]
  linarith

theorem modeSol_bounds (n : ℤ) :
    (∀ t ∈ Icc 0 L, ‖modeSol (minKappa τ μ n) L (x n) (y n) t‖ ≤ ‖x n‖ + ‖y n‖) ∧
    (∀ t ∈ Icc 0 L, ‖modeSolD (minKappa τ μ n) L (x n) (y n) t‖ ≤
      (minKappa τ μ n + 1 / L) * (‖x n‖ + ‖y n‖)) :=
  ⟨fun _ ht => norm_modeSol_le _ _ (minKappa_pos hL hμ n) hL ht,
    fun _ ht => norm_modeSolD_le _ _ (minKappa_pos hL hμ n) hL ht⟩

/-- `|Uₙ| ≤ c₁ (1+|n|)(|xₙ|+|yₙ|)`. -/
theorem norm_minProfile_le (n : ℤ) (s : ℝ) :
    ‖minProfile τ μ L x y n s‖ ≤ (2 + 1 / (Real.sqrt (4 * μ) * L)) * bdryWeight x y n := by
  have hk := minKappa_pos (τ := τ) hL hμ n
  have hk0 : 0 < Real.sqrt (4 * μ) := Real.sqrt_pos.mpr (by positivity)
  have h := norm_extProfile_le hk (modeSol_bounds (τ := τ) (x := x) (y := y) hL hμ n).1 (modeSol_bounds (τ := τ) (x := x) (y := y) hL hμ n).2 hL.le s
  have hw : 0 ≤ ‖x n‖ + ‖y n‖ := by positivity
  have e : (minKappa τ μ n + 1 / L) * (‖x n‖ + ‖y n‖) / minKappa τ μ n =
      (1 + 1 / (minKappa τ μ n * L)) * (‖x n‖ + ‖y n‖) := by field_simp
  have h1 : 1 / (minKappa τ μ n * L) ≤ 1 / (Real.sqrt (4 * μ) * L) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (sqrt_four_mu_le_minKappa hL hμ n) hL.le)
  have h2 : ‖x n‖ + ‖y n‖ ≤ bdryWeight x y n := by
    unfold bdryWeight; nlinarith [abs_nonneg (n : ℝ)]
  have hc : 0 ≤ 2 + 1 / (Real.sqrt (4 * μ) * L) := by positivity
  unfold minProfile
  rw [e] at h
  calc _ ≤ _ := h
    _ ≤ (2 + 1 / (Real.sqrt (4 * μ) * L)) * (‖x n‖ + ‖y n‖) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc

/-- `|Uₙ'| ≤ c₂ (1+|n|)(|xₙ|+|yₙ|)`. -/
theorem norm_minProfileD_le (n : ℤ) (s : ℝ) :
    ‖minProfileD τ μ L x y n s‖ ≤ (1 + |τ| + Real.sqrt (4 * μ) + 1 / L) * bdryWeight x y n := by
  have hk := minKappa_pos (τ := τ) hL hμ n
  have h := norm_extProfileD_le hk (modeSol_bounds (τ := τ) (x := x) (y := y) hL hμ n).2 hL.le s
  have hw : 0 ≤ ‖x n‖ + ‖y n‖ := by positivity
  have hkl := minKappa_le (τ := τ) hL hμ n
  have hc : 0 ≤ |τ| + Real.sqrt (4 * μ) + 1 / L := by positivity
  unfold minProfileD
  refine h.trans ?_
  unfold bdryWeight
  have : minKappa τ μ n + 1 / L ≤ (1 + |τ| + Real.sqrt (4 * μ) + 1 / L) * (1 + |(n : ℝ)|) := by
    nlinarith [abs_nonneg (n : ℝ)]
  calc _ ≤ (1 + |τ| + Real.sqrt (4 * μ) + 1 / L) * (1 + |(n : ℝ)|) * (‖x n‖ + ‖y n‖) :=
        mul_le_mul_of_nonneg_right this hw
    _ = _ := by ring

theorem norm_minProfileθ_le (n : ℤ) (s : ℝ) :
    ‖((((n : ℝ) + τ : ℝ) : ℂ) * Complex.I) * minProfile τ μ L x y n s‖ ≤
      (1 + |τ|) * (2 + 1 / (Real.sqrt (4 * μ) * L)) * bdryWeight x y n := by
  have h := norm_minProfile_le (τ := τ) (x := x) (y := y) hL hμ n s
  have hw : 0 ≤ ‖x n‖ + ‖y n‖ := by positivity
  have hc : 0 ≤ 2 + 1 / (Real.sqrt (4 * μ) * L) := by positivity
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hν : |(n : ℝ) + τ| ≤ |(n : ℝ)| + |τ| := abs_add_le _ _
  have hU : ‖minProfile τ μ L x y n s‖ ≤ (2 + 1 / (Real.sqrt (4 * μ) * L)) * (‖x n‖ + ‖y n‖) := by
    have hk := minKappa_pos (τ := τ) hL hμ n
    have h' := norm_extProfile_le hk (modeSol_bounds (τ := τ) (x := x) (y := y) hL hμ n).1 (modeSol_bounds (τ := τ) (x := x) (y := y) hL hμ n).2
      hL.le s
    have e : (minKappa τ μ n + 1 / L) * (‖x n‖ + ‖y n‖) / minKappa τ μ n =
        (1 + 1 / (minKappa τ μ n * L)) * (‖x n‖ + ‖y n‖) := by field_simp
    have h1 : 1 / (minKappa τ μ n * L) ≤ 1 / (Real.sqrt (4 * μ) * L) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (sqrt_four_mu_le_minKappa hL hμ n) hL.le)
    unfold minProfile
    rw [e] at h'
    nlinarith
  unfold bdryWeight
  have hn := abs_nonneg (n : ℝ)
  have ht := abs_nonneg τ
  calc |(n : ℝ) + τ| * ‖minProfile τ μ L x y n s‖
      ≤ (|(n : ℝ)| + |τ|) * ((2 + 1 / (Real.sqrt (4 * μ) * L)) * (‖x n‖ + ‖y n‖)) :=
        mul_le_mul hν hU (norm_nonneg _) (by positivity)
    _ ≤ (1 + |τ|) * (1 + |(n : ℝ)|) * ((2 + 1 / (Real.sqrt (4 * μ) * L)) * (‖x n‖ + ‖y n‖)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_minProfile (n : ℤ) (s : ℝ) :
    HasDerivAt (minProfile τ μ L x y n) (minProfileD τ μ L x y n s) s :=
  hasDerivAt_extProfile (minKappa_pos hL hμ n) hL
    (fun t _ => hasDerivAt_modeSol _ _ t) s

variable (hxy : Summable (bdryWeight x y))
include hxy

/-- **The minimizer is in the regularity class.** -/
theorem cylinderC1_annulusMinimizer :
    CylinderC1 τ (-1) (L + 1) (annulusMinimizer τ μ L x y) (annulusMinimizerS τ μ L x y)
      (annulusMinimizerθ τ μ L x y) := by
  have s1 := hxy.mul_left (2 + 1 / (Real.sqrt (4 * μ) * L))
  have s2 := hxy.mul_left (1 + |τ| + Real.sqrt (4 * μ) + 1 / L)
  have s3 := hxy.mul_left ((1 + |τ|) * (2 + 1 / (Real.sqrt (4 * μ) * L)))
  have b1 : ∀ (m : ℤ) (s : ℝ), ‖minProfile τ μ L x y m s‖ ≤
      (2 + 1 / (Real.sqrt (4 * μ) * L)) * bdryWeight x y m := norm_minProfile_le hL hμ
  have b2 : ∀ (m : ℤ) (s : ℝ), ‖minProfileD τ μ L x y m s‖ ≤
      (1 + |τ| + Real.sqrt (4 * μ) + 1 / L) * bdryWeight x y m := norm_minProfileD_le hL hμ
  have b3 : ∀ (m : ℤ) (s : ℝ), ‖((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) * minProfile τ μ L x y m s‖ ≤
      (1 + |τ|) * (2 + 1 / (Real.sqrt (4 * μ) * L)) * bdryWeight x y m := norm_minProfileθ_le hL hμ
  have dU : ∀ (m : ℤ) (s : ℝ), HasDerivAt (minProfile τ μ L x y m) (minProfileD τ μ L x y m s) s :=
    hasDerivAt_minProfile hL hμ
  have cU : ∀ m : ℤ, Continuous (minProfile τ μ L x y m) := fun m =>
    continuous_iff_continuousAt.mpr fun s => (dU m s).continuousAt
  have cUD : ∀ m : ℤ, Continuous (minProfileD τ μ L x y m) := fun m =>
    continuous_extProfileD hL.le (continuous_modeSolD _ _)
  have cUθ : ∀ m : ℤ, Continuous fun s =>
      ((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) * minProfile τ μ L x y m s := fun m =>
    continuous_const.mul (cU m)
  have c1 : Continuous (Function.uncurry (annulusMinimizer τ μ L x y)) :=
    continuous_uncurry_seriesFn cU s1 b1
  have c2 : Continuous (Function.uncurry (annulusMinimizerS τ μ L x y)) :=
    continuous_uncurry_seriesFn cUD s2 b2
  have c3 : Continuous (Function.uncurry (annulusMinimizerθ τ μ L x y)) :=
    continuous_uncurry_seriesFn (V := fun (m : ℤ) (s : ℝ) =>
      ((((m : ℝ) + τ : ℝ) : ℂ) * Complex.I) * minProfile τ μ L x y m s) cUθ s3 b3
  have d1 : ∀ s θ, HasDerivAt (fun s => annulusMinimizer τ μ L x y s θ)
      (annulusMinimizerS τ μ L x y s θ) s := fun s θ =>
    hasDerivAt_seriesFn_s dU s1 b1 s2 b2 s θ
  have d2 : ∀ s θ, HasDerivAt (annulusMinimizer τ μ L x y s)
      (annulusMinimizerθ τ μ L x y s θ) θ := fun s θ =>
    hasDerivAt_seriesFn_θ (V := minProfile τ μ L x y) s s1 (fun m => b1 m s) s3
      (fun m => b3 m s) θ
  exact ⟨c1.continuousOn, c2.continuousOn, c3.continuousOn, fun s _ θ => d1 s θ,
    fun s _ θ => d2 s θ, fun s _ => seriesFn_twist _ s⟩

/-- **Mode values of the minimizer.** -/
theorem cylMode_annulusMinimizer (n : ℤ) (s : ℝ) :
    cylMode τ (annulusMinimizer τ μ L x y) n s = minProfile τ μ L x y n s :=
  cylMode_series τ _ (hxy.mul_left _) (fun m => norm_minProfile_le hL hμ m s) n

theorem cylMode_annulusMinimizerS (n : ℤ) (s : ℝ) :
    cylMode τ (annulusMinimizerS τ μ L x y) n s = minProfileD τ μ L x y n s :=
  cylMode_series τ _ (hxy.mul_left _) (fun m => norm_minProfileD_le hL hμ m s) n

theorem cylMode_annulusMinimizer_zero (n : ℤ) :
    cylMode τ (annulusMinimizer τ μ L x y) n 0 = x n := by
  rw [cylMode_annulusMinimizer (τ := τ) hL hμ hxy, minProfile, extProfile_eqOn hL.le ⟨le_rfl, hL.le⟩,
    modeSol_zero _ _ (minKappa_pos hL hμ n) hL]

theorem cylMode_annulusMinimizer_L (n : ℤ) :
    cylMode τ (annulusMinimizer τ μ L x y) n L = y n := by
  rw [cylMode_annulusMinimizer (τ := τ) hL hμ hxy, minProfile, extProfile_eqOn hL.le ⟨hL.le, le_rfl⟩,
    modeSol_L _ _ (minKappa_pos hL hμ n) hL]

/-- **Parseval for the minimizer**: the per-mode energies are the block forms. -/
theorem hasSum_quad_annulusMinimizer :
    HasSum (fun n : ℤ => quad (spinAnnulusBlock (n + τ) μ L) (x n).re (y n).re +
        quad (spinAnnulusBlock (n + τ) μ L) (x n).im (y n).im)
      ((2 * π)⁻¹ * cylEnergy μ L (annulusMinimizer τ μ L x y) (annulusMinimizerS τ μ L x y)
        (annulusMinimizerθ τ μ L x y)) := by
  have hS := hasSum_modeEnergy (cylinderC1_annulusMinimizer (τ := τ) hL hμ hxy) hL.le
    (by norm_num : (-1 : ℝ) < 0) (by linarith : L < L + 1) hμ.le
  convert hS using 1
  funext n
  have e1 : cylMode τ (annulusMinimizer τ μ L x y) n = minProfile τ μ L x y n :=
    funext (cylMode_annulusMinimizer (τ := τ) hL hμ hxy n)
  have e2 : cylMode τ (annulusMinimizerS τ μ L x y) n = minProfileD τ μ L x y n :=
    funext (cylMode_annulusMinimizerS (τ := τ) hL hμ hxy n)
  rw [e1, e2, minProfile, minProfileD, modeEnergy_congr hL.le (extProfile_eqOn hL.le)
    (extProfileD_eqOn hL.le)]
  unfold minKappa
  rw [modeEnergy_eq_quad hL _ hμ (fun t _ => hasDerivAt_modeSol _ _ t)
    (fun t _ => hasDerivAt_modeSolD _ _ t), modeSol_zero _ _ (collarKappa_pos _ hμ) hL,
    modeSol_L _ _ (collarKappa_pos _ hμ) hL]

/-- **Attainment**: `(2π)⁻¹ · cylEnergy (minimizer) = modeQuad τ μ L x y`. -/
theorem cylEnergy_annulusMinimizer :
    (2 * π)⁻¹ * cylEnergy μ L (annulusMinimizer τ μ L x y) (annulusMinimizerS τ μ L x y)
      (annulusMinimizerθ τ μ L x y) = modeQuad τ μ L x y :=
  (hasSum_quad_annulusMinimizer (τ := τ) hL hμ hxy).tsum_eq.symm

end Minimizer

/-! ### The mode Dirichlet principle on the cylinder -/

/-- The admissible energies: `(2π)⁻¹ · cylEnergy` of sections in the regularity class (on some
open strip around `[0, L]`) with boundary modes `x`, `y`. -/
def admissibleEnergies (τ μ L : ℝ) (x y : ℤ → ℂ) : Set ℝ :=
  {E | ∃ (a b : ℝ) (G Gs Gθ : ℝ → ℝ → ℂ), a < 0 ∧ L < b ∧ CylinderC1 τ a b G Gs Gθ ∧
    (∀ n, cylMode τ G n 0 = x n) ∧ (∀ n, cylMode τ G n L = y n) ∧
    E = (2 * π)⁻¹ * cylEnergy μ L G Gs Gθ}

/-- **The mode Dirichlet principle on the flat collar cylinder**: for boundary modes with
`Σ (1+|n|)(|xₙ|+|yₙ|) < ∞`, `modeQuad τ μ L x y` is the least admissible energy. -/
theorem cylinder_dirichlet_principle {τ μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ) {x y : ℤ → ℂ}
    (hxy : Summable (bdryWeight x y)) :
    IsLeast (admissibleEnergies τ μ L x y) (modeQuad τ μ L x y) := by
  refine ⟨⟨-1, L + 1, _, _, _, by norm_num, by linarith,
    cylinderC1_annulusMinimizer hL hμ hxy, cylMode_annulusMinimizer_zero (τ := τ) hL hμ hxy,
    cylMode_annulusMinimizer_L (τ := τ) hL hμ hxy, (cylEnergy_annulusMinimizer (τ := τ) hL hμ hxy).symm⟩, ?_⟩
  rintro E ⟨a, b, G, Gs, Gθ, ha, hb, hG, h0, h1, rfl⟩
  have := modeQuad_le_cylEnergy hG hL ha hb hμ
  rwa [show (fun n => cylMode τ G n 0) = x from funext h0,
    show (fun n => cylMode τ G n L) = y from funext h1] at this

/-- **The annulus mode Dirichlet principle for trace data**: for `φ ∈ TwoCircleTraceSpace` whose
mode values `φᵢₙ / √w` are weighted-summable, `annulusModeQuad τ μ L φ` is the least admissible
cylinder energy with those boundary modes. -/
theorem annulusModeQuad_isLeast {τ μ L : ℝ} (hL : 0 < L) (hμ : 0 < μ) (φ : TwoCircleTraceSpace)
    (hφ : Summable (bdryWeight (modeValue τ (Realify.down φ.fst))
      (modeValue τ (Realify.down φ.snd)))) :
    IsLeast (admissibleEnergies τ μ L (modeValue τ (Realify.down φ.fst))
      (modeValue τ (Realify.down φ.snd))) (annulusModeQuad τ μ L φ) := by
  rw [annulusModeQuad_eq_modeQuad]
  exact cylinder_dirichlet_principle hL hμ hφ

end ArithCoh.Jorgenson.Gluing.CollarDtN
