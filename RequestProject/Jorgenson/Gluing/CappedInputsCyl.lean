module

public import RequestProject.Jorgenson.Gluing.CappedInputsTip
public import RequestProject.Jorgenson.Gluing.CappedSplitModel

/-!
# Capped inputs, part 3: the mode decomposition of the cap-disk energy (T6)

For a `C¹` chart function `g : ℂ → ℂ` and the matched cap weights (`matchedWq L`, `matchedWm L`,
`δ = capRadius L`, `φ = capPhi δ`), in the cylinder variable `z = e^{s+iθ}`:

* `cm g n s` (the `n`-th Fourier coefficient of `θ ↦ g(e^{s+iθ})`) is differentiable in `s`
  with derivative `cmD g n s` (`hasDerivAt_cm`), and the `n`-th coefficient of
  `2 conj(z) ∂̄g(z)` is `cmD − n cm` (`fourierCoeffOn_cylBar`);
* the weights on the circle `|z| = e^s`: `matchedWq = e^{s−φ}`, `matchedWm = e^{φ−s}`
  (`matchedWq_cyl`, `matchedWm_cyl`);
* **`hasSum_cylDens`** (Parseval at every `s`):
  `Σₙ [¼ e^{s−φ} |cmD − n cm|² + μ e^{s+φ} |cm|²] = (2π)⁻¹ ∫ e^{2s} (wq |∂̄g|² + μ wm |g|²)(e^{s+iθ}) dθ`;
* **`integral_ball_eq`**: `∫_{|z|<r} Φ = ∫_{s<log r} ∫ e^{2s} Φ(e^{s+iθ}) dθ ds` for continuous `Φ`,
  with the integrability of the inner integral on `(−∞, log r]` (`integrableOn_cylJ`).

With `G = e^{s/2} cm` (the coefficient in the frame `(dζ)^{1/2}`, mode `ν = n + ½`) the summand is
the cap mode density `¼ e^{-φ}|G' − νG|² + μ e^{φ}|G|²` (`cylDens_eq`).
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar dbarCoefficient dbarCoefficient_apply)

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedInputs

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CapModeExist

/-! ### Fourier modes of a chart function on the cylinder -/

section Modes

variable (g : ℂ → ℂ)

/-- `∂_s g(e^{s+iθ})`. -/
def cylS (s θ : ℝ) : ℂ := fderiv ℝ g (cyl s θ) (cyl s θ)

/-- `∂_θ g(e^{s+iθ})`. -/
def cylT (s θ : ℝ) : ℂ := fderiv ℝ g (cyl s θ) (Complex.I * cyl s θ)

/-- The `n`-th Fourier mode of `θ ↦ g(e^{s+iθ})`. -/
def cm (n : ℤ) (s : ℝ) : ℂ := fourierCoeffOn neg_pi_lt_pi (fun θ => g (cyl s θ)) n

/-- Its `s`-derivative. -/
def cmD (n : ℤ) (s : ℝ) : ℂ := fourierCoeffOn neg_pi_lt_pi (cylS g s) n

variable {g} (hg : ContDiff ℝ 1 g)
include hg

theorem continuous_cylF : Continuous (Function.uncurry fun s θ => g (cyl s θ)) :=
  hg.continuous.comp continuous_cyl

theorem continuous_cylS : Continuous (Function.uncurry (cylS g)) :=
  ((hg.continuous_fderiv one_ne_zero).comp continuous_cyl).clm_apply continuous_cyl

theorem continuous_cylT : Continuous (Function.uncurry (cylT g)) :=
  ((hg.continuous_fderiv one_ne_zero).comp continuous_cyl).clm_apply
    (continuous_const.mul continuous_cyl)

theorem hasDerivAt_cylF_s (s θ : ℝ) : HasDerivAt (fun s => g (cyl s θ)) (cylS g s θ) s :=
  ((hg.differentiable one_ne_zero) (cyl s θ)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_cyl_s s θ)

theorem hasDerivAt_cylF_θ (s θ : ℝ) : HasDerivAt (fun θ => g (cyl s θ)) (cylT g s θ) θ :=
  ((hg.differentiable one_ne_zero) (cyl s θ)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_cyl_θ s θ)

theorem hasDerivAt_cm (n : ℤ) (s : ℝ) : HasDerivAt (cm g n) (cmD g n s) s :=
  hasDerivAt_fourierCoeffOn_param (continuous_cylF hg) (continuous_cylS hg) (hasDerivAt_cylF_s hg) n s

theorem continuous_cm (n : ℤ) : Continuous (cm g n) :=
  continuous_fourierCoeffOn_param (continuous_cylF hg) n

theorem continuous_cmD (n : ℤ) : Continuous (cmD g n) :=
  continuous_fourierCoeffOn_param (continuous_cylS hg) n

/-- `∂_s + i∂_θ = 2 conj(z) ∂̄`. -/
theorem cylS_add_I_cylT (s θ : ℝ) :
    cylS g s θ + Complex.I * cylT g s θ =
      2 * (starRingEnd ℂ) (cyl s θ) * localDbar g (cyl s θ) := by
  rw [cylS, cylT, localDbar, add_I_mul_apply_I_mul]

/-- **The `n`-th mode of `2 conj(z) ∂̄g` is `cmD − n cm`.** -/
theorem fourierCoeffOn_cylBar (n : ℤ) (s : ℝ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => cylS g s θ + Complex.I * cylT g s θ) n =
      cmD g n s - (n : ℂ) * cm g n s := by
  have hS : Continuous (cylS g s) := (continuous_cylS hg).comp (Continuous.prodMk_right s)
  have hT : Continuous (cylT g s) := (continuous_cylT hg).comp (Continuous.prodMk_right s)
  have hper : g (cyl s (-π)) = g (cyl s π) := by rw [cyl_neg_pi]
  have hparts := fourierCoeffOn_deriv_periodic (hasDerivAt_cylF_θ hg s) hT hper n
  rw [fourierCoeffOn_add' (k₂ := fun θ => Complex.I * cylT g s θ) hS (continuous_const.mul hT) n,
    fourierCoeffOn_const_mul', hparts]
  simp only [cmD, cm]
  ring_nf
  rw [Complex.I_sq]
  ring

end Modes

/-! ### The matched weights on the cylinder -/

section Weights

theorem capProfile'_cyl (L s θ : ℝ) :
    capProfile' (capRadius L) (cyl s θ) =
      Real.exp (2 * capPhi (capRadius L) s - 2 * s) := by
  have h := exp_two_capPhi (capRadius_pos L) (norm_cyl s θ)
  rw [norm_cyl] at h
  rw [Real.exp_sub, h, show Real.exp (2 * s) = Real.exp s ^ 2 by
    rw [← Real.exp_nat_mul]; norm_num]
  field_simp

theorem matchedWq_cyl (L s θ : ℝ) :
    matchedWq L (cyl s θ) = Real.exp (s - capPhi (capRadius L) s) := by
  have h2 : Real.exp (2 * capPhi (capRadius L) s - 2 * s) =
      Real.exp (capPhi (capRadius L) s - s) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [matchedWq, capProfile'_cyl, h2, Real.sqrt_sq (Real.exp_pos _).le, one_div, ← Real.exp_neg]
  congr 1; ring

theorem matchedWm_cyl (L s θ : ℝ) :
    matchedWm L (cyl s θ) = Real.exp (capPhi (capRadius L) s - s) := by
  rw [matchedWm, capProfile'_cyl, matchedWq_cyl, ← Real.exp_add]
  congr 1; ring

end Weights

/-! ### Parseval at fixed `s` -/

section Parseval

/-- The energy-plus-mass density of a chart function with the matched weights. -/
def capDiskDens (L μ : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℝ :=
  matchedWq L z * ‖localDbar g z‖ ^ 2 + μ * (matchedWm L z * ‖g z‖ ^ 2)

/-- The modewise density `¼ e^{s−φ}|cmD − n cm|² + μ e^{s+φ}|cm|²`. -/
def cylDens (L μ : ℝ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) : ℝ :=
  1 / 4 * Real.exp (s - capPhi (capRadius L) s) * ‖cmD g n s - (n : ℂ) * cm g n s‖ ^ 2 +
    μ * Real.exp (s + capPhi (capRadius L) s) * ‖cm g n s‖ ^ 2

/-- The inner integral `J(s) = ∫ e^{2s} Φ(e^{s+iθ}) dθ`. -/
def cylJ (Φ : ℂ → ℝ) (s : ℝ) : ℝ := ∫ θ in -π..π, Real.exp s ^ 2 * Φ (cyl s θ)

theorem cylDens_nonneg {L μ : ℝ} (hμ : 0 ≤ μ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) :
    0 ≤ cylDens L μ g n s := by
  unfold cylDens
  have := Real.exp_pos (s - capPhi (capRadius L) s)
  have := Real.exp_pos (s + capPhi (capRadius L) s)
  positivity

theorem continuous_cylDens {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (L μ : ℝ) (n : ℤ) :
    Continuous (cylDens L μ g n) := by
  have hφ := capPhi_continuous (capRadius_pos L)
  unfold cylDens
  exact ((continuous_const.mul (continuous_id.sub hφ).rexp).mul
    (((continuous_cmD hg n).sub (continuous_const.mul (continuous_cm hg n))).norm.pow 2)).add
    ((continuous_const.mul (continuous_id.add hφ).rexp).mul ((continuous_cm hg n).norm.pow 2))

/-- **Parseval at fixed `s`** for the matched cap-disk density. -/
theorem hasSum_cylDens {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (L μ s : ℝ) :
    HasSum (fun n => cylDens L μ g n s) ((2 * π)⁻¹ * cylJ (capDiskDens L μ g) s) := by
  set φ := capPhi (capRadius L) s
  have hS : Continuous (cylS g s) := (continuous_cylS hg).comp (Continuous.prodMk_right s)
  have hT : Continuous (cylT g s) := (continuous_cylT hg).comp (Continuous.prodMk_right s)
  have hF : Continuous fun θ => g (cyl s θ) := (continuous_cylF hg).comp (Continuous.prodMk_right s)
  have hbar : Continuous fun θ => cylS g s θ + Complex.I * cylT g s θ :=
    hS.add (continuous_const.mul hT)
  have h1 := hasSum_sq_fourierCoeffOn' hbar
  have h2 := hasSum_sq_fourierCoeffOn' hF
  simp only [fourierCoeffOn_cylBar hg] at h1
  have hnorm : ∀ θ, ‖cylS g s θ + Complex.I * cylT g s θ‖ ^ 2 =
      4 * Real.exp s ^ 2 * ‖localDbar g (cyl s θ)‖ ^ 2 := by
    intro θ
    rw [cylS_add_I_cylT hg, norm_mul, norm_mul, Complex.norm_conj, norm_cyl]
    norm_num
    ring
  simp only [hnorm] at h1
  have h := (h1.mul_left (1 / 4 * Real.exp (s - φ))).add (h2.mul_left (μ * Real.exp (s + φ)))
  convert h using 1
  have e1 : ∫ θ in -π..π, 4 * Real.exp s ^ 2 * ‖localDbar g (cyl s θ)‖ ^ 2 =
      4 * Real.exp s ^ 2 * ∫ θ in -π..π, ‖localDbar g (cyl s θ)‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hDc : Continuous fun θ => ‖localDbar g (cyl s θ)‖ ^ 2 := by
    have : Continuous fun θ => cylS g s θ + Complex.I * cylT g s θ := hbar
    have hc : Continuous fun θ => localDbar g (cyl s θ) :=
      (ArithCoh.Archimedean.dbarCoefficient.continuous.comp
        (hg.continuous_fderiv one_ne_zero)).comp ((continuous_cyl).comp (Continuous.prodMk_right s))
    exact hc.norm.pow 2
  have hGc : Continuous fun θ => ‖g (cyl s θ)‖ ^ 2 := hF.norm.pow 2
  have eJ : cylJ (capDiskDens L μ g) s =
      Real.exp s ^ 2 * Real.exp (s - φ) * (∫ θ in -π..π, ‖localDbar g (cyl s θ)‖ ^ 2) +
        μ * Real.exp s ^ 2 * Real.exp (φ - s) * ∫ θ in -π..π, ‖g (cyl s θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul (Real.exp s ^ 2 * Real.exp (s - φ))
        (fun θ => ‖localDbar g (cyl s θ)‖ ^ 2),
      ← intervalIntegral.integral_const_mul (μ * Real.exp s ^ 2 * Real.exp (φ - s))
        (fun θ => ‖g (cyl s θ)‖ ^ 2),
      ← intervalIntegral.integral_add
        (f := fun θ => Real.exp s ^ 2 * Real.exp (s - φ) * ‖localDbar g (cyl s θ)‖ ^ 2)
        (g := fun θ => μ * Real.exp s ^ 2 * Real.exp (φ - s) * ‖g (cyl s θ)‖ ^ 2)
        ((continuous_const.mul hDc).intervalIntegrable _ _)
        ((continuous_const.mul hGc).intervalIntegrable _ _)]
    unfold cylJ capDiskDens
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [matchedWq_cyl, matchedWm_cyl, φ]
    ring
  rw [e1, eJ]
  have hss : Real.exp s ^ 2 * Real.exp (s - φ) = Real.exp (s - φ) * Real.exp s ^ 2 := by ring
  have hE : Real.exp s ^ 2 * Real.exp (φ - s) = Real.exp (s + φ) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpi : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  rw [show μ * Real.exp s ^ 2 * Real.exp (φ - s) = μ * Real.exp (s + φ) by rw [mul_assoc, hE]]
  ring

/-- With `G = e^{s/2} cm`, `G' = e^{s/2}(cmD + ½ cm)` the modewise density is the cap mode
density `¼ e^{-φ}|G' − νG|² + μ e^{φ}|G|²`. -/
theorem cylDens_eq (L μ : ℝ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) :
    cylDens L μ g n s =
      1 / 4 * Real.exp (-capPhi (capRadius L) s) *
          ‖(Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s) -
            (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * ((Real.exp (s / 2) : ℂ) * cm g n s)‖ ^ 2 +
        μ * Real.exp (capPhi (capRadius L) s) * ‖(Real.exp (s / 2) : ℂ) * cm g n s‖ ^ 2 := by
  have e1 : (Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s) -
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * ((Real.exp (s / 2) : ℂ) * cm g n s) =
      (Real.exp (s / 2) : ℂ) * (cmD g n s - (n : ℂ) * cm g n s) := by
    push_cast; ring
  have hn : ∀ w : ℂ, ‖(Real.exp (s / 2) : ℂ) * w‖ ^ 2 = Real.exp s * ‖w‖ ^ 2 := by
    intro w
    have he : Real.exp (s / 2) ^ 2 = Real.exp s := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, he]
  rw [e1, hn, hn, cylDens, Real.exp_sub, Real.exp_add, Real.exp_neg]
  field_simp

end Parseval

/-! ### The disk integral in cylinder coordinates -/

section Ball

theorem continuous_cylJ {Φ : ℂ → ℝ} (hΦ : Continuous Φ) : Continuous (cylJ Φ) := by
  unfold cylJ
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((Real.continuous_exp.comp continuous_fst).pow 2).mul (hΦ.comp continuous_cyl)

/-- **The inner integral is integrable on `(−∞, log r]`.** -/
theorem integrableOn_cylJ {Φ : ℂ → ℝ} (hΦ : Continuous Φ) (S : ℝ) :
    IntegrableOn (cylJ Φ) (Iic S) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp S)).exists_bound_of_continuousOn
    hΦ.continuousOn
  have hbound : ∀ s ∈ Iic S, ‖cylJ Φ s‖ ≤ (2 * π * |M| * Real.exp S) * Real.exp s := by
    intro s hs
    have hes : Real.exp s ≤ Real.exp S := Real.exp_le_exp.mpr hs
    have hpt : ∀ θ ∈ uIoc (-π) π, ‖Real.exp s ^ 2 * Φ (cyl s θ)‖ ≤ Real.exp s ^ 2 * |M| := by
      intro θ _
      have hc : cyl s θ ∈ closedBall (0 : ℂ) (Real.exp S) := by
        rw [mem_closedBall, dist_zero_right, norm_cyl]; exact hes
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left ((hM _ hc).trans (le_abs_self M)) (by positivity)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |π - -π| = 2 * π by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring] at h
    unfold cylJ
    refine h.trans ?_
    have : Real.exp s ^ 2 ≤ Real.exp S * Real.exp s := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hes (Real.exp_pos s).le
    have hpi := Real.pi_pos
    have h0 : 0 ≤ |M| * (2 * π) := by positivity
    calc Real.exp s ^ 2 * |M| * (2 * π) = Real.exp s ^ 2 * (|M| * (2 * π)) := by ring
      _ ≤ Real.exp S * Real.exp s * (|M| * (2 * π)) := mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  refine Integrable.mono' ((integrableOn_exp_Iic S).const_mul (2 * π * |M| * Real.exp S))
    (continuous_cylJ hΦ).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hbound)

/-- **The disk integral in cylinder coordinates.** -/
theorem integral_ball_eq {Φ : ℂ → ℝ} (hΦ : Continuous Φ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : ℂ) r, Φ z = ∫ s in Iio (Real.log r), cylJ Φ s := by
  set Ψ : ℂ → ℝ := (ball (0 : ℂ) r).indicator Φ
  have hcyl : ∀ s θ, Ψ (cyl s θ) = (Iio (Real.log r)).indicator (fun _ => Φ (cyl s θ)) s := by
    intro s θ
    have hm : cyl s θ ∈ ball (0 : ℂ) r ↔ s ∈ Iio (Real.log r) := by
      rw [mem_ball, dist_zero_right, norm_cyl, mem_Iio, Real.lt_log_iff_exp_lt hr]
    show (ball (0 : ℂ) r).indicator Φ (cyl s θ) = _
    by_cases h : s ∈ Iio (Real.log r)
    · rw [indicator_of_mem h, indicator_of_mem (hm.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hm.1 h'))]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_Iio]
  rw [integral_cyl_eq Ψ]
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hcyl]
    by_cases h : s ∈ Iio (Real.log r)
    · rw [indicator_of_mem h]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      simp [indicator_of_notMem h]
  · -- integrability in polar coordinates
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      hΦ.continuousOn
    have hps : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p))
        volume :=
      (continuous_fst.aestronglyMeasurable).smul
        ((hΦ.measurable.indicator measurableSet_ball).comp hps.measurable).aestronglyMeasurable
    have hK : IntegrableOn (fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p))
        (Icc 0 r ×ˢ Icc (-π) π) := by
      refine Measure.integrableOn_of_bounded (M := r * |M|)
        ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) hmeas ?_
      refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
        (Eventually.of_forall fun p hp => ?_)
      rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
      refine mul_le_mul hp.1.2 ?_ (norm_nonneg _) hr.le
      simp only [Ψ, indicator]
      split_ifs with h
      · exact (hM _ (ball_subset_closedBall h)).trans (le_abs_self M)
      · simp
    refine hK.of_forall_diff_eq_zero ((measurableSet_Ioi).prod measurableSet_Ioo) ?_
    intro p ⟨hp, hpK⟩
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have hr' : r < p.1 := by
      by_contra h
      exact hpK ⟨⟨hp1.le, not_lt.1 h⟩, Ioo_subset_Icc_self hp.2⟩
    have : Complex.polarCoord.symm p ∉ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right, hn]; linarith
    change p.1 • (ball (0 : ℂ) r).indicator Φ (Complex.polarCoord.symm p) = 0
    rw [indicator_of_notMem this, smul_zero]

end Ball

end ArithCoh.Jorgenson.Gluing.CappedInputs
