module

public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpace
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# One-dimensional `H¹₀` approximation of mode profiles (gluing route, B6 density)

**`exists_smooth_profile`**: a `C¹` profile `h` on a neighbourhood of `[0, L]` with
`h(0) = h(L) = 0` is approximated, in `H¹(0, L)`, by smooth profiles `ψ` vanishing outside a
compact subinterval `[δ, L − δ]` of `(0, L)`.

Construction (no mollifier): approximate `h'` uniformly by a polynomial `P` (Weierstrass), cut it
off by a smooth bump `χ` (`= 1` on `[δ, L−δ]`, `0` off `(δ/2, L−δ/2)`), correct the mean by a fixed
bump `β`, and integrate: `ψ(t) = ∫₀ᵗ (χP − cβ/I)`. Since `∫₀ᴸ h' = 0`, the mean correction is
small, and only `0 ≤ χ ≤ 1` is used (no derivative bound on the cutoff).

`modeEnergy_le_of`: `modeEnergy ν 1 L g g' ≤ ½ ∫‖g'‖² + (ν²/2 + 1) ∫‖g‖²`.
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology
open Set Filter MeasureTheory intervalIntegral

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-- Splitting `[0, L]` into two edges of length `δ` and the middle `[δ, L − δ]`. -/
theorem integral_le_split {g : ℝ → ℝ} {L δ A a : ℝ} (hδ : 0 ≤ δ) (hδL : 2 * δ ≤ L)
    (hg : ContinuousOn g (Icc 0 L)) (hA : ∀ t ∈ Icc 0 L, g t ≤ A)
    (ha : ∀ t ∈ Icc δ (L - δ), g t ≤ a) :
    ∫ t in (0 : ℝ)..L, g t ≤ 2 * δ * A + (L - 2 * δ) * a := by
  have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L → IntervalIntegrable g volume u v := fun u v hu huv hv =>
    (hg.mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  rw [← integral_add_adjacent_intervals (hi 0 δ le_rfl hδ (by linarith))
      (hi δ L hδ (by linarith) le_rfl),
    ← integral_add_adjacent_intervals (hi δ (L - δ) hδ (by linarith) (by linarith))
      (hi (L - δ) L (by linarith) (by linarith) le_rfl)]
  have e1 : ∫ t in (0 : ℝ)..δ, g t ≤ ∫ _ in (0 : ℝ)..δ, A :=
    integral_mono_on hδ (hi 0 δ le_rfl hδ (by linarith)) intervalIntegral.intervalIntegrable_const
      fun t ht => hA t ⟨ht.1, by linarith [ht.2]⟩
  have e2 : ∫ t in δ..(L - δ), g t ≤ ∫ _ in δ..(L - δ), a :=
    integral_mono_on (by linarith) (hi δ (L - δ) hδ (by linarith) (by linarith))
      intervalIntegral.intervalIntegrable_const fun t ht => ha t ht
  have e3 : ∫ t in (L - δ)..L, g t ≤ ∫ _ in (L - δ)..L, A :=
    integral_mono_on (by linarith) (hi (L - δ) L (by linarith) (by linarith) le_rfl)
      intervalIntegral.intervalIntegrable_const fun t ht => hA t ⟨by linarith [ht.1], ht.2⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul] at e1 e2 e3
  nlinarith

/-- Complex Weierstrass approximation by a smooth (polynomial) function. -/
theorem exists_smooth_near {L : ℝ} {k : ℝ → ℂ} (hk : ContinuousOn k (Icc 0 L)) {η : ℝ}
    (hη : 0 < η) : ∃ P : ℝ → ℂ, ContDiff ℝ ∞ P ∧ ∀ t ∈ Icc 0 L, ‖P t - k t‖ < η := by
  obtain ⟨p₁, hp₁⟩ := exists_polynomial_near_of_continuousOn 0 L (fun t => (k t).re)
    (Complex.continuous_re.comp_continuousOn hk) (η / 2) (by positivity)
  obtain ⟨p₂, hp₂⟩ := exists_polynomial_near_of_continuousOn 0 L (fun t => (k t).im)
    (Complex.continuous_im.comp_continuousOn hk) (η / 2) (by positivity)
  refine ⟨fun t => ((p₁.eval t : ℝ) : ℂ) + ((p₂.eval t : ℝ) : ℂ) * Complex.I, ?_, fun t ht => ?_⟩
  · have c1 : ContDiff ℝ ∞ fun t : ℝ => ((p₁.eval t : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (by simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) p₁ ∞)
    have c2 : ContDiff ℝ ∞ fun t : ℝ => ((p₂.eval t : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (by simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) p₂ ∞)
    exact c1.add (c2.mul contDiff_const)
  · refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 := hp₁ t ht
    have h2 := hp₂ t ht
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im] at h1 h2 ⊢
    simp only [mul_zero, sub_zero, mul_one, zero_add, add_zero] at h1 h2 ⊢
    linarith

/-- `‖x − ν y‖² ≤ 2 ‖x‖² + 2 ν² ‖y‖²`. -/
theorem norm_sub_mul_sq_le (x y : ℂ) (ν : ℝ) :
    ‖x - (ν : ℂ) * y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ν ^ 2 * ‖y‖ ^ 2 := by
  have h1 := norm_sub_le x ((ν : ℂ) * y)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h0 := norm_nonneg (x - (ν : ℂ) * y)
  have h2 : ‖x - (ν : ℂ) * y‖ ^ 2 ≤ (‖x‖ + |ν| * ‖y‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (|ν| * ‖y‖) ^ 2 = ν ^ 2 * ‖y‖ ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (‖x‖ - |ν| * ‖y‖)]

/-- **Mode energy bound** by the `H¹` norm of the profile. -/
theorem modeEnergy_le_of {ν L : ℝ} (hL : 0 ≤ L) {g g' : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 L))
    (hg' : ContinuousOn g' (Icc 0 L)) :
    modeEnergy ν 1 L g g' ≤
      1 / 2 * (∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2) + (ν ^ 2 / 2 + 1) * ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2 := by
  unfold modeEnergy
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => (hf.mono (by rw [uIcc_of_le hL])).intervalIntegrable
  have c1 : ContinuousOn (fun t => ‖g' t - (ν : ℂ) * g t‖ ^ 2) (Icc 0 L) :=
    (hg'.sub (continuousOn_const.mul hg)).norm.pow 2
  have c2 : ContinuousOn (fun t => ‖g' t‖ ^ 2) (Icc 0 L) := hg'.norm.pow 2
  have c3 : ContinuousOn (fun t => ‖g t‖ ^ 2) (Icc 0 L) := hg.norm.pow 2
  have hm : ∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..L, (2 * ‖g' t‖ ^ 2 + 2 * ν ^ 2 * ‖g t‖ ^ 2) :=
    integral_mono_on hL (ii c1) (ii ((continuousOn_const.mul c2).add (continuousOn_const.mul c3)))
      fun t _ => norm_sub_mul_sq_le _ _ _
  have hsplit : ∫ t in (0 : ℝ)..L, (2 * ‖g' t‖ ^ 2 + 2 * ν ^ 2 * ‖g t‖ ^ 2) =
      2 * (∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2) + 2 * ν ^ 2 * ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2 := by
    rw [integral_add (f := fun t => 2 * ‖g' t‖ ^ 2) (g := fun t => 2 * ν ^ 2 * ‖g t‖ ^ 2)
      (ii (continuousOn_const.mul c2)) (ii (continuousOn_const.mul c3)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit] at hm
  set X := ∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2
  set A := ∫ t in (0 : ℝ)..L, ‖g' t‖ ^ 2
  set Y := ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2
  nlinarith

/-- **One-dimensional `H¹₀` approximation.** -/
theorem exists_smooth_profile {L a b : ℝ} (hL : 0 < L) (ha : a < 0) (hb : L < b) {h h' : ℝ → ℂ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t) (hc : ContinuousOn h' (Ioo a b)) (h0 : h 0 = 0)
    (h1 : h L = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ (∃ δ > 0, ∀ t, t ∉ Ioo δ (L - δ) → ψ t = 0) ∧
      ∫ t in (0 : ℝ)..L, ‖h t - ψ t‖ ^ 2 ≤ ε ∧
      ∫ t in (0 : ℝ)..L, ‖h' t - deriv ψ t‖ ^ 2 ≤ ε := by
  have hI0 : Icc 0 L ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hkc : ContinuousOn h' (Icc 0 L) := hc.mono hI0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hkc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hL.le⟩)
  set K₀ : ℝ := 2 * M + 1 with hK₀
  -- the fixed mean-correction bump
  let β : ContDiffBump (L / 2 : ℝ) := ⟨L / 8, L / 4, by positivity, by linarith⟩
  set I : ℝ := ∫ t in (0 : ℝ)..L, β t with hIdef
  have hβc : Continuous (β : ℝ → ℝ) := β.continuous
  have hI : L / 4 ≤ I := by
    have hb3 : ∀ t ∈ Icc 0 L, (Icc (3 * L / 8) (5 * L / 8)).indicator (fun _ => (1 : ℝ)) t ≤ β t := by
      intro t _
      by_cases ht : t ∈ Icc (3 * L / 8) (5 * L / 8)
      · rw [indicator_of_mem ht, β.one_of_mem_closedBall]
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> simp only [β] <;> linarith [ht.1, ht.2]
      · rw [indicator_of_notMem ht]; exact β.nonneg
    have := integral_le_split (g := fun t => -(β t)) (L := L) (δ := 3 * L / 8) (A := 0) (a := -1)
      (by positivity) (by linarith) hβc.neg.continuousOn (fun t _ => by simp [β.nonneg])
      (fun t ht => by
        have := hb3 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem (show t ∈ Icc (3 * L / 8) (5 * L / 8) from
          ⟨ht.1, by linarith [ht.2]⟩)] at this
        show -(β t) ≤ -1
        linarith)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hIpos : 0 < I := by linarith
  -- the bound functions
  set Cc : ℝ → ℝ := fun r => 2 * r * K₀ + L * r with hCc
  set B₁ : ℝ → ℝ := fun r => 2 * r * (K₀ + Cc r / I) + L * (r + Cc r / I) with hB₁
  set B₂ : ℝ → ℝ := fun r => 2 * r * (K₀ + Cc r / I) ^ 2 + L * (r + Cc r / I) ^ 2 with hB₂
  set F : ℝ → ℝ := fun r => L * B₁ r ^ 2 + B₂ r with hF
  have hFc : Continuous F := by simp only [hF, hB₁, hB₂, hCc]; fun_prop
  have hF0 : F 0 = 0 := by simp [hF, hB₁, hB₂, hCc]
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), F r < ε ∧ r ∈ Ioo 0 (min 1 (L / 4)) := by
    refine (((hFc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [hF0]; exact hε))).and ?_
    exact Ioo_mem_nhdsGT (by positivity)
  obtain ⟨r, hrF, hr0, hr1⟩ := hev.exists
  have hr1' : r < 1 := lt_of_lt_of_le hr1 (min_le_left _ _)
  have hrL : r < L / 4 := lt_of_lt_of_le hr1 (min_le_right _ _)
  -- polynomial approximation of `h'`
  obtain ⟨P, hPs, hP⟩ := exists_smooth_near hkc hr0
  have hPc : Continuous P := hPs.continuous
  -- the cutoff
  let χ : ContDiffBump (L / 2 : ℝ) := ⟨L / 2 - r, L / 2 - r / 2, by linarith, by linarith⟩
  have hχc : Continuous (χ : ℝ → ℝ) := χ.continuous
  have hχ1 : ∀ t ∈ Icc r (L - r), χ t = 1 := fun t ht => χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [χ] <;> linarith [ht.1, ht.2])
  have hχ0 : ∀ t, t ∉ Ioo (r / 2) (L - r / 2) → χ t = 0 := fun t ht => χ.zero_of_le_dist (by
    rw [Real.dist_eq]
    simp only [χ]
    rcases not_and_or.mp ht with h | h
    · push_neg at h; rw [abs_of_neg (by linarith)]; linarith
    · push_neg at h; rw [abs_of_nonneg (by linarith)]; linarith)
  have hβ0 : ∀ t, t ∉ Ioo (r / 2) (L - r / 2) → β t = 0 := fun t ht => β.zero_of_le_dist (by
    rw [Real.dist_eq]
    simp only [β]
    rcases not_and_or.mp ht with h | h
    · push_neg at h; rw [abs_of_neg (by linarith)]; linarith
    · push_neg at h; rw [abs_of_nonneg (by linarith)]; linarith)
  -- the corrected derivative
  set c : ℂ := ∫ t in (0 : ℝ)..L, (χ t : ℂ) * P t with hc_def
  set φ : ℝ → ℂ := fun t => (χ t : ℂ) * P t - c / I * (β t : ℂ) with hφ
  have hφc : Continuous φ :=
    ((Complex.continuous_ofReal.comp hχc).mul hPc).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp hβc))
  have hφs : ContDiff ℝ ∞ φ :=
    ((Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hPs).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp β.contDiff))
  have hφ0 : ∀ t, t ∉ Ioo (r / 2) (L - r / 2) → φ t = 0 := fun t ht => by
    simp only [hφ, hχ0 t ht, hβ0 t ht]; simp
  have hintβ : ∫ t in (0 : ℝ)..L, (β t : ℂ) = (I : ℂ) := intervalIntegral.integral_ofReal
  have hφint : ∫ t in (0 : ℝ)..L, φ t = 0 := by
    simp only [hφ]
    rw [integral_sub (f := fun t => (χ t : ℂ) * P t) (g := fun t => c / I * (β t : ℂ))
      (((Complex.continuous_ofReal.comp hχc).mul hPc).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_ofReal.comp hβc)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hintβ, ← hc_def]
    have : (I : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hIpos.ne'
    field_simp
    ring
  -- `∫₀ᴸ h' = 0`
  have hkint : ∀ t ∈ Icc 0 L, ∫ x in (0 : ℝ)..t, h' x = h t := fun t ht => by
    rw [integral_eq_sub_of_hasDerivAt (fun x hx => hd x (hI0 (by
        rw [uIcc_of_le ht.1] at hx; exact ⟨hx.1, hx.2.trans ht.2⟩)))
      ((hkc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable),
      h0, sub_zero]
  have hk0 : ∫ x in (0 : ℝ)..L, h' x = 0 := by rw [hkint L ⟨hL.le, le_rfl⟩, h1]
  -- bounds on `χP − h'`
  have hP' : ∀ t ∈ Icc 0 L, ‖P t‖ ≤ M + 1 := fun t ht => by
    have := norm_le_insert' (P t) (h' t)
    have h2 := hP t ht
    have h3 := hM t ht
    calc ‖P t‖ ≤ ‖h' t‖ + ‖P t - h' t‖ := by
          calc ‖P t‖ = ‖h' t + (P t - h' t)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
      _ ≤ M + 1 := by linarith
  have hχP : ContinuousOn (fun t => ‖(χ t : ℂ) * P t - h' t‖) (Icc 0 L) :=
    (((Complex.continuous_ofReal.comp hχc).mul hPc).continuousOn.sub hkc).norm
  have hχPA : ∀ t ∈ Icc 0 L, ‖(χ t : ℂ) * P t - h' t‖ ≤ K₀ := fun t ht => by
    calc ‖(χ t : ℂ) * P t - h' t‖ ≤ ‖(χ t : ℂ) * P t‖ + ‖h' t‖ := norm_sub_le _ _
      _ ≤ 1 * (M + 1) + M := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
          gcongr
          · exact χ.le_one
          · exact hP' t ht
          · exact hM t ht
      _ = K₀ := by rw [hK₀]; ring
  have hχPa : ∀ t ∈ Icc r (L - r), ‖(χ t : ℂ) * P t - h' t‖ ≤ r := fun t ht => by
    rw [hχ1 t ht, Complex.ofReal_one, one_mul]
    exact (hP t ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
  have hcb : ‖c‖ ≤ Cc r := by
    have e : c = ∫ t in (0 : ℝ)..L, ((χ t : ℂ) * P t - h' t) := by
      rw [integral_sub (f := fun t => (χ t : ℂ) * P t) (g := h')
        (((Complex.continuous_ofReal.comp hχc).mul hPc).intervalIntegrable _ _)
        ((hkc.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable), hk0, sub_zero]
    rw [e]
    refine (intervalIntegral.norm_integral_le_integral_norm hL.le).trans ?_
    have := integral_le_split hr0.le (by linarith) hχP hχPA hχPa
    simp only [hCc]
    nlinarith
  have hcI : ‖c / I‖ ≤ Cc r / I := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hIpos]
    exact div_le_div_of_nonneg_right hcb hIpos.le
  -- bounds on `φ − h'`
  have hφk : ContinuousOn (fun t => ‖φ t - h' t‖) (Icc 0 L) :=
    (hφc.continuousOn.sub hkc).norm
  have hφe : ∀ t ∈ Icc 0 L, ‖φ t - h' t‖ ≤ ‖(χ t : ℂ) * P t - h' t‖ + Cc r / I := fun t _ => by
    have e : φ t - h' t = ((χ t : ℂ) * P t - h' t) - c / I * (β t : ℂ) := by simp only [hφ]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
    calc ‖c / I‖ * β t ≤ ‖c / I‖ * 1 := mul_le_mul_of_nonneg_left β.le_one (norm_nonneg _)
      _ ≤ Cc r / I := by rw [mul_one]; exact hcI
  have hL1 : ∫ t in (0 : ℝ)..L, ‖φ t - h' t‖ ≤ B₁ r := by
    have := integral_le_split hr0.le (by linarith) hφk
      (fun t ht => (hφe t ht).trans (add_le_add (hχPA t ht) le_rfl))
      (fun t ht => (hφe t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans
        (add_le_add (hχPa t ht) le_rfl))
    have hCI : 0 ≤ Cc r / I := div_nonneg (by simp only [hCc]; positivity) hIpos.le
    simp only [hB₁]
    nlinarith
  have hL2 : ∫ t in (0 : ℝ)..L, ‖φ t - h' t‖ ^ 2 ≤ B₂ r := by
    have hCI : 0 ≤ Cc r / I := div_nonneg (by simp only [hCc]; positivity) hIpos.le
    have := integral_le_split (g := fun t => ‖φ t - h' t‖ ^ 2) hr0.le (by linarith) (hφk.pow 2)
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _)
        ((hφe t ht).trans (add_le_add (hχPA t ht) le_rfl)) 2)
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _)
        ((hφe t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans
          (add_le_add (hχPa t ht) le_rfl)) 2)
    simp only [hB₂]
    have : 0 ≤ (r + Cc r / I) ^ 2 := sq_nonneg _
    nlinarith
  -- the profile
  set ψ : ℝ → ℂ := fun t => ∫ x in (0 : ℝ)..t, φ x with hψ
  have hψd : ∀ t, HasDerivAt ψ (φ t) t := fun t => (hφc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hdψ : deriv ψ = φ := funext fun t => (hψd t).deriv
  refine ⟨ψ, ?_, ⟨r / 2, by positivity, fun t ht => ?_⟩, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv, hdψ]
    exact ⟨fun t => (hψd t).differentiableAt, hφs⟩
  · rcases not_and_or.mp ht with h | h
    · push_neg at h
      show ∫ x in (0 : ℝ)..t, φ x = 0
      rw [integral_congr (g := fun _ => (0 : ℂ)) fun x hx => hφ0 x fun hx' => by
        rcases Set.mem_uIcc.mp hx with hx | hx
        · linarith [hx'.1, hx.2]
        · linarith [hx'.1, hx.2, show (0 : ℝ) ≤ r / 2 by positivity]]
      simp
    · push_neg at h
      show ∫ x in (0 : ℝ)..t, φ x = 0
      rw [← integral_add_adjacent_intervals (b := L) (hφc.intervalIntegrable _ _)
        (hφc.intervalIntegrable _ _), hφint, zero_add,
        integral_congr (g := fun _ => (0 : ℂ)) fun x hx => hφ0 x fun hx' => by
          rcases Set.mem_uIcc.mp hx with hx | hx
          · linarith [hx'.2, hx.1]
          · linarith [hx'.2, hx.1]]
      simp
  · have hpt : ∀ t ∈ Icc 0 L, ‖h t - ψ t‖ ≤ B₁ r := fun t ht => by
      have e : h t - ψ t = ∫ x in (0 : ℝ)..t, (h' x - φ x) := by
        rw [integral_sub (f := h') (g := φ) ((hkc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable)
          (hφc.intervalIntegrable _ _), hkint t ht]
      rw [e]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine le_trans ?_ hL1
      refine integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun x => norm_nonneg _)
        ?_ |>.trans_eq' ?_
      · exact (hφk.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
      · exact integral_congr fun x _ => by rw [norm_sub_rev]
    have hcont : ContinuousOn (fun t => ‖h t - ψ t‖ ^ 2) (Icc 0 L) :=
      (((show ContinuousOn h (Ioo a b) from
        fun t ht => (hd t ht).continuousAt.continuousWithinAt).mono hI0).sub
        (fun t _ => (hψd t).continuousAt.continuousWithinAt)).norm.pow 2
    have := integral_mono_on hL.le ((hcont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable)
      (intervalIntegral.intervalIntegrable_const (μ := volume) (c := B₁ r ^ 2))
      fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hpt t ht) 2
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    have hB₂ : 0 ≤ B₂ r := by simp only [hB₂]; positivity
    have : F r = L * B₁ r ^ 2 + B₂ r := rfl
    linarith
  · rw [hdψ]
    have e : ∫ t in (0 : ℝ)..L, ‖h' t - φ t‖ ^ 2 = ∫ t in (0 : ℝ)..L, ‖φ t - h' t‖ ^ 2 :=
      integral_congr fun t _ => by rw [norm_sub_rev]
    rw [e]
    have hB : 0 ≤ L * B₁ r ^ 2 := by positivity
    have : F r = L * B₁ r ^ 2 + B₂ r := rfl
    linarith

end ArithCoh.Jorgenson.Gluing.CollarDtN
