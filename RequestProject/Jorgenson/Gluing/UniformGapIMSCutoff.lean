module

public import RequestProject.Archimedean.ChartWirtinger
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Logarithmic IMS cutoffs on an annulus (T6, (i), R1: the explicit cutoffs)

For `s₁ < s₄ < 0` and `d = (s₄ − s₁)/3`, the radial profile
`φ(z) = T((log|z| − s₁)/d) · T((s₄ − log|z|)/d)` (`T = Real.smoothTransition`) is smooth on `ℂ`,
vanishes unless `e^{s₁} < |z| < e^{s₄}`, and `|dφ(z)| ≤ (2M/d)/|z|` with `M = sup |T'|`.
The cutoffs `a = sin(πφ/2)`, `b = 1 − cos(πφ/2)` satisfy `a² + (1 − b)² = 1` and
`|∂̄a|² + |∂̄b|² ≤ (2π² M²/d²) |z|⁻²` (**`logCut_bound`**): the IMS error in the flat cylinder metric
`|dz|²/|z|²` is `O(1/ℓ²)`, `ℓ = s₄ − s₁` the collar length.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Real
open Set Filter

namespace ArithCoh.Jorgenson.Gluing.UniformGap

/-! ### A bound for `T'` -/

theorem smoothTransition_deriv_eq_zero {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  rcases not_and_or.mp hx with h | h
  · push_neg at h
    have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [this.deriv_eq, deriv_const]
  · push_neg at h
    have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [this.deriv_eq, deriv_const]

theorem exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hc.continuousOn
  refine ⟨|M|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (le_abs_self _)
  · rw [smoothTransition_deriv_eq_zero hx, abs_zero]; exact abs_nonneg _

/-- The fixed bound `M = sup |T'|`. -/
def tBound : ℝ := Classical.choose exists_smoothTransition_deriv_bound

theorem tBound_nonneg : 0 ≤ tBound := (Classical.choose_spec exists_smoothTransition_deriv_bound).1

theorem abs_deriv_smoothTransition_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ tBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).2 x

/-! ### The profile on the line -/

/-- The plateau profile `g(s) = T((s − s₁)/d) T((s₄ − s)/d)`. -/
def logProfile (s₁ s₄ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - s₁) / ((s₄ - s₁) / 3)) *
    Real.smoothTransition ((s₄ - s) / ((s₄ - s₁) / 3))

theorem contDiff_logProfile (s₁ s₄ : ℝ) : ContDiff ℝ ∞ (logProfile s₁ s₄) := by
  unfold logProfile
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hT.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (hT.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem logProfile_nonneg (s₁ s₄ s : ℝ) : 0 ≤ logProfile s₁ s₄ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem logProfile_eq_zero {s₁ s₄ s : ℝ} (h : s₁ < s₄) (hs : s ≤ s₁ ∨ s₄ ≤ s) :
    logProfile s₁ s₄ s = 0 := by
  have hd : 0 < (s₄ - s₁) / 3 := by linarith
  unfold logProfile
  rcases hs with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
      zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := ((s₄ - s) / ((s₄ - s₁) / 3)))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le), mul_zero]

theorem abs_deriv_logProfile_le {s₁ s₄ : ℝ} (h : s₁ < s₄) (s : ℝ) :
    |deriv (logProfile s₁ s₄) s| ≤ 2 * tBound / ((s₄ - s₁) / 3) := by
  set d := (s₄ - s₁) / 3
  have hd : 0 < d := by simp only [d]; linarith
  have hd0 : d ≠ 0 := hd.ne'
  have hT : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s => (s - s₁) / d) (1 / d) s := by
    simpa using ((hasDerivAt_id s).sub_const s₁).div_const d
  have h2 : HasDerivAt (fun s => (s₄ - s) / d) (-1 / d) s := by
    simpa using ((hasDerivAt_id s).const_sub s₄).div_const d
  have hA := (hT _).hasDerivAt.comp s h1
  have hB := (hT _).hasDerivAt.comp s h2
  have hP := hA.mul hB
  have e0 : deriv (logProfile s₁ s₄) s =
      deriv Real.smoothTransition ((s - s₁) / d) * (1 / d) * Real.smoothTransition ((s₄ - s) / d) +
        Real.smoothTransition ((s - s₁) / d) *
          (deriv Real.smoothTransition ((s₄ - s) / d) * (-1 / d)) := hP.deriv
  rw [e0]
  set u := deriv Real.smoothTransition ((s - s₁) / d)
  set v := deriv Real.smoothTransition ((s₄ - s) / d)
  set p := Real.smoothTransition ((s - s₁) / d)
  set q := Real.smoothTransition ((s₄ - s) / d)
  have hu := abs_deriv_smoothTransition_le ((s - s₁) / d)
  have hv := abs_deriv_smoothTransition_le ((s₄ - s) / d)
  have hp0 := Real.smoothTransition.nonneg ((s - s₁) / d)
  have hp1 := Real.smoothTransition.le_one ((s - s₁) / d)
  have hq0 := Real.smoothTransition.nonneg ((s₄ - s) / d)
  have hq1 := Real.smoothTransition.le_one ((s₄ - s) / d)
  have e : u * (1 / d) * q + p * (v * (-1 / d)) = (u * q - p * v) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd, div_le_div_iff_of_pos_right hd]
  calc |u * q - p * v| ≤ |u| * |q| + |p| * |v| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ tBound * 1 + 1 * tBound := by
        rw [abs_of_nonneg hq0, abs_of_nonneg hp0]
        have := tBound_nonneg
        gcongr
    _ = 2 * tBound := by ring

/-! ### The radial cutoffs on `ℂ` -/

/-- The radial plateau `φ(z) = g(log|z|)`. -/
def logPhi (s₁ s₄ : ℝ) (z : ℂ) : ℝ := logProfile s₁ s₄ (Real.log ‖z‖)

/-- The localizing cutoff `a = sin(πφ/2)`. -/
def logCutA (s₁ s₄ : ℝ) (z : ℂ) : ℝ := Real.sin (π / 2 * logPhi s₁ s₄ z)

/-- The complementary cutoff `b = 1 − cos(πφ/2)`. -/
def logCutB (s₁ s₄ : ℝ) (z : ℂ) : ℝ := 1 - Real.cos (π / 2 * logPhi s₁ s₄ z)

/-- The IMS error constant `2 (π/2 · 2M/d)²`, `d = (s₄ − s₁)/3`. -/
def logCutEps (s₁ s₄ : ℝ) : ℝ := 2 * (π / 2 * (2 * tBound / ((s₄ - s₁) / 3))) ^ 2

theorem logCutEps_nonneg (s₁ s₄ : ℝ) : 0 ≤ logCutEps s₁ s₄ := by unfold logCutEps; positivity

theorem logCut_sum (s₁ s₄ : ℝ) (z : ℂ) :
    logCutA s₁ s₄ z ^ 2 + (1 - logCutB s₁ s₄ z) ^ 2 = 1 := by
  simp only [logCutA, logCutB, sub_sub_cancel, Real.sin_sq_add_cos_sq]

variable {s₁ s₄ : ℝ}

theorem logPhi_eq_zero_of_lt (h : s₁ < s₄) (h4 : s₄ < 0) {z : ℂ} (hz : ‖z‖ < Real.exp s₁) :
    logPhi s₁ s₄ z = 0 := by
  unfold logPhi
  by_cases h0 : z = 0
  · subst h0
    rw [norm_zero, Real.log_zero]
    exact logProfile_eq_zero h (Or.inr h4.le)
  · refine logProfile_eq_zero h (Or.inl ?_)
    have := Real.log_lt_log (norm_pos_iff.mpr h0) hz
    rw [Real.log_exp] at this
    exact this.le

theorem logPhi_eq_zero_of_gt (h : s₁ < s₄) {z : ℂ} (hz : Real.exp s₄ < ‖z‖) :
    logPhi s₁ s₄ z = 0 := by
  unfold logPhi
  refine logProfile_eq_zero h (Or.inr ?_)
  have := Real.log_lt_log (Real.exp_pos _) hz
  rw [Real.log_exp] at this
  exact this.le

theorem mem_of_logPhi_ne_zero (h : s₁ < s₄) (h4 : s₄ < 0) {z : ℂ} (hz : logPhi s₁ s₄ z ≠ 0) :
    Real.exp s₁ ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp s₄ := by
  constructor
  · by_contra hc; exact hz (logPhi_eq_zero_of_lt h h4 (not_le.mp hc))
  · by_contra hc; exact hz (logPhi_eq_zero_of_gt h (not_le.mp hc))

theorem contDiff_logPhi (h : s₁ < s₄) (h4 : s₄ < 0) : ContDiff ℝ ∞ (logPhi s₁ s₄) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have : logPhi s₁ s₄ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos s₁)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact logPhi_eq_zero_of_lt h h4 hw
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact (contDiff_logProfile s₁ s₄).contDiffAt.comp z
      ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz)).comp z (contDiffAt_norm ℝ hz))

theorem contDiff_logCutA (h : s₁ < s₄) (h4 : s₄ < 0) : ContDiff ℝ ∞ (logCutA s₁ s₄) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_logPhi h h4))

theorem contDiff_logCutB (h : s₁ < s₄) (h4 : s₄ < 0) : ContDiff ℝ ∞ (logCutB s₁ s₄) :=
  contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_logPhi h h4)))

/-- The closed annulus `e^{s₁} ≤ |z| ≤ e^{s₄}`. -/
def logAnn (s₁ s₄ : ℝ) : Set ℂ := {z | Real.exp s₁ ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp s₄}

theorem isClosed_logAnn : IsClosed (logAnn s₁ s₄) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem isCompact_logAnn : IsCompact (logAnn s₁ s₄) :=
  (isCompact_closedBall (0 : ℂ) (Real.exp s₄)).of_isClosed_subset isClosed_logAnn
    fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2

theorem tsupport_logCutA_subset (h : s₁ < s₄) (h4 : s₄ < 0) :
    tsupport (logCutA s₁ s₄) ⊆ logAnn s₁ s₄ := by
  refine closure_minimal (fun z hz => mem_of_logPhi_ne_zero h h4 fun h0 => hz ?_) isClosed_logAnn
  simp [logCutA, h0]

theorem tsupport_logCutB_subset (h : s₁ < s₄) (h4 : s₄ < 0) :
    tsupport (logCutB s₁ s₄) ⊆ logAnn s₁ s₄ := by
  refine closure_minimal (fun z hz => mem_of_logPhi_ne_zero h h4 fun h0 => hz ?_) isClosed_logAnn
  simp [logCutB, h0]

theorem hasCompactSupport_logCutA (h : s₁ < s₄) (h4 : s₄ < 0) :
    HasCompactSupport (logCutA s₁ s₄) :=
  isCompact_logAnn.of_isClosed_subset (isClosed_tsupport _) (tsupport_logCutA_subset h h4)

theorem hasCompactSupport_logCutB (h : s₁ < s₄) (h4 : s₄ < 0) :
    HasCompactSupport (logCutB s₁ s₄) :=
  isCompact_logAnn.of_isClosed_subset (isClosed_tsupport _) (tsupport_logCutB_subset h h4)

/-! ### The derivative bound -/

theorem norm_localDbar_ofReal_le {F : ℂ → ℝ} {z : ℂ} {L : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F L z) :
    ‖ArithCoh.Archimedean.localDbar (fun w => (F w : ℂ)) z‖ ≤ ‖L‖ := by
  have h' : HasFDerivAt (fun w => (F w : ℂ)) (Complex.ofRealCLM.comp L) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hF
  simp only [ArithCoh.Archimedean.localDbar, h'.fderiv, ArithCoh.Archimedean.dbarCoefficient_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have h1 : |L 1| ≤ ‖L‖ := by simpa using L.le_opNorm 1
  have h2 : |L Complex.I| ≤ ‖L‖ := by simpa using L.le_opNorm Complex.I
  rw [norm_mul]
  calc ‖(2 : ℂ)⁻¹‖ * ‖(L 1 : ℂ) + Complex.I * (L Complex.I : ℂ)‖
      ≤ 2⁻¹ * (|L 1| + |L Complex.I|) := by
        rw [norm_inv, Complex.norm_two]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖L‖ := by linarith

theorem hasFDerivAt_logPhi {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (logPhi s₁ s₄)
      (deriv (logProfile s₁ s₄) (Real.log ‖z‖) • (‖z‖⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z)) z := by
  have hn : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) z) z :=
    ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hl := (Real.hasDerivAt_log (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z hn
  have hg : HasDerivAt (logProfile s₁ s₄) (deriv (logProfile s₁ s₄) (Real.log ‖z‖))
      (Real.log ‖z‖) :=
    (((contDiff_logProfile s₁ s₄).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      one_ne_zero _).hasDerivAt
  exact hg.comp_hasFDerivAt z hl

theorem norm_fderiv_logPhi_le (h : s₁ < s₄) {z : ℂ} (hz : z ≠ 0) :
    ‖deriv (logProfile s₁ s₄) (Real.log ‖z‖) • (‖z‖⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z)‖ ≤
      2 * tBound / ((s₄ - s₁) / 3) * ‖z‖⁻¹ := by
  have hD : ‖fderiv ℝ (fun w : ℂ => ‖w‖) z‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (f := fun w : ℂ => ‖w‖) (x₀ := z)
      lipschitzWith_one_norm
  rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_inv, norm_norm]
  have := abs_deriv_logProfile_le h (Real.log ‖z‖)
  have hz' : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  calc |deriv (logProfile s₁ s₄) (Real.log ‖z‖)| * (‖z‖⁻¹ * ‖fderiv ℝ (fun w : ℂ => ‖w‖) z‖)
      ≤ (2 * tBound / ((s₄ - s₁) / 3)) * (‖z‖⁻¹ * 1) :=
        mul_le_mul this (mul_le_mul_of_nonneg_left hD hz'.le)
          (mul_nonneg hz'.le (norm_nonneg _)) ((abs_nonneg _).trans this)
    _ = _ := by ring

/-- **The IMS derivative bound**: `|∂̄a|² + |∂̄b|² ≤ ε |z|⁻²`, `ε = logCutEps s₁ s₄`. -/
theorem logCut_bound (h : s₁ < s₄) {z : ℂ} (hz : z ≠ 0) :
    Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (logCutA s₁ s₄ v : ℂ)) z) +
      Complex.normSq (ArithCoh.Archimedean.localDbar (fun v => (logCutB s₁ s₄ v : ℂ)) z) ≤
      logCutEps s₁ s₄ * (‖z‖ ^ 2)⁻¹ := by
  set Lφ := deriv (logProfile s₁ s₄) (Real.log ‖z‖) • (‖z‖⁻¹ • fderiv ℝ (fun w : ℂ => ‖w‖) z)
  have hφ : HasFDerivAt (logPhi s₁ s₄) Lφ z := hasFDerivAt_logPhi hz
  have hφ' := hφ.const_mul (π / 2)
  have hA : HasFDerivAt (logCutA s₁ s₄)
      (Real.cos (π / 2 * logPhi s₁ s₄ z) • ((π / 2) • Lφ)) z :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt z hφ'
  have hB : HasFDerivAt (logCutB s₁ s₄)
      (0 - (-Real.sin (π / 2 * logPhi s₁ s₄ z)) • ((π / 2) • Lφ)) z :=
    (hasFDerivAt_const (1 : ℝ) z).sub ((Real.hasDerivAt_cos _).comp_hasFDerivAt z hφ')
  have hLφ := norm_fderiv_logPhi_le h hz
  set K := 2 * tBound / ((s₄ - s₁) / 3) * ‖z‖⁻¹
  have hK : 0 ≤ K := by
    have := tBound_nonneg
    have : 0 < (s₄ - s₁) / 3 := by linarith
    positivity
  have hpi : 0 ≤ π / 2 := by positivity
  have bA : ‖ArithCoh.Archimedean.localDbar (fun v => (logCutA s₁ s₄ v : ℂ)) z‖ ≤ π / 2 * K := by
    refine (norm_localDbar_ofReal_le hA).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpi]
    have := Real.abs_cos_le_one (π / 2 * logPhi s₁ s₄ z)
    calc _ ≤ 1 * (π / 2 * K) := by gcongr
      _ = _ := one_mul _
  have bB : ‖ArithCoh.Archimedean.localDbar (fun v => (logCutB s₁ s₄ v : ℂ)) z‖ ≤ π / 2 * K := by
    refine (norm_localDbar_ofReal_le hB).trans ?_
    rw [zero_sub, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hpi]
    have := Real.abs_sin_le_one (π / 2 * logPhi s₁ s₄ z)
    calc _ ≤ 1 * (π / 2 * K) := by gcongr
      _ = _ := one_mul _
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have e : logCutEps s₁ s₄ * (‖z‖ ^ 2)⁻¹ = 2 * (π / 2 * K) ^ 2 := by
    simp only [logCutEps, K]; ring
  rw [e]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) bA 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) bB 2
  linarith

end ArithCoh.Jorgenson.Gluing.UniformGap
