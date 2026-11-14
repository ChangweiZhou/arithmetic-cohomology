module

public import RequestProject.Jorgenson.Gluing.NeckTraceMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Surjectivity of the circle trace and the concrete Krein form (gluing route, item B4b, part 4)

Right inverse of the trace by explicit cut-off half-cylinder-type extensions. For a boundary
datum `φ ∈ ℓ²(ℤ)` and each frequency `n` put `kₙ = max(1, |n|)`, a fixed bump `β`
(`β(0) = 1`) and the chart test function
  `uₙ(e^{s+iθ}) = cₙ β(kₙ (s − log r₀)) e^{inθ}`,  `cₙ = φₙ / factor n`,
supported in the collar annulus (`modeFun`). Its trace is `φₙ eₙ`. In the flat coordinates
`∂_s + i∂_θ = 2 z̄ ∂_z̄` (`twice_conj_mul_localDbar_modeFun`), and Parseval in `θ`
(`integral_norm_sq_trigPoly`) plus `dz = e^{2s} ds dθ` (`integral_cyl_eq`) give, for every finite
`S`, the orthogonality bound
  `‖Σ_{n∈S} graph(uₙ)‖² ≤ C Σ_{n∈S} |φₙ|²`
(`norm_sq_extension_le`): the energy of the `n`-th profile is `≲ kₙ |cₙ|² ≲ |φₙ|²`, the scaling
`β(k ·)` playing the role of the decaying profile `e^{-k|s|}` of `halfCylinder_extension_energy`.
Hence the extension series converges in the completed graph and its trace is `φ`
(`traceGraph_surjective`).

Finally `neckTraceReal` (realified trace `Realify G →L[ℝ] CircleTraceSpace`), its surjectivity,
and the concrete AtlasPort closed form `neckClosedForm := atlasClosedForm 𝔛 P A H γ hγ`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology InnerProductSpace ENNReal Real Distributions
open Set MeasureTheory Filter ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.NeckTrace

open KreinAtlas

/-! ### Trigonometric polynomials -/

/-- `e^{inθ}`. -/
def emode (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n : ℂ) * θ * Complex.I)

theorem continuous_emode (n : ℤ) : Continuous (emode n) := by
  unfold emode; fun_prop

theorem norm_emode (n : ℤ) (θ : ℝ) : ‖emode n θ‖ = 1 := by
  rw [emode, show (n : ℂ) * θ * Complex.I = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem fchar_mul_emode (m n : ℤ) (θ : ℝ) :
    fchar m θ * emode n θ = Complex.exp (((n - m : ℤ) : ℂ) * Complex.I * θ) := by
  rw [fchar_eq, emode, ← Complex.exp_add]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp
  ring

theorem fourierCoeffOn_emode (n m : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (emode n) m = if m = n then 1 else 0 := by
  rw [fourierCoeffOn_eq]
  simp only [smul_eq_mul, fchar_mul_emode]
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    have : (π - -π) ≠ 0 := by linarith [Real.pi_pos]
    rw [smul_smul, one_div_mul_cancel this, one_smul]
  · have hk : ((n - m : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))) Complex.I_ne_zero
    rw [integral_exp_mul_complex hk]
    have he : Complex.exp (((n - m : ℤ) : ℂ) * Complex.I * π) =
        Complex.exp (((n - m : ℤ) : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
      rw [show ((n - m : ℤ) : ℂ) * Complex.I * π =
          ((n - m : ℤ) : ℂ) * Complex.I * ((-π : ℝ) : ℂ) + ((n - m : ℤ) : ℂ) * (2 * π * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he, sub_self, zero_div, smul_zero]

/-- A trigonometric polynomial. -/
def trigPoly (S : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ := ∑ n ∈ S, a n * emode n θ

theorem continuous_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) : Continuous (trigPoly S a) := by
  unfold trigPoly
  exact continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_emode n)

theorem fourierCoeffOn_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) (m : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (trigPoly S a) m = if m ∈ S then a m else 0 := by
  rw [fourierCoeffOn_eq]
  unfold trigPoly
  simp only [Finset.smul_sum]
  rw [intervalIntegral.integral_finset_sum (f := fun n θ => fchar m θ • (a n * emode n θ)) (fun n _ =>
    ((continuous_fchar m).smul (continuous_const.mul (continuous_emode n))).intervalIntegrable _ _),
    Finset.smul_sum]
  have : ∀ n ∈ S, (1 / (π - -π)) • ∫ θ in -π..π, fchar m θ • (a n * emode n θ) =
      a n * (if m = n then 1 else 0) := by
    intro n _
    rw [← fourierCoeffOn_emode, ← fourierCoeffOn_const_mul', fourierCoeffOn_eq]
  rw [Finset.sum_congr rfl this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

/-- **Parseval for trigonometric polynomials.** -/
theorem integral_norm_sq_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) :
    ∫ θ in -π..π, ‖trigPoly S a θ‖ ^ 2 = 2 * π * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have h := hasSum_sq_fourierCoeffOn' (continuous_trigPoly S a)
  simp only [fourierCoeffOn_trigPoly] at h
  have h2 : HasSum (fun m : ℤ => ‖if m ∈ S then a m else 0‖ ^ 2)
      (∑ m ∈ S, ‖if m ∈ S then a m else 0‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero (fun m hm => by simp [hm])
  rw [Finset.sum_congr rfl (fun m hm => by simp [hm] :
    ∀ m ∈ S, ‖if m ∈ S then a m else 0‖ ^ 2 = ‖a m‖ ^ 2)] at h2
  have := h.unique h2
  have hpi : (2 * π) ≠ 0 := by positivity
  field_simp at this
  linarith

/-! ### Separated modes on an annulus -/

/-- The separated mode `p(log|z|) (z/|z|)^n` (zero at the origin). -/
def modeFun (p : ℝ → ℂ) (n : ℤ) (z : ℂ) : ℂ := by
  classical
  exact if z = 0 then 0 else p (Real.log ‖z‖) * (z / (‖z‖ : ℂ)) ^ n

theorem modeFun_of_ne {p : ℝ → ℂ} {n : ℤ} {z : ℂ} (hz : z ≠ 0) :
    modeFun p n z = p (Real.log ‖z‖) * (z / (‖z‖ : ℂ)) ^ n := by
  classical
  exact if_neg hz

theorem modeFun_cyl (p : ℝ → ℂ) (n : ℤ) (s θ : ℝ) :
    modeFun p n (cyl s θ) = p s * emode n θ := by
  rw [modeFun_of_ne (cyl_ne_zero s θ), norm_cyl, Real.log_exp]
  congr 1
  rw [cyl, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'), emode,
    mul_assoc, Complex.exp_int_mul]

theorem contDiffAt_unit_zpow (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ n) z := by
  have hq : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) z := by
    have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖ : ℝ) : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.contDiffAt).comp z (contDiffAt_norm ℝ hz)
    simp_rw [div_eq_mul_inv]
    exact contDiffAt_id.mul (hn.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
  have hq0 : z / (‖z‖ : ℂ) ≠ 0 :=
    div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simp only [zpow_natCast]
    exact hq.pow k
  · simp only [zpow_neg, zpow_natCast]
    exact (hq.pow k).inv (pow_ne_zero k hq0)

theorem modeFun_eq_zero_of_profile {p : ℝ → ℂ} {n : ℤ} {z : ℂ} (hp : p (Real.log ‖z‖) = 0) :
    modeFun p n z = 0 := by
  by_cases hz : z = 0
  · classical simp [modeFun, hz]
  · rw [modeFun_of_ne hz, hp, zero_mul]

theorem support_modeFun_subset {p : ℝ → ℂ} {n : ℤ} {a b : ℝ} (hp : tsupport p ⊆ Icc a b) :
    Function.support (modeFun p n) ⊆ annulus (Real.exp a) (Real.exp b) := by
  intro z hz
  have h0 : z ≠ 0 := by
    intro h; apply hz; classical simp [modeFun, h]
  have hpz : p (Real.log ‖z‖) ≠ 0 := fun h => hz (modeFun_eq_zero_of_profile h)
  have hl := hp (subset_tsupport _ hpz)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_log hn]; exact Real.exp_le_exp.mpr hl.1
  · rw [← Real.exp_log hn]; exact Real.exp_le_exp.mpr hl.2

theorem tsupport_modeFun_subset {p : ℝ → ℂ} {n : ℤ} {a b : ℝ} (hp : tsupport p ⊆ Icc a b) :
    tsupport (modeFun p n) ⊆ annulus (Real.exp a) (Real.exp b) :=
  closure_minimal (support_modeFun_subset hp) (isCompact_annulus _ _).isClosed

theorem contDiff_modeFun {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) {a b : ℝ} (hps : tsupport p ⊆ Icc a b)
    (n : ℤ) : ContDiff ℝ ∞ (modeFun p n) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos a)] with w hw
    by_cases hw0 : w = 0
    · subst hw0; classical simp [modeFun]
    · apply modeFun_eq_zero_of_profile
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have h1 := (hps h).1
      have hn : ‖w‖ < Real.exp a := by simpa using hw
      have := Real.log_lt_log (norm_pos_iff.mpr hw0) hn
      rw [Real.log_exp] at this
      linarith
  · have hev : ∀ᶠ w in 𝓝 z, modeFun p n w = p (Real.log ‖w‖) * (w / (‖w‖ : ℂ)) ^ n := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact modeFun_of_ne hw
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine ContDiffAt.mul ?_ (contDiffAt_unit_zpow n hz)
    exact hp.contDiffAt.comp z ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz)).comp z
      (contDiffAt_norm ℝ hz))

theorem hasDerivAt_emode (n : ℤ) (θ : ℝ) :
    HasDerivAt (emode n) (emode n θ * ((n : ℂ) * Complex.I)) θ := by
  have h : HasDerivAt (fun θ : ℝ => (n : ℂ) * θ * Complex.I) ((n : ℂ) * 1 * Complex.I) θ :=
    ((hasDerivAt_id θ).ofReal_comp.const_mul (n : ℂ)).mul_const Complex.I
  simpa [emode] using h.cexp

/-- **`∂_s + i ∂_θ = 2 z̄ ∂_z̄` on a separated mode**:
`2 z̄ ∂_z̄ (p(s) e^{inθ}) = (p' − n p) e^{inθ}`. -/
theorem twice_conj_mul_localDbar_modeFun {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) {a b : ℝ}
    (hps : tsupport p ⊆ Icc a b) (n : ℤ) (s θ : ℝ) :
    2 * (starRingEnd ℂ) (cyl s θ) * ArithCoh.Archimedean.localDbar (modeFun p n) (cyl s θ) =
      (deriv p s - (n : ℂ) * p s) * emode n θ := by
  set u := modeFun p n
  have hu : Differentiable ℝ u := (contDiff_modeFun hp hps n).differentiable (by simp)
  set L := fderiv ℝ u (cyl s θ)
  have hL : HasFDerivAt u L (cyl s θ) := (hu _).hasFDerivAt
  have hfun1 : (u ∘ fun s => cyl s θ) = fun s => p s * emode n θ :=
    funext fun s => modeFun_cyl p n s θ
  have hfun2 : (u ∘ fun θ => cyl s θ) = fun θ => p s * emode n θ :=
    funext fun θ => modeFun_cyl p n s θ
  have h1 := hL.comp_hasDerivAt s (hasDerivAt_cyl_s s θ)
  rw [hfun1] at h1
  have h1' : HasDerivAt (fun s => p s * emode n θ) (deriv p s * emode n θ) s :=
    ((hp.differentiable (by simp)) s).hasDerivAt.mul_const _
  have e1 : L (cyl s θ) = deriv p s * emode n θ := h1.unique h1'
  have h2 := hL.comp_hasDerivAt θ (hasDerivAt_cyl_θ s θ)
  rw [hfun2] at h2
  have h2' := (hasDerivAt_emode n θ).const_mul (p s)
  have e2 : L (Complex.I * cyl s θ) = p s * (emode n θ * ((n : ℂ) * Complex.I)) := h2.unique h2'
  rw [ArithCoh.Archimedean.localDbar, ← add_I_mul_apply_I_mul, e1, e2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Scaled bump profiles -/

section Profile

variable {δ : ℝ} (β : ContDiffBump (0 : ℝ))

/-- `p(s) = β(k (s − s₀))`. -/
def bumpProfile (k s₀ : ℝ) (s : ℝ) : ℂ := ((β (k * (s - s₀)) : ℝ) : ℂ)

theorem contDiff_bumpProfile (k s₀ : ℝ) : ContDiff ℝ ∞ (bumpProfile β k s₀) :=
  Complex.ofRealCLM.contDiff.comp (β.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem bumpProfile_center (k s₀ : ℝ) : bumpProfile β k s₀ s₀ = 1 := by
  simp [bumpProfile, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]

theorem tsupport_bumpProfile_subset {k : ℝ} (hk : 1 ≤ k) (s₀ : ℝ) :
    tsupport (bumpProfile β k s₀) ⊆ Icc (s₀ - β.rOut) (s₀ + β.rOut) := by
  refine closure_minimal (fun s hs => ?_) isClosed_Icc
  have h : β (k * (s - s₀)) ≠ 0 := by
    intro h; apply hs; simp [bumpProfile, h]
  have hb : k * (s - s₀) ∈ Metric.ball (0 : ℝ) β.rOut := by
    rw [← β.support_eq]; exact h
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by linarith)] at hb
  have hr := β.rOut_pos
  have h1 : |s - s₀| ≤ β.rOut := by
    by_contra hc
    push_neg at hc
    nlinarith [abs_nonneg (s - s₀)]
  rw [abs_le] at h1
  constructor <;> linarith

theorem deriv_bumpProfile (k s₀ s : ℝ) :
    deriv (bumpProfile β k s₀) s = ((k * deriv β (k * (s - s₀)) : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun s => k * (s - s₀)) (k * 1) s :=
    ((hasDerivAt_id s).sub_const s₀).const_mul k
  have h2 := ((β.contDiff (n := 1)).differentiable one_ne_zero (k * (s - s₀))).hasDerivAt.comp s h1
  have h3 := h2.ofReal_comp
  rw [show bumpProfile β k s₀ = fun y => (((⇑β ∘ fun s => k * (s - s₀)) y : ℝ) : ℂ) from rfl,
    h3.deriv]
  push_cast; ring

theorem integral_comp_affine (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) (s₀ : ℝ) :
    ∫ s, g (k * (s - s₀)) = k⁻¹ * ∫ y, g y := by
  rw [integral_sub_right_eq_self (fun s => g (k * s)) s₀, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul]

theorem integral_norm_sq_bumpProfile {k : ℝ} (hk : 0 < k) (s₀ : ℝ) :
    ∫ s, ‖bumpProfile β k s₀ s‖ ^ 2 = k⁻¹ * ∫ y, β y ^ 2 := by
  simp only [bumpProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact integral_comp_affine (fun y => β y ^ 2) hk s₀

theorem integral_norm_sq_deriv_bumpProfile {k : ℝ} (hk : 0 < k) (s₀ : ℝ) :
    ∫ s, ‖deriv (bumpProfile β k s₀) s‖ ^ 2 = k * ∫ y, deriv β y ^ 2 := by
  simp only [deriv_bumpProfile, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul, integral_comp_affine (fun y => deriv β y ^ 2) hk s₀]
  field_simp

theorem continuous_deriv_bumpProfile (k s₀ : ℝ) : Continuous (deriv (bumpProfile β k s₀)) := by
  rw [funext (deriv_bumpProfile β k s₀)]
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    (((β.contDiff (n := 1)).continuous_deriv le_rfl).comp (continuous_const.mul
      (continuous_id.sub continuous_const))))

theorem hasCompactSupport_bumpProfile {k : ℝ} (hk : 1 ≤ k) (s₀ : ℝ) :
    HasCompactSupport (bumpProfile β k s₀) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_bumpProfile_subset β hk s₀)

/-- **Profile energy** `∫ |p' − n p|² ≤ 2k (∫β'² + ∫β²)` for `|n| ≤ k`. -/
theorem integral_mode_energy_le {k : ℝ} (hk : 1 ≤ k) (s₀ : ℝ) (n : ℤ) (hn : |(n : ℝ)| ≤ k) :
    ∫ s, ‖deriv (bumpProfile β k s₀) s - (n : ℂ) * bumpProfile β k s₀ s‖ ^ 2 ≤
      2 * k * ((∫ y, deriv β y ^ 2) + ∫ y, β y ^ 2) := by
  have hk0 : 0 < k := by linarith
  have hc := hasCompactSupport_bumpProfile β hk s₀
  have hp := contDiff_bumpProfile β k s₀
  have i1 : Integrable fun s => ‖deriv (bumpProfile β k s₀) s‖ ^ 2 :=
    ((continuous_deriv_bumpProfile β k s₀).norm.pow 2).integrable_of_hasCompactSupport
      (hc.deriv.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  have i2 : Integrable fun s => ‖bumpProfile β k s₀ s‖ ^ 2 :=
    (hp.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hc.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  have hpt : ∀ s, ‖deriv (bumpProfile β k s₀) s - (n : ℂ) * bumpProfile β k s₀ s‖ ^ 2 ≤
      2 * ‖deriv (bumpProfile β k s₀) s‖ ^ 2 + 2 * (n : ℝ) ^ 2 * ‖bumpProfile β k s₀ s‖ ^ 2 := by
    intro s
    have h := norm_sub_le (deriv (bumpProfile β k s₀) s) ((n : ℂ) * bumpProfile β k s₀ s)
    rw [norm_mul, Complex.norm_intCast] at h
    have h0 := norm_nonneg (deriv (bumpProfile β k s₀) s - (n : ℂ) * bumpProfile β k s₀ s)
    have := pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg (‖deriv (bumpProfile β k s₀) s‖ - |(n : ℝ)| * ‖bumpProfile β k s₀ s‖),
      sq_abs (n : ℝ)]
  calc _ ≤ ∫ s, (2 * ‖deriv (bumpProfile β k s₀) s‖ ^ 2 +
          2 * (n : ℝ) ^ 2 * ‖bumpProfile β k s₀ s‖ ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
          ((i1.const_mul 2).add (i2.const_mul _)) (Eventually.of_forall hpt)
    _ = 2 * (k * ∫ y, deriv β y ^ 2) + 2 * (n : ℝ) ^ 2 * (k⁻¹ * ∫ y, β y ^ 2) := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul,
          integral_norm_sq_deriv_bumpProfile β hk0, integral_norm_sq_bumpProfile β hk0]
    _ ≤ _ := by
        have hB : 0 ≤ ∫ y, β y ^ 2 := integral_nonneg fun y => sq_nonneg _
        have hn2 : (n : ℝ) ^ 2 * k⁻¹ ≤ k := by
          rw [← sq_abs, mul_inv_le_iff₀ hk0]
          nlinarith [abs_nonneg (n : ℝ)]
        nlinarith [mul_le_mul_of_nonneg_right hn2 hB]

end Profile

/-! ### Polar integrability for annular supports -/

theorem integrableOn_polar_of_support {Ψ : ℂ → ℝ} (hΨ : Continuous Ψ) {ρ₁ ρ₂ : ℝ} (hρ : 0 < ρ₁)
    (hs : ∀ z, Ψ z ≠ 0 → ρ₁ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ₂) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p)) (Ioi 0 ×ˢ Ioo (-π) π) := by
  have hps : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hc : Continuous fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p) :=
    continuous_fst.smul (hΨ.comp hps)
  refine (hc.continuousOn.integrableOn_compact ((isCompact_Icc (a := ρ₁) (b := ρ₂)).prod
    (isCompact_Icc (a := -π) (b := π)))).of_forall_diff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro p ⟨hp, hpC⟩
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  by_contra h
  have h' : Ψ (Complex.polarCoord.symm p) ≠ 0 := fun h0 => h (by rw [h0, smul_zero])
  obtain ⟨h1, h2⟩ := hs _ h'
  rw [hn] at h1 h2
  exact hpC ⟨⟨h1, h2⟩, Ioo_subset_Icc_self hp.2⟩

/-! ### The extension modes in the neck chart -/

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (c : NeckCircle 𝔛)

/-- Half the distance (in `s = log|z|`) from the cut to the collar ends. -/
def NeckCircle.δ : ℝ :=
  min (Real.log c.r₀ - Real.log c.r₁) (Real.log c.r₂ - Real.log c.r₀) / 2

theorem NeckCircle.δ_pos : 0 < c.δ := by
  have h1 := Real.log_lt_log c.pos c.lt₁
  have h2 := Real.log_lt_log c.r₀_pos c.lt₂
  unfold NeckCircle.δ
  exact half_pos (lt_min (by linarith) (by linarith))

/-- The fixed bump `β` (`β = 1` near `0`, supported in `[-δ, δ]`). -/
def NeckCircle.bump : ContDiffBump (0 : ℝ) := ⟨c.δ / 2, c.δ, half_pos c.δ_pos, by linarith [c.δ_pos]⟩

theorem NeckCircle.exp_lower : c.r₁ ≤ Real.exp (Real.log c.r₀ - c.bump.rOut) := by
  have : c.bump.rOut = c.δ := rfl
  rw [this, ← Real.exp_log c.pos]
  apply Real.exp_le_exp.mpr
  have := min_le_left (Real.log c.r₀ - Real.log c.r₁) (Real.log c.r₂ - Real.log c.r₀)
  have h0 := c.δ_pos
  unfold NeckCircle.δ at h0 ⊢; linarith

theorem NeckCircle.exp_upper : Real.exp (Real.log c.r₀ + c.bump.rOut) ≤ c.r₂ := by
  have : c.bump.rOut = c.δ := rfl
  rw [this, ← Real.exp_log (c.r₀_pos.trans c.lt₂)]
  apply Real.exp_le_exp.mpr
  have := min_le_right (Real.log c.r₀ - Real.log c.r₁) (Real.log c.r₂ - Real.log c.r₀)
  have h0 := c.δ_pos
  unfold NeckCircle.δ at h0 ⊢; linarith

/-- The profile of the `n`-th extension mode: `β(kₙ (s − log r₀))`, `kₙ = max(1, |n|)`. -/
def extProfile (n : ℤ) : ℝ → ℂ := bumpProfile c.bump (traceWeight n) (Real.log c.r₀)

theorem one_le_traceWeight (ν : ℝ) : 1 ≤ traceWeight ν := le_max_left _ _

theorem tsupport_extProfile (n : ℤ) :
    tsupport (extProfile c n) ⊆ Icc (Real.log c.r₀ - c.bump.rOut) (Real.log c.r₀ + c.bump.rOut) :=
  tsupport_bumpProfile_subset c.bump (one_le_traceWeight _) _

theorem annulus_ext_subset :
    annulus (Real.exp (Real.log c.r₀ - c.bump.rOut)) (Real.exp (Real.log c.r₀ + c.bump.rOut)) ⊆
      annulus c.r₁ c.r₂ := fun z hz =>
  ⟨c.exp_lower.trans hz.1, hz.2.trans c.exp_upper⟩

/-- **The `n`-th extension mode** `β(kₙ (log|z| − log r₀)) (z/|z|)^n` as a chart test function. -/
def modeTest (n : ℤ) : 𝓓(complexFibreLineFrameTarget 𝔛 c.j, ℂ) where
  toFun := modeFun (extProfile c n) n
  contDiff' := contDiff_modeFun (contDiff_bumpProfile _ _ _) (tsupport_extProfile c n) n
  hasCompactSupport' := (isCompact_annulus _ _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_modeFun_subset (tsupport_extProfile c n))
  tsupport_subset' := ((tsupport_modeFun_subset (tsupport_extProfile c n)).trans
    (annulus_ext_subset c)).trans c.sub

theorem modeTest_apply (n : ℤ) (z : ℂ) : modeTest c n z = modeFun (extProfile c n) n z := rfl

theorem testFunction_sum_apply {Ω : TopologicalSpace.Opens ℂ} (S : Finset ℤ) (a : ℤ → ℂ)
    (u : ℤ → 𝓓(Ω, ℂ)) (z : ℂ) : (∑ n ∈ S, a n • u n) z = ∑ n ∈ S, a n * u n z := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert m S hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm, ← ih]
    rfl

/-! ### Energy of a finite extension -/

/-- The finite extension `Σ_{n∈S} aₙ uₙ`. -/
def extSum (S : Finset ℤ) (a : ℤ → ℂ) : 𝓓(complexFibreLineFrameTarget 𝔛 c.j, ℂ) :=
  ∑ n ∈ S, a n • modeTest c n

/-- The inner collar annulus carrying the extension modes. -/
def NeckCircle.inner : Set ℂ :=
  annulus (Real.exp (Real.log c.r₀ - c.bump.rOut)) (Real.exp (Real.log c.r₀ + c.bump.rOut))

theorem extSum_apply (S : Finset ℤ) (a : ℤ → ℂ) (z : ℂ) :
    extSum c S a z = ∑ n ∈ S, a n * modeFun (extProfile c n) n z :=
  testFunction_sum_apply S a (modeTest c) z

theorem localDbar_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) :
    ArithCoh.Archimedean.localDbar f z = 0 := by
  have : fderiv ℝ f z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_fderiv_subset ℝ h))
  simp [ArithCoh.Archimedean.localDbar, this]

theorem chartDbar_extSum_apply (S : Finset ℤ) (a : ℤ → ℂ) (z : ℂ) :
    ArithCoh.Archimedean.chartDbar _ (extSum c S a) z =
      ∑ n ∈ S, a n * ArithCoh.Archimedean.localDbar (modeFun (extProfile c n) n) z := by
  rw [extSum, map_sum]
  simp only [map_smul]
  rw [testFunction_sum_apply S a (fun n => ArithCoh.Archimedean.chartDbar _ (modeTest c n)) z]
  rfl

theorem extSum_eq_zero_off (S : Finset ℤ) (a : ℤ → ℂ) {z : ℂ} (hz : z ∉ c.inner) :
    extSum c S a z = 0 := by
  rw [extSum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Function.notMem_support.mp (fun h => hz (support_modeFun_subset (tsupport_extProfile c n) h)),
    mul_zero]

theorem chartDbar_extSum_eq_zero_off (S : Finset ℤ) (a : ℤ → ℂ) {z : ℂ} (hz : z ∉ c.inner) :
    ArithCoh.Archimedean.chartDbar _ (extSum c S a) z = 0 := by
  rw [chartDbar_extSum_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [localDbar_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_modeFun_subset
    (tsupport_extProfile c n) h)), mul_zero]

theorem extSum_cyl (S : Finset ℤ) (a : ℤ → ℂ) (s θ : ℝ) :
    extSum c S a (cyl s θ) = trigPoly S (fun n => a n * extProfile c n s) θ := by
  rw [extSum_apply, trigPoly]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [modeFun_cyl]; ring

theorem twice_conj_mul_chartDbar_extSum (S : Finset ℤ) (a : ℤ → ℂ) (s θ : ℝ) :
    2 * (starRingEnd ℂ) (cyl s θ) * ArithCoh.Archimedean.chartDbar _ (extSum c S a) (cyl s θ) =
      trigPoly S (fun n => a n * (deriv (extProfile c n) s - (n : ℂ) * extProfile c n s)) θ := by
  rw [chartDbar_extSum_apply, trigPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := twice_conj_mul_localDbar_modeFun (contDiff_bumpProfile c.bump (traceWeight n)
    (Real.log c.r₀)) (tsupport_extProfile c n) n s θ
  rw [← extProfile] at h
  calc 2 * (starRingEnd ℂ) (cyl s θ) * (a n *
        ArithCoh.Archimedean.localDbar (modeFun (extProfile c n) n) (cyl s θ))
      = a n * (2 * (starRingEnd ℂ) (cyl s θ) *
        ArithCoh.Archimedean.localDbar (modeFun (extProfile c n) n) (cyl s θ)) := by ring
    _ = _ := by rw [h]; ring

/-- `∫_θ e^{2s} (|v|² + |∂̄v|²)(e^{s+iθ}) dθ = 2π (e^{2s} Σ |aₙ pₙ|² + ¼ Σ |aₙ (pₙ' − n pₙ)|²)`. -/
theorem integral_theta_energy (S : Finset ℤ) (a : ℤ → ℂ) (s : ℝ) :
    ∫ θ in -π..π, Real.exp s ^ 2 * (‖extSum c S a (cyl s θ)‖ ^ 2 +
        ‖ArithCoh.Archimedean.chartDbar _ (extSum c S a) (cyl s θ)‖ ^ 2) =
      2 * π * (Real.exp s ^ 2 * ∑ n ∈ S, ‖a n * extProfile c n s‖ ^ 2 +
        4⁻¹ * ∑ n ∈ S, ‖a n * (deriv (extProfile c n) s - (n : ℂ) * extProfile c n s)‖ ^ 2) := by
  set T := trigPoly S (fun n => a n * extProfile c n s)
  set T' := trigPoly S (fun n => a n * (deriv (extProfile c n) s - (n : ℂ) * extProfile c n s))
  have hpt : ∀ θ, Real.exp s ^ 2 * (‖extSum c S a (cyl s θ)‖ ^ 2 +
      ‖ArithCoh.Archimedean.chartDbar _ (extSum c S a) (cyl s θ)‖ ^ 2) =
      Real.exp s ^ 2 * ‖T θ‖ ^ 2 + 4⁻¹ * ‖T' θ‖ ^ 2 := by
    intro θ
    have h := congrArg norm (twice_conj_mul_chartDbar_extSum c S a s θ)
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_cyl] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at h
    rw [extSum_cyl, ← h]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_norm_sq_trigPoly, integral_norm_sq_trigPoly]
  · ring
  · exact (continuous_const.mul ((continuous_trigPoly _ _).norm.pow 2)).intervalIntegrable _ _
  · exact (continuous_const.mul ((continuous_trigPoly _ _).norm.pow 2)).intervalIntegrable _ _

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem continuous_extProfile (n : ℤ) : Continuous (extProfile c n) :=
  (contDiff_bumpProfile _ _ _).continuous

theorem integrable_norm_sq_extProfile (n : ℤ) : Integrable fun s => ‖extProfile c n s‖ ^ 2 :=
  ((continuous_extProfile c n).norm.pow 2).integrable_of_hasCompactSupport
    ((hasCompactSupport_bumpProfile _ (one_le_traceWeight _) _).norm.comp_left
      (g := fun r : ℝ => r ^ 2) (by simp))

theorem integrable_mode_energy (n : ℤ) :
    Integrable fun s => ‖deriv (extProfile c n) s - (n : ℂ) * extProfile c n s‖ ^ 2 := by
  have hc := hasCompactSupport_bumpProfile c.bump (one_le_traceWeight (n : ℝ)) (Real.log c.r₀)
  refine ((((continuous_deriv_bumpProfile _ _ _).sub (continuous_const.mul
    (continuous_extProfile c n))).norm.pow 2)).integrable_of_hasCompactSupport ?_
  refine hc.mono' fun s hs => ?_
  by_contra h
  apply hs
  have hp0 : extProfile c n s = 0 := image_eq_zero_of_notMem_tsupport h
  have hd0 : deriv (extProfile c n) s = 0 := by
    by_contra hd; exact h (support_deriv_subset hd)
  have hp0' : extProfile c n s = 0 := hp0
  simp only [extProfile] at hd0
  simp [hp0', hd0]

/-- **Orthogonality bound for the extension**: `‖graph(Σ aₙ uₙ)‖² ≤ C Σ |aₙ|² kₙ`. -/
theorem exists_norm_sq_extSum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℤ) (a : ℤ → ℂ),
      ‖complexFibreGlobalChartGraphTest 𝔛 P A H c.j (extSum c S a)‖ ^ 2 ≤
        C * ∑ n ∈ S, ‖a n‖ ^ 2 * traceWeight n := by
  set K := annulus c.r₁ c.r₂
  have hK : IsCompact K := isCompact_annulus _ _
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (((A.smooth c.j).continuousOn.mul (H.smooth c.j).continuousOn).mono c.sub)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn ((H.smooth c.j).continuousOn.mono c.sub)
  set M := |M₁| + |M₂|
  have hM : 0 ≤ M := by positivity
  have hAH : ∀ z ∈ K, A.weight c.j z * H.weight c.j z ≤ M := fun z hz =>
    (le_abs_self _).trans ((hM₁ z hz).trans (by simp only [M]; linarith [le_abs_self M₁, abs_nonneg M₂]))
  have hH : ∀ z ∈ K, H.weight c.j z ≤ M := fun z hz =>
    (le_abs_self _).trans ((hM₂ z hz).trans (by simp only [M]; linarith [le_abs_self M₂, abs_nonneg M₁]))
  set ρ₂ := Real.exp (Real.log c.r₀ + c.bump.rOut)
  set B₀ := ∫ y, c.bump y ^ 2
  set B₁ := ∫ y, deriv c.bump y ^ 2
  have hB₀ : 0 ≤ B₀ := integral_nonneg fun y => sq_nonneg _
  have hB₁ : 0 ≤ B₁ := integral_nonneg fun y => sq_nonneg _
  refine ⟨M * (2 * π * (ρ₂ ^ 2 * B₀ + B₁ + B₀)), by positivity, fun S a => ?_⟩
  set V := extSum c S a
  set dV := ArithCoh.Archimedean.chartDbar (complexFibreLineFrameTarget 𝔛 c.j) V
  have hinner : c.inner ⊆ K := annulus_ext_subset c
  have hVc : Continuous V := V.contDiff.continuous
  have hdVc : Continuous dV := dV.contDiff.continuous
  have iV : Integrable fun z => ‖V z‖ ^ 2 :=
    (hVc.norm.pow 2).integrable_of_hasCompactSupport
      (V.hasCompactSupport.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  have idV : Integrable fun z => ‖dV z‖ ^ 2 :=
    (hdVc.norm.pow 2).integrable_of_hasCompactSupport
      (dV.hasCompactSupport.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))
  -- Step 1: bounded weights
  have step1 : ‖complexFibreGlobalChartGraphTest 𝔛 P A H c.j V‖ ^ 2 ≤
      M * ∫ z, (‖V z‖ ^ 2 + ‖dV z‖ ^ 2) := by
    rw [complexFibreGlobalChartGraphTest_norm_sq, ArithCoh.Archimedean.chartWeightedNormSq,
      ArithCoh.Archimedean.chartWeightedNormSq, integral_add iV idV, mul_add,
      ← integral_const_mul, ← integral_const_mul]
    refine add_le_add (integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
      (iV.const_mul M) (Eventually.of_forall fun z => ?_))
      (integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
      (idV.const_mul M) (Eventually.of_forall fun z => ?_))
    · by_cases hz : z ∈ c.inner
      · have hzt := c.sub (hinner hz)
        exact mul_nonneg (mul_pos (A.positive c.j z hzt) (H.positive c.j z hzt)).le (sq_nonneg _)
      · simp [V, extSum_eq_zero_off c S a hz]
    · by_cases hz : z ∈ c.inner
      · exact mul_le_mul_of_nonneg_right (hAH z (hinner hz)) (sq_nonneg _)
      · simp [V, extSum_eq_zero_off c S a hz]
    · by_cases hz : z ∈ c.inner
      · exact mul_nonneg (H.positive c.j z (c.sub (hinner hz))).le (sq_nonneg _)
      · simp [dV, V, chartDbar_extSum_eq_zero_off c S a hz]
    · by_cases hz : z ∈ c.inner
      · exact mul_le_mul_of_nonneg_right (hH z (hinner hz)) (sq_nonneg _)
      · simp [dV, V, chartDbar_extSum_eq_zero_off c S a hz]
  -- Step 2: cylinder coordinates
  have hρ₁ : 0 < Real.exp (Real.log c.r₀ - c.bump.rOut) := Real.exp_pos _
  have step2 : ∫ z, (‖V z‖ ^ 2 + ‖dV z‖ ^ 2) =
      ∫ s, 2 * π * (Real.exp s ^ 2 * ∑ n ∈ S, ‖a n * extProfile c n s‖ ^ 2 +
        4⁻¹ * ∑ n ∈ S, ‖a n * (deriv (extProfile c n) s - (n : ℂ) * extProfile c n s)‖ ^ 2) := by
    rw [integral_cyl_eq]
    · exact integral_congr_ae (Eventually.of_forall fun s => integral_theta_energy c S a s)
    · refine integrableOn_polar_of_support ((hVc.norm.pow 2).add (hdVc.norm.pow 2)) hρ₁
        (ρ₂ := ρ₂) fun z hz => ?_
      by_contra h
      apply hz
      have hz' : z ∉ c.inner := fun h' => h h'
      have h2 := chartDbar_extSum_eq_zero_off c S a hz'
      rw [ArithCoh.Archimedean.chartDbar_apply] at h2
      simp [V, dV, extSum_eq_zero_off c S a hz', h2]
  -- Step 3: profile integrals
  have hpt : ∀ s, 2 * π * (Real.exp s ^ 2 * ∑ n ∈ S, ‖a n * extProfile c n s‖ ^ 2 +
        4⁻¹ * ∑ n ∈ S, ‖a n * (deriv (extProfile c n) s - (n : ℂ) * extProfile c n s)‖ ^ 2) ≤
      ∑ n ∈ S, 2 * π * ‖a n‖ ^ 2 * (ρ₂ ^ 2 * ‖extProfile c n s‖ ^ 2 +
        4⁻¹ * ‖deriv (extProfile c n) s - (n : ℂ) * extProfile c n s‖ ^ 2) := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have he : Real.exp s ^ 2 * ‖extProfile c n s‖ ^ 2 ≤ ρ₂ ^ 2 * ‖extProfile c n s‖ ^ 2 := by
      by_cases hp : extProfile c n s = 0
      · simp [hp]
      · have hs := tsupport_extProfile c n (subset_tsupport _ hp)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (Real.exp_pos s).le (Real.exp_le_exp.mpr hs.2) 2
    have h0 : 0 ≤ ‖a n‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left he h0, Real.pi_pos]
  have iR : ∀ n ∈ S, Integrable fun s => 2 * π * ‖a n‖ ^ 2 * (ρ₂ ^ 2 * ‖extProfile c n s‖ ^ 2 +
      4⁻¹ * ‖deriv (extProfile c n) s - (n : ℂ) * extProfile c n s‖ ^ 2) := fun n _ =>
    (((integrable_norm_sq_extProfile c n).const_mul _).add
      ((integrable_mode_energy c n).const_mul _)).const_mul _
  have step3 : ∫ s, 2 * π * (Real.exp s ^ 2 * ∑ n ∈ S, ‖a n * extProfile c n s‖ ^ 2 +
        4⁻¹ * ∑ n ∈ S, ‖a n * (deriv (extProfile c n) s - (n : ℂ) * extProfile c n s)‖ ^ 2) ≤
      ∑ n ∈ S, 2 * π * ‖a n‖ ^ 2 * (ρ₂ ^ 2 * (∫ s, ‖extProfile c n s‖ ^ 2) +
        4⁻¹ * ∫ s, ‖deriv (extProfile c n) s - (n : ℂ) * extProfile c n s‖ ^ 2) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun s => by positivity)
      (integrable_finset_sum S iR) (Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_finset_sum S iR]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_add ((integrable_norm_sq_extProfile c n).const_mul _)
      ((integrable_mode_energy c n).const_mul _), integral_const_mul, integral_const_mul]
  have step4 : ∀ n : ℤ, ρ₂ ^ 2 * (∫ s, ‖extProfile c n s‖ ^ 2) +
      4⁻¹ * ∫ s, ‖deriv (extProfile c n) s - (n : ℂ) * extProfile c n s‖ ^ 2 ≤
      traceWeight n * (ρ₂ ^ 2 * B₀ + B₁ + B₀) := by
    intro n
    have hk := one_le_traceWeight (n : ℝ)
    have hk0 : 0 < traceWeight (n : ℝ) := by linarith
    have e1 : ∫ s, ‖extProfile c n s‖ ^ 2 = (traceWeight n)⁻¹ * B₀ :=
      integral_norm_sq_bumpProfile c.bump hk0 _
    have e2 := integral_mode_energy_le c.bump hk (Real.log c.r₀) n (le_max_right _ _)
    change ∫ s, ‖deriv (extProfile c n) s - (n : ℂ) * extProfile c n s‖ ^ 2 ≤
      2 * traceWeight n * (B₁ + B₀) at e2
    rw [e1]
    have hinv : (traceWeight (n : ℝ))⁻¹ ≤ traceWeight n :=
      (inv_le_one_of_one_le₀ hk).trans hk
    have hρ : 0 ≤ ρ₂ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hinv (mul_nonneg hρ hB₀)]
  calc ‖complexFibreGlobalChartGraphTest 𝔛 P A H c.j V‖ ^ 2
      ≤ M * ∫ z, (‖V z‖ ^ 2 + ‖dV z‖ ^ 2) := step1
    _ ≤ M * ∑ n ∈ S, 2 * π * ‖a n‖ ^ 2 * (traceWeight n * (ρ₂ ^ 2 * B₀ + B₁ + B₀)) := by
        rw [step2]
        refine mul_le_mul_of_nonneg_left (step3.trans (Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (step4 n) (by positivity))) hM
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring

/-! ### The trace of the extension and surjectivity -/

theorem traceWeight_le_add (n τ : ℝ) (hτ : 0 ≤ τ) :
    traceWeight n ≤ (1 + τ) * traceWeight (n + τ) := by
  unfold traceWeight
  have h1 : |n| ≤ |n + τ| + τ := by
    have := abs_sub (n + τ) τ
    rw [add_sub_cancel_right, abs_of_nonneg hτ] at this; exact this
  have hm : 1 ≤ max 1 |n + τ| := le_max_left _ _
  have hm' : |n + τ| ≤ max 1 |n + τ| := le_max_right _ _
  apply max_le <;> nlinarith

theorem graphTest_eq_ofSmooth (u : 𝓓(complexFibreLineFrameTarget 𝔛 c.j, ℂ)) :
    complexFibreGlobalChartGraphTest 𝔛 P A H c.j u =
      complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
          (complexFibreGlobalChartTestSection 𝔛 c.j u)) := rfl

/-- **The trace of the finite extension** `Σ aₙ uₙ` is `(factor m · aₘ)_{m ∈ S}`. -/
theorem traceGraph_extSum (S : Finset ℤ) (a : ℤ → ℂ) (m : ℤ) :
    traceGraph c P A H (complexFibreGlobalChartGraphTest 𝔛 P A H c.j (extSum c S a)) m =
      (c.factor m : ℂ) * (if m ∈ S then a m else 0) := by
  rw [graphTest_eq_ofSmooth, traceGraph_ofSmooth, traceSmooth_apply]
  change traceCoord c (complexFibreGlobalChartTestSection 𝔛 c.j (extSum c S a)) m = _
  rw [traceCoord]
  congr 1
  have h : (fun θ => complexFibreOriginalLineCoefficient 𝔛
      (complexFibreGlobalChartTestSection 𝔛 c.j (extSum c S a)) c.j (cyl (Real.log c.r₀) θ)) =
      trigPoly S a := by
    funext θ
    rw [complexFibreOriginalLineCoefficient_supportedChartTest_self, extSum_cyl]
    unfold trigPoly
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [show extProfile c n (Real.log c.r₀) = 1 from bumpProfile_center _ _ _, mul_one]
  rw [circleCoeff, h, fourierCoeffOn_trigPoly]

/-- The `n`-th extension term `(φₙ / factor n) · graph(uₙ)`. -/
def extTerm (φ : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) : complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  complexFibreGlobalChartGraphTest 𝔛 P A H c.j (extSum c {n} fun n => φ n / (c.factor n : ℂ))

theorem sum_extTerm (φ : lp (fun _ : ℤ => ℂ) 2) (S : Finset ℤ) :
    ∑ n ∈ S, extTerm c P A H φ n =
      complexFibreGlobalChartGraphTest 𝔛 P A H c.j (extSum c S fun n => φ n / (c.factor n : ℂ)) := by
  simp only [extTerm, extSum, Finset.sum_singleton]
  rw [← map_sum]

theorem traceGraph_extTerm (φ : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) :
    traceGraph c P A H (extTerm c P A H φ n) = lp.single 2 n (φ n) := by
  ext m
  rw [extTerm, traceGraph_extSum, lp.single_apply]
  by_cases h : m = n
  · subst h
    simp only [Finset.mem_singleton, if_true, Pi.single_eq_same]
    have : (c.factor m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (c.factor_pos m).ne'
    field_simp
  · simp [h]

/-- **The extension is bounded**: `‖Σ_{n∈S} extTerm n‖² ≤ C Σ_{n∈S} |φₙ|²`. -/
theorem exists_norm_sq_sum_extTerm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : lp (fun _ : ℤ => ℂ) 2) (S : Finset ℤ),
      ‖∑ n ∈ S, extTerm c P A H φ n‖ ^ 2 ≤ C * ∑ n ∈ S, ‖φ n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_sq_extSum_le c P A H
  set R := (c.r₀ ^ c.τ) ^ 2
  have hR : 0 < R := by have := Real.rpow_pos_of_pos c.r₀_pos c.τ; positivity
  refine ⟨C * ((1 + c.τ) / R), by have := c.τ_nonneg; positivity, fun φ S => ?_⟩
  rw [sum_extTerm]
  refine (hb S _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hf := c.factor_pos n
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf, div_pow, c.factor_sq]
  have hw := traceWeight_pos ((n : ℝ) + c.τ)
  have hle := traceWeight_le_add n c.τ c.τ_nonneg
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ ‖φ n‖ ^ 2 := sq_nonneg _
  have : ‖φ n‖ ^ 2 * traceWeight (n : ℝ) ≤ ‖φ n‖ ^ 2 * ((1 + c.τ) * traceWeight ((n : ℝ) + c.τ)) :=
    mul_le_mul_of_nonneg_left hle h0
  calc ‖φ n‖ ^ 2 * traceWeight (n : ℝ)
      ≤ ‖φ n‖ ^ 2 * ((1 + c.τ) * traceWeight ((n : ℝ) + c.τ)) := this
    _ = (1 + c.τ) / R * ‖φ n‖ ^ 2 * (traceWeight ((n : ℝ) + c.τ) * R) := by
        field_simp

theorem summable_extTerm (φ : lp (fun _ : ℤ => ℂ) 2) : Summable (extTerm c P A H φ) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_sq_sum_extTerm_le c P A H
  have hφ : Summable fun n => ‖φ n‖ ^ 2 := by
    have := (lp.memℓp φ).summable (p := 2) (by norm_num)
    simpa [Real.rpow_two] using this
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hφ) (ε ^ 2 / (C + 1)) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs t ht
  have hnn : 0 ≤ ∑ i ∈ t, ‖φ i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [Real.norm_of_nonneg hnn] at h1
  have h2 := hb φ t
  have h3 : ‖∑ n ∈ t, extTerm c P A H φ n‖ ^ 2 < ε ^ 2 := by
    calc _ ≤ C * ∑ n ∈ t, ‖φ n‖ ^ 2 := h2
      _ ≤ (C + 1) * ∑ n ∈ t, ‖φ n‖ ^ 2 := by nlinarith
      _ < (C + 1) * (ε ^ 2 / (C + 1)) := by
          by_cases h0 : ∑ n ∈ t, ‖φ n‖ ^ 2 = 0
          · rw [h0, mul_zero]; positivity
          · exact mul_lt_mul_of_pos_left h1 (by linarith)
      _ = ε ^ 2 := by field_simp
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

/-- **Surjectivity of the trace on the completed graph.** -/
theorem traceGraph_surjective : Function.Surjective (traceGraph c P A H) := by
  intro φ
  refine ⟨∑' n, extTerm c P A H φ n, ?_⟩
  have h1 := ((summable_extTerm c P A H φ).hasSum).mapL (traceGraph c P A H)
  have h2 : HasSum (fun n => lp.single 2 n (φ n)) φ := lp.hasSum_single (by norm_num) φ
  simp only [traceGraph_extTerm] at h1
  exact h1.unique h2

/-! ### The realified trace and the concrete closed form -/

/-- **The circle trace** `γ : Realify G →L[ℝ] CircleTraceSpace` on the AtlasPort form domain. -/
def neckTraceReal :
    Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] CircleTraceSpace :=
  Realify.map (traceGraph c P A H)

theorem neckTraceReal_surjective : Function.Surjective (neckTraceReal c P A H) := by
  intro b
  obtain ⟨u, hu⟩ := traceGraph_surjective c P A H (Realify.down b)
  exact ⟨Realify.up u, by rw [neckTraceReal, Realify.map_apply, Realify.down_up, hu]; rfl⟩

theorem neckTraceReal_ofSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    neckTraceReal c P A H (Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) =
      Realify.up (traceSmooth c P A H f) := by
  rw [neckTraceReal, Realify.map_apply, Realify.down_up, traceGraph_ofSmooth]

/-- **The concrete AtlasPort Krein form** for the cut along `{|z| = r₀}`. -/
def neckClosedForm :
    Krein.ClosedForm (Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) CircleTraceSpace
      (Realify (ComplexFibreLineL2 𝔛 P A H)) :=
  atlasClosedForm 𝔛 P A H (neckTraceReal c P A H) (neckTraceReal_surjective c P A H)

theorem neckClosedForm_γ : (neckClosedForm c P A H).γ = neckTraceReal c P A H := rfl

theorem neckClosedForm_resolvent_one :
    ((neckClosedForm c P A H).toFormData 1 one_pos).resolvent =
      Realify.map (complexFibreIntegratedWeakResolvent 𝔛 P A H) :=
  atlasClosedForm_resolvent_one 𝔛 P A H _ _

end ArithCoh.Jorgenson.Gluing.NeckTrace
