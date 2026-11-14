module

public import RequestProject.Jorgenson.Gluing.KreinAtlasCircle
public import RequestProject.Archimedean.ChartWirtinger
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The circle trace bound in a chart annulus (gluing route, item B4b, part 1)

Pure chart analysis, no atlas. For a function `F : ℂ → ℂ` that is `C¹` on an open set `U`
containing the closed annulus `K = {r₁ ≤ |z| ≤ r₂}` and a circle radius `r₁ < r₀ < r₂`, the
Fourier coefficients of `θ ↦ F(r₀ e^{iθ})` (`circleCoeff r₀ F n`, Mathlib's `fourierCoeffOn` on
`[-π, π]`) satisfy the `H^{1/2}` trace bound

  `Σ_{n ∈ S} max(1, |n|) |circleCoeff r₀ F n|² ≤ C · ∫_K (|∂_z̄ F|² + |F|²)`

for every finite `S`, with `C` depending only on `r₁, r₀, r₂` (`exists_circleCoeff_bound`).

**Proof.** Flat cylinder coordinates `z = e^{s+iθ}` (`cyl s θ`). With a radial bump `χ(s)`
(`χ(log r₀) = 1`, supported strictly inside `(log r₁, log r₂)`) put `G(s,θ) = χ(s) F(e^{s+iθ})`
and let `gₙ(s)` be its `n`-th Fourier coefficient in `θ`.
* `gₙ` is `C¹` with compact support; `gₙ'` is the coefficient of `∂_s G` (differentiation
  under the integral sign), and the coefficient of `∂_θ G` is `i n gₙ` (integration by parts,
  periodicity), so `gₙ' − n gₙ` is the coefficient of `∂_s G + i ∂_θ G`.
* `∂_s G + i ∂_θ G = χ' F + 2 χ · conj(z) · ∂_z̄ F` (`add_I_mul_apply_I_mul`).
* The per-mode trace inequality `traceWeight_mul_norm_sq_le` (`KreinAtlasCircle`) at
  `s₀ = log r₀`, then Parseval in `θ` (`hasSum_sq_fourierCoeffOn`) at every `s`, then the change
  of variables `dz = e^{2s} ds dθ` (`integral_cyl_eq`, via `Complex.integral_comp_polarCoord_symm`
  and `r = e^s`).
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology
open Set MeasureTheory Filter Complex ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.NeckTrace

/-! ### Cylinder coordinates -/

/-- The flat cylinder point `e^{s + iθ}`. -/
def cyl (s θ : ℝ) : ℂ := (Real.exp s : ℂ) * Complex.exp (θ * Complex.I)

theorem norm_cyl (s θ : ℝ) : ‖cyl s θ‖ = Real.exp s := by
  rw [cyl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s),
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem cyl_ne_zero (s θ : ℝ) : cyl s θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cyl]; exact (Real.exp_pos s).ne'

theorem continuous_cyl : Continuous (fun p : ℝ × ℝ => cyl p.1 p.2) := by
  unfold cyl; fun_prop

theorem hasDerivAt_cyl_s (s θ : ℝ) : HasDerivAt (fun s => cyl s θ) (cyl s θ) s := by
  have h := (Real.hasDerivAt_exp s).ofReal_comp.mul_const (Complex.exp (θ * Complex.I))
  simpa [cyl] using h

theorem hasDerivAt_cyl_θ (s θ : ℝ) :
    HasDerivAt (fun θ => cyl s θ) (Complex.I * cyl s θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) (1 * Complex.I) θ :=
    (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
  have h2 := (h1.cexp).const_mul (Real.exp s : ℂ)
  convert h2 using 1
  simp [cyl]; ring

theorem cyl_neg_pi (s : ℝ) : cyl s (-π) = cyl s π := by
  simp only [cyl, Complex.ofReal_neg, neg_mul]
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem polarCoord_symm_exp (s θ : ℝ) :
    Complex.polarCoord.symm (Real.exp s, θ) = cyl s θ := by
  rw [Complex.polarCoord_symm_apply, cyl, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

/-- The closed annulus `{r₁ ≤ |z| ≤ r₂}`. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ := {z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}

theorem isCompact_annulus (r₁ r₂ : ℝ) : IsCompact (annulus r₁ r₂) := by
  apply (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz; simpa using hz.2

theorem cyl_mem_annulus {r₁ r₂ s θ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ ≤ r₂)
    (hs : s ∈ Icc (Real.log r₁) (Real.log r₂)) : cyl s θ ∈ annulus r₁ r₂ := by
  have h₂ : 0 < r₂ := h₁.trans_le h₁₂
  refine ⟨?_, ?_⟩ <;> rw [norm_cyl]
  · calc r₁ = Real.exp (Real.log r₁) := (Real.exp_log h₁).symm
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
  · calc Real.exp s ≤ Real.exp (Real.log r₂) := Real.exp_le_exp.mpr hs.2
      _ = r₂ := Real.exp_log h₂

/-! ### The Wirtinger identity along the cylinder -/

/-- `L w + i L(i w) = 2 · conj w · ∂̄`-coefficient of `L`. -/
theorem add_I_mul_apply_I_mul (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w + Complex.I * L (Complex.I * w) = 2 * (starRingEnd ℂ) w * dbarCoefficient L := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have h1 : L w = w.re • L 1 + w.im • L Complex.I := by
    conv_lhs => rw [hw]
    rw [show (w.re : ℂ) + (w.im : ℂ) * Complex.I = w.re • (1 : ℂ) + w.im • Complex.I by
      simp [Complex.real_smul], map_add, L.map_smul, L.map_smul]
  have h2 : L (Complex.I * w) = (-w.im) • L 1 + w.re • L Complex.I := by
    rw [show Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I by
      conv_lhs => rw [hw]
      apply Complex.ext <;> simp, map_add, L.map_smul, L.map_smul]
  have h3 : (starRingEnd ℂ) w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h1, h2, dbarCoefficient_apply, h3]
  simp only [Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Fourier coefficients on `[-π, π]` -/

theorem neg_pi_lt_pi : (-π : ℝ) < π := by linarith [Real.pi_pos]

/-- The Fourier character `e^{-inθ}` as Mathlib writes it on `[-π, π]`. -/
def fchar (n : ℤ) (θ : ℝ) : ℂ := fourier (-n) (θ : AddCircle (π - -π))

theorem fchar_eq (n : ℤ) (θ : ℝ) :
    fchar n θ = Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * θ / ((π - -π : ℝ) : ℂ)) := by
  rw [fchar, fourier_coe_apply]

theorem continuous_fchar (n : ℤ) : Continuous (fchar n) := by
  rw [show fchar n = fun θ : ℝ => Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * θ /
    ((π - -π : ℝ) : ℂ)) from funext (fchar_eq n)]
  fun_prop

theorem norm_fchar (n : ℤ) (θ : ℝ) : ‖fchar n θ‖ = 1 := by
  have : (2 * π * Complex.I * ((-n : ℤ) : ℂ) * θ / ((π - -π : ℝ) : ℂ)) =
      ((2 * π * (-n : ℤ) * θ / (π - -π) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [fchar_eq, this, Complex.norm_exp_ofReal_mul_I]

theorem fourierCoeffOn_eq (k : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi k n = (1 / (π - -π)) • ∫ θ in -π..π, fchar n θ • k θ :=
  fourierCoeffOn_eq_integral k n neg_pi_lt_pi

theorem fourierCoeffOn_add' {k₁ k₂ : ℝ → ℂ} (h₁ : Continuous k₁) (h₂ : Continuous k₂) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => k₁ θ + k₂ θ) n =
      fourierCoeffOn neg_pi_lt_pi k₁ n + fourierCoeffOn neg_pi_lt_pi k₂ n := by
  simp only [fourierCoeffOn_eq, smul_add]
  rw [intervalIntegral.integral_add, smul_add]
  · exact ((continuous_fchar n).smul h₁).intervalIntegrable _ _
  · exact ((continuous_fchar n).smul h₂).intervalIntegrable _ _

theorem fourierCoeffOn_const_mul' (k : ℝ → ℂ) (c : ℂ) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => c * k θ) n = c * fourierCoeffOn neg_pi_lt_pi k n :=
  fourierCoeffOn.const_mul k c n neg_pi_lt_pi

theorem fourierCoeffOn_zero_fun (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun _ : ℝ => (0 : ℂ)) n = 0 := by
  simp [fourierCoeffOn_eq]

/-- **Integration by parts on the circle**: for a periodic `C¹` function the coefficients of the
derivative are `i n` times those of the function. -/
theorem fourierCoeffOn_deriv_periodic {k k' : ℝ → ℂ} (hk : ∀ θ, HasDerivAt k (k' θ) θ)
    (hk' : Continuous k') (hper : k (-π) = k π) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi k' n = ((n : ℂ) * Complex.I) * fourierCoeffOn neg_pi_lt_pi k n := by
  by_cases hn : n = 0
  · subst hn
    have hint : ∫ θ in -π..π, k' θ = k π - k (-π) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hk θ) (hk'.intervalIntegrable _ _)
    rw [fourierCoeffOn_eq]
    simp only [fchar, neg_zero, fourier_zero, one_smul, hint, hper, sub_self, smul_zero]
    simp
  · have h := fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi hn (fun θ _ => hk θ)
      (hk'.intervalIntegrable _ _)
    rw [hper, sub_self, mul_zero, zero_sub] at h
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [h]
    push_cast
    field_simp
    ring

theorem memLp_two_of_continuous {k : ℝ → ℂ} (hk : Continuous k) :
    MemLp k 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hk.continuousOn
  refine MemLp.of_bound hk.aestronglyMeasurable B ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => hB θ (Ioc_subset_Icc_self hθ)

/-- **Parseval** on `[-π, π]` for a continuous function. -/
theorem hasSum_sq_fourierCoeffOn' {k : ℝ → ℂ} (hk : Continuous k) :
    HasSum (fun n => ‖fourierCoeffOn neg_pi_lt_pi k n‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in -π..π, ‖k θ‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn neg_pi_lt_pi (memLp_two_of_continuous hk)
  rw [show π - -π = 2 * π by ring, smul_eq_mul] at h
  exact h

/-- **Bessel** for a finite set of frequencies. -/
theorem sum_sq_fourierCoeffOn_le {k : ℝ → ℂ} (hk : Continuous k) (S : Finset ℤ) :
    ∑ n ∈ S, ‖fourierCoeffOn neg_pi_lt_pi k n‖ ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in -π..π, ‖k θ‖ ^ 2 :=
  sum_le_hasSum S (fun _ _ => sq_nonneg _) (hasSum_sq_fourierCoeffOn' hk)

/-! ### Parametric Fourier coefficients -/

theorem continuous_fourierCoeffOn_param {K : ℝ → ℝ → ℂ} (hK : Continuous (Function.uncurry K))
    (n : ℤ) : Continuous fun s => fourierCoeffOn neg_pi_lt_pi (K s) n := by
  simp_rw [fourierCoeffOn_eq]
  refine Continuous.const_smul (M := ℝ) ?_ _
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((continuous_fchar n).comp continuous_snd).smul hK

/-- **Differentiation under the integral sign** for parametric Fourier coefficients. -/
theorem hasDerivAt_fourierCoeffOn_param {K K' : ℝ → ℝ → ℂ}
    (hK : Continuous (Function.uncurry K)) (hK' : Continuous (Function.uncurry K'))
    (hd : ∀ s θ, HasDerivAt (fun s => K s θ) (K' s θ) s) (n : ℤ) (s₀ : ℝ) :
    HasDerivAt (fun s => fourierCoeffOn neg_pi_lt_pi (K s) n)
      (fourierCoeffOn neg_pi_lt_pi (K' s₀) n) s₀ := by
  simp_rw [fourierCoeffOn_eq]
  refine HasDerivAt.const_smul (1 / (π - -π) : ℝ) ?_
  have hc' : Continuous fun p : ℝ × ℝ => fchar n p.2 • K' p.1 p.2 :=
    ((continuous_fchar n).comp continuous_snd).smul hK'
  have hc : Continuous fun p : ℝ × ℝ => fchar n p.2 • K p.1 p.2 :=
    ((continuous_fchar n).comp continuous_snd).smul hK
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s₀ 1).prod (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn
    hc'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -π) (b := π) (F := fun x t => fchar n t • K x t)
    (F' := fun x t => fchar n t • K' x t) (x₀ := s₀) (bound := fun _ => B)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun x => (hc.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hc.comp (Continuous.prodMk_right s₀)).intervalIntegrable _ _)
    ((hc'.comp (Continuous.prodMk_right s₀)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      have ht' : t ∈ Icc (-π) π := by
        rw [uIoc_of_le neg_pi_lt_pi.le] at ht; exact Ioc_subset_Icc_self ht
      exact hB (x, t) ⟨Metric.ball_subset_closedBall hx, ht'⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => (hd x t).const_smul (fchar n t))
  exact key.2

/-! ### Supported products -/

theorem continuous_supported_mul {V : Set ℝ} (hV : IsOpen V) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφs : tsupport φ ⊆ V) {Φ : ℝ × ℝ → ℂ} (hΦ : ContinuousOn Φ (V ×ˢ univ)) :
    Continuous fun p : ℝ × ℝ => φ p.1 * Φ p := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 ∈ tsupport φ
  · exact (hφ.comp continuous_fst).continuousAt.mul
      (hΦ.continuousAt ((hV.prod isOpen_univ).mem_nhds ⟨hφs hp, mem_univ _⟩))
  · have h0 : φ =ᶠ[𝓝 p.1] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
    have h1 : ∀ᶠ q in 𝓝 p, φ q.1 = 0 := continuous_fst.continuousAt.eventually h0
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [h1] with q hq
    simp [hq]

/-! ### The cut-off profile on the cylinder -/

section Profile

variable (χ : ℝ → ℝ) (F : ℂ → ℂ)

/-- `G(s, θ) = χ(s) F(e^{s+iθ})`. -/
def G (s θ : ℝ) : ℂ := (χ s : ℂ) * F (cyl s θ)

/-- `∂_s G`. -/
def Gs (s θ : ℝ) : ℂ :=
  ((deriv χ s : ℝ) : ℂ) * F (cyl s θ) + (χ s : ℂ) * fderiv ℝ F (cyl s θ) (cyl s θ)

/-- `∂_θ G`. -/
def Gθ (s θ : ℝ) : ℂ := (χ s : ℂ) * fderiv ℝ F (cyl s θ) (Complex.I * cyl s θ)

variable {χ F} {a b : ℝ} {U : Set ℂ} (hU : IsOpen U)
  (hcyl : ∀ s ∈ Ioo a b, ∀ θ, cyl s θ ∈ U) (hF : ContDiffOn ℝ 1 F U)
  (hχ : ContDiff ℝ 1 χ) (hχs : tsupport χ ⊆ Ioo a b)
include hU hcyl hF hχ hχs

theorem continuousOn_F_cyl : ContinuousOn (fun p : ℝ × ℝ => F (cyl p.1 p.2)) (Ioo a b ×ˢ univ) :=
  hF.continuousOn.comp continuous_cyl.continuousOn
    fun (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ univ) => hcyl p.1 hp.1 p.2

theorem continuousOn_dF_cyl (w : ℝ × ℝ → ℂ) (hw : Continuous w) :
    ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ F (cyl p.1 p.2) (w p)) (Ioo a b ×ˢ univ) := by
  have h := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuous_cyl.continuousOn
    fun (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ univ) => hcyl p.1 hp.1 p.2
  exact h.clm_apply hw.continuousOn

theorem continuous_G : Continuous (Function.uncurry (G χ F)) :=
  continuous_supported_mul isOpen_Ioo (Complex.continuous_ofReal.comp hχ.continuous)
    ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχs) (continuousOn_F_cyl hU hcyl hF hχ hχs)

theorem continuous_Gθ : Continuous (Function.uncurry (Gθ χ F)) :=
  continuous_supported_mul isOpen_Ioo (Complex.continuous_ofReal.comp hχ.continuous)
    ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχs)
    (continuousOn_dF_cyl hU hcyl hF hχ hχs _ (continuous_const.mul continuous_cyl))

theorem continuous_Gs : Continuous (Function.uncurry (Gs χ F)) := by
  have h1 := continuous_supported_mul isOpen_Ioo
    (Complex.continuous_ofReal.comp (hχ.continuous_deriv le_rfl))
    ((tsupport_comp_subset Complex.ofReal_zero _).trans
      ((closure_minimal support_deriv_subset (isClosed_tsupport _)).trans hχs))
    (continuousOn_F_cyl hU hcyl hF hχ hχs)
  have h2 := continuous_supported_mul isOpen_Ioo (Complex.continuous_ofReal.comp hχ.continuous)
    ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχs)
    (continuousOn_dF_cyl hU hcyl hF hχ hχs _ continuous_cyl)
  exact h1.add h2

theorem G_eq_zero_of_not_mem {s : ℝ} (hs : s ∉ tsupport χ) (θ : ℝ) : G χ F s θ = 0 := by
  simp [G, image_eq_zero_of_notMem_tsupport hs]

theorem hasDerivAt_G_s (s θ : ℝ) : HasDerivAt (fun s => G χ F s θ) (Gs χ F s θ) s := by
  by_cases hs : s ∈ Ioo a b
  · have hFd : HasFDerivAt F (fderiv ℝ F (cyl s θ)) (cyl s θ) :=
      ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hcyl s hs θ))).hasFDerivAt
    have h1 := hFd.comp_hasDerivAt s (hasDerivAt_cyl_s s θ)
    have h2 := ((hχ.differentiable one_ne_zero s).hasDerivAt).ofReal_comp
    exact h2.mul h1
  · have hs' : s ∉ tsupport χ := fun h => hs (hχs h)
    have h0 : χ =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp hs'
    have hd : deriv χ s = 0 := by rw [h0.deriv_eq]; simp
    have hz : Gs χ F s θ = 0 := by simp [Gs, hd, image_eq_zero_of_notMem_tsupport hs']
    rw [hz]
    apply (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [h0] with x hx
    simp [G, hx]

theorem hasDerivAt_G_θ (s θ : ℝ) : HasDerivAt (fun θ => G χ F s θ) (Gθ χ F s θ) θ := by
  by_cases hs : s ∈ Ioo a b
  · have hFd : HasFDerivAt F (fderiv ℝ F (cyl s θ)) (cyl s θ) :=
      ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hcyl s hs θ))).hasFDerivAt
    have h1 := hFd.comp_hasDerivAt θ (hasDerivAt_cyl_θ s θ)
    exact h1.const_mul (χ s : ℂ)
  · have hs' : s ∉ tsupport χ := fun h => hs (hχs h)
    have hz : Gθ χ F s θ = 0 := by simp [Gθ, image_eq_zero_of_notMem_tsupport hs']
    rw [hz]
    apply (hasDerivAt_const θ (0 : ℂ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => G_eq_zero_of_not_mem hU hcyl hF hχ hχs hs' x

end Profile

/-! ### Shifted per-mode trace inequality -/

open ArithCoh.Jorgenson.Gluing.KreinAtlas in
theorem traceWeight_mul_norm_sq_le_at {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (ν s₀ : ℝ) :
    traceWeight ν * ‖g s₀‖ ^ 2 ≤
      (∫ s, ‖deriv g s - (ν : ℂ) * g s‖ ^ 2) + ∫ s, ‖g s‖ ^ 2 := by
  set g' : ℝ → ℂ := fun s => g (s + s₀)
  have hg' : ContDiff ℝ 1 g' := hg.comp (contDiff_id.add contDiff_const)
  have hc' : HasCompactSupport g' := by
    simpa [g'] using hc.comp_homeomorph (Homeomorph.addRight s₀)
  have h := traceWeight_mul_norm_sq_le hg' hc' ν
  have hd : ∀ s, deriv g' s = deriv g (s + s₀) := fun s => deriv_comp_add_const g s₀ s
  simp only [modeDbarEnergy, modeL2, hd, g', zero_add] at h
  rwa [integral_add_right_eq_self (fun s => ‖deriv g s - (ν : ℂ) * g s‖ ^ 2) s₀,
    integral_add_right_eq_self (fun s => ‖g s‖ ^ 2) s₀] at h

/-! ### The modes of the cut-off profile -/

section Modes

variable (χ : ℝ → ℝ) (F : ℂ → ℂ)

/-- `∂_s G + i ∂_θ G = 2 ∂_ζ̄ G`. -/
def Gbar (s θ : ℝ) : ℂ := Gs χ F s θ + Complex.I * Gθ χ F s θ

/-- The `n`-th Fourier mode `gₙ(s)` of `G(s, ·)`. -/
def gmode (n : ℤ) (s : ℝ) : ℂ := fourierCoeffOn neg_pi_lt_pi (G χ F s) n

theorem Gbar_eq (s θ : ℝ) :
    Gbar χ F s θ = ((deriv χ s : ℝ) : ℂ) * F (cyl s θ) +
      (χ s : ℂ) * (2 * (starRingEnd ℂ) (cyl s θ) * localDbar F (cyl s θ)) := by
  rw [Gbar, Gs, Gθ, localDbar, ← add_I_mul_apply_I_mul]
  ring

variable {χ F} {a b : ℝ} {U : Set ℂ} (hU : IsOpen U)
  (hcyl : ∀ s ∈ Ioo a b, ∀ θ, cyl s θ ∈ U) (hF : ContDiffOn ℝ 1 F U)
  (hχ : ContDiff ℝ 1 χ) (hχs : tsupport χ ⊆ Ioo a b)
include hU hcyl hF hχ hχs

theorem continuous_Gbar : Continuous (Function.uncurry (Gbar χ F)) :=
  (continuous_Gs hU hcyl hF hχ hχs).add (continuous_const.mul (continuous_Gθ hU hcyl hF hχ hχs))

theorem Gbar_eq_zero_of_not_mem {s : ℝ} (hs : s ∉ tsupport χ) (θ : ℝ) : Gbar χ F s θ = 0 := by
  have hd : deriv χ s = 0 := by
    by_contra h
    exact hs (support_deriv_subset h)
  simp [Gbar_eq, hd, image_eq_zero_of_notMem_tsupport hs]

theorem hasDerivAt_gmode (n : ℤ) (s : ℝ) :
    HasDerivAt (gmode χ F n) (fourierCoeffOn neg_pi_lt_pi (Gs χ F s) n) s :=
  hasDerivAt_fourierCoeffOn_param (continuous_G hU hcyl hF hχ hχs) (continuous_Gs hU hcyl hF hχ hχs)
    (hasDerivAt_G_s hU hcyl hF hχ hχs) n s

theorem deriv_gmode (n : ℤ) :
    deriv (gmode χ F n) = fun s => fourierCoeffOn neg_pi_lt_pi (Gs χ F s) n :=
  funext fun s => (hasDerivAt_gmode hU hcyl hF hχ hχs n s).deriv

theorem contDiff_gmode (n : ℤ) : ContDiff ℝ 1 (gmode χ F n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_gmode hU hcyl hF hχ hχs n s).differentiableAt, ?_⟩
  rw [deriv_gmode hU hcyl hF hχ hχs]
  exact continuous_fourierCoeffOn_param (continuous_Gs hU hcyl hF hχ hχs) n

theorem gmode_eq_zero_of_not_mem (n : ℤ) {s : ℝ} (hs : s ∉ tsupport χ) : gmode χ F n s = 0 := by
  have : G χ F s = fun _ => 0 := funext (G_eq_zero_of_not_mem hU hcyl hF hχ hχs hs)
  rw [gmode, this, fourierCoeffOn_zero_fun]

theorem hasCompactSupport_gmode (hχc : HasCompactSupport χ) (n : ℤ) :
    HasCompactSupport (gmode χ F n) :=
  hχc.mono' fun s hs => by
    by_contra h
    exact hs (gmode_eq_zero_of_not_mem hU hcyl hF hχ hχs n h)

/-- **The mode of `2∂_ζ̄ G`** is `gₙ' − n gₙ`. -/
theorem fourierCoeffOn_Gbar (n : ℤ) (s : ℝ) :
    fourierCoeffOn neg_pi_lt_pi (Gbar χ F s) n = deriv (gmode χ F n) s - (n : ℂ) * gmode χ F n s := by
  have hGs : Continuous (Gs χ F s) :=
    (continuous_Gs hU hcyl hF hχ hχs).comp (Continuous.prodMk_right s)
  have hGθ : Continuous (Gθ χ F s) :=
    (continuous_Gθ hU hcyl hF hχ hχs).comp (Continuous.prodMk_right s)
  have hper : G χ F s (-π) = G χ F s π := by simp [G, cyl_neg_pi]
  have hparts := fourierCoeffOn_deriv_periodic (hasDerivAt_G_θ hU hcyl hF hχ hχs s) hGθ hper n
  have e1 := fourierCoeffOn_add' (k₂ := fun θ => Complex.I * Gθ χ F s θ) hGs
    (continuous_const.mul hGθ) n
  have e2 := fourierCoeffOn_const_mul' (Gθ χ F s) Complex.I n
  rw [show Gbar χ F s = fun θ => Gs χ F s θ + Complex.I * Gθ χ F s θ from rfl, e1, e2, hparts,
    deriv_gmode hU hcyl hF hχ hχs]
  simp only [gmode]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Sum of the per-mode trace inequalities, then Parseval in `θ`.** -/
theorem sum_traceWeight_gmode_le (hχc : HasCompactSupport χ) (s₀ : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, KreinAtlas.traceWeight n * ‖gmode χ F n s₀‖ ^ 2 ≤
      ∫ s, (2 * π)⁻¹ * ∫ θ in -π..π, (‖Gbar χ F s θ‖ ^ 2 + ‖G χ F s θ‖ ^ 2) := by
  have hGc : ∀ s, Continuous (G χ F s) := fun s =>
    (continuous_G hU hcyl hF hχ hχs).comp (Continuous.prodMk_right s)
  have hGbc : ∀ s, Continuous (Gbar χ F s) := fun s =>
    (continuous_Gbar hU hcyl hF hχ hχs).comp (Continuous.prodMk_right s)
  -- integrability of the modewise densities
  have hint1 : ∀ n : ℤ, Integrable fun s => ‖fourierCoeffOn neg_pi_lt_pi (Gbar χ F s) n‖ ^ 2 := by
    intro n
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_fourierCoeffOn_param (continuous_Gbar hU hcyl hF hχ hχs) n).norm.pow 2) ?_
    refine hχc.mono' fun s hs => ?_
    by_contra h
    apply hs
    have : Gbar χ F s = fun _ => 0 := funext (Gbar_eq_zero_of_not_mem hU hcyl hF hχ hχs h)
    simp [this, fourierCoeffOn_zero_fun]
  have hint2 : ∀ n : ℤ, Integrable fun s => ‖gmode χ F n s‖ ^ 2 := fun n =>
    KreinAtlas.mode_integrable_norm_sq (contDiff_gmode hU hcyl hF hχ hχs n)
      (hasCompactSupport_gmode hU hcyl hF hχ hχs hχc n)
  have hint2' : ∀ n : ℤ, Integrable fun s => ‖fourierCoeffOn neg_pi_lt_pi (G χ F s) n‖ ^ 2 :=
    hint2
  have hRc : Continuous fun s => (2 * π)⁻¹ * ∫ θ in -π..π, (‖Gbar χ F s θ‖ ^ 2 + ‖G χ F s θ‖ ^ 2) := by
    refine continuous_const.mul ?_
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((continuous_Gbar hU hcyl hF hχ hχs).norm.pow 2).add
      ((continuous_G hU hcyl hF hχ hχs).norm.pow 2)
  have hRint : Integrable fun s => (2 * π)⁻¹ * ∫ θ in -π..π, (‖Gbar χ F s θ‖ ^ 2 + ‖G χ F s θ‖ ^ 2) := by
    refine hRc.integrable_of_hasCompactSupport (hχc.mono' fun s hs => ?_)
    by_contra h
    apply hs
    simp [Gbar_eq_zero_of_not_mem hU hcyl hF hχ hχs h, G_eq_zero_of_not_mem hU hcyl hF hχ hχs h]
  calc ∑ n ∈ S, KreinAtlas.traceWeight n * ‖gmode χ F n s₀‖ ^ 2
      ≤ ∑ n ∈ S, ((∫ s, ‖deriv (gmode χ F n) s - ((n : ℝ) : ℂ) * gmode χ F n s‖ ^ 2) +
          ∫ s, ‖gmode χ F n s‖ ^ 2) :=
        Finset.sum_le_sum fun n _ => traceWeight_mul_norm_sq_le_at
          (contDiff_gmode hU hcyl hF hχ hχs n) (hasCompactSupport_gmode hU hcyl hF hχ hχs hχc n) n s₀
    _ = ∑ n ∈ S, ∫ s, (‖fourierCoeffOn neg_pi_lt_pi (Gbar χ F s) n‖ ^ 2 +
          ‖fourierCoeffOn neg_pi_lt_pi (G χ F s) n‖ ^ 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_add (hint1 n) (hint2' n)]
        simp only [fourierCoeffOn_Gbar hU hcyl hF hχ hχs, Complex.ofReal_intCast, gmode]
    _ = ∫ s, ∑ n ∈ S, (‖fourierCoeffOn neg_pi_lt_pi (Gbar χ F s) n‖ ^ 2 +
          ‖fourierCoeffOn neg_pi_lt_pi (G χ F s) n‖ ^ 2) := by
        have := integral_finset_sum S fun n _ => (hint1 n).add (hint2' n)
        simp only [Pi.add_apply] at this
        exact this.symm
    _ ≤ _ := by
        refine integral_mono (integrable_finset_sum S fun n _ => (hint1 n).add (hint2' n)) hRint ?_
        intro s
        dsimp only
        rw [Finset.sum_add_distrib, intervalIntegral.integral_add, mul_add]
        · exact add_le_add (sum_sq_fourierCoeffOn_le (hGbc s) S) (sum_sq_fourierCoeffOn_le (hGc s) S)
        · exact ((hGbc s).norm.pow 2).intervalIntegrable _ _
        · exact ((hGc s).norm.pow 2).intervalIntegrable _ _

end Modes

/-! ### The change of variables `dz = e^{2s} ds dθ` -/

/-- Polar coordinates followed by `r = e^s`. -/
theorem integral_cyl_eq (Ψ : ℂ → ℝ)
    (hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p))
      (Ioi 0 ×ˢ Ioo (-π) π)) :
    ∫ z, Ψ z = ∫ s, ∫ θ in -π..π, Real.exp s ^ 2 * Ψ (cyl s θ) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hint
  rw [setIntegral_prod _ hint]
  set g : ℝ → ℝ := fun r => ∫ θ in Ioo (-π) π, (r, θ).1 • Ψ (Complex.polarCoord.symm (r, θ))
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  change ∫ r in Ioi 0, g r = _
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [g, abs_of_pos (Real.exp_pos s), smul_eq_mul]
  rw [← integral_const_mul, intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [polarCoord_symm_exp]
  ring

/-! ### The trace bound -/

theorem continuous_supported_mul_real {V : Set ℝ} (hV : IsOpen V) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφs : tsupport φ ⊆ V) {Φ : ℝ × ℝ → ℝ} (hΦ : ContinuousOn Φ (V ×ˢ univ)) :
    Continuous fun p : ℝ × ℝ => φ p.1 * Φ p := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 ∈ tsupport φ
  · exact (hφ.comp continuous_fst).continuousAt.mul
      (hΦ.continuousAt ((hV.prod isOpen_univ).mem_nhds ⟨hφs hp, mem_univ _⟩))
  · have h0 : φ =ᶠ[𝓝 p.1] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
    have h1 : ∀ᶠ q in 𝓝 p, φ q.1 = 0 := continuous_fst.continuousAt.eventually h0
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h1] with q hq
    simp [hq]

/-- The Fourier coefficients of `θ ↦ F(r₀ e^{iθ})`. -/
def circleCoeff (r₀ : ℝ) (F : ℂ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn neg_pi_lt_pi (fun θ => F (cyl (Real.log r₀) θ)) n

theorem cyl_log (r₀ θ : ℝ) (h : 0 < r₀) :
    cyl (Real.log r₀) θ = (r₀ : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [cyl, Real.exp_log h]

/-- The energy density `|∂_z̄ F|² + |F|²`. -/
def energyDensity (F : ℂ → ℂ) (z : ℂ) : ℝ := ‖localDbar F z‖ ^ 2 + ‖F z‖ ^ 2

theorem continuousOn_energyDensity {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ 1 F U) : ContinuousOn (energyDensity F) U := by
  have hd : ContinuousOn (localDbar F) U :=
    (dbarCoefficient.restrictScalars ℝ).continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact (hd.norm.pow 2).add (hF.continuousOn.norm.pow 2)

/-- **The `H^{1/2}` circle trace bound in a chart annulus.** For `0 < r₁ < r₀ < r₂` there is a
constant `C` such that for every `F` that is `C¹` on an open `U ⊇ {r₁ ≤ |z| ≤ r₂}` and every finite
set of frequencies,
`Σ_{n∈S} max(1,|n|) |F̂ₙ(r₀)|² ≤ C ∫_{r₁ ≤ |z| ≤ r₂} (|∂_z̄ F|² + |F|²)`. -/
theorem exists_circleCoeff_bound {r₁ r₀ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₀ : r₁ < r₀) (h₀₂ : r₀ < r₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U → annulus r₁ r₂ ⊆ U →
      ContDiffOn ℝ 1 F U → ∀ S : Finset ℤ,
        ∑ n ∈ S, KreinAtlas.traceWeight n * ‖circleCoeff r₀ F n‖ ^ 2 ≤
          C * ∫ z in annulus r₁ r₂, energyDensity F z := by
  have h₀ : 0 < r₀ := h₁.trans h₁₀
  have h₂ : 0 < r₂ := h₀.trans h₀₂
  set a := Real.log r₁
  set b := Real.log r₂
  set s₀ := Real.log r₀
  have ha : a < s₀ := Real.log_lt_log h₁ h₁₀
  have hb : s₀ < b := Real.log_lt_log h₀ h₀₂
  set m := min (s₀ - a) (b - s₀) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hma : m ≤ s₀ - a := min_le_left _ _
  have hmb : m ≤ b - s₀ := min_le_right _ _
  let χb : ContDiffBump s₀ := ⟨m / 4, m / 2, by positivity, by linarith⟩
  let ψb : ContDiffBump s₀ := ⟨m / 2, 3 * m / 4, by positivity, by linarith⟩
  set χ : ℝ → ℝ := ⇑χb
  set ψ : ℝ → ℝ := ⇑ψb
  have hχ : ContDiff ℝ 1 χ := χb.contDiff
  have hχc : HasCompactSupport χ := χb.hasCompactSupport
  have hχt : tsupport χ = Metric.closedBall s₀ (m / 2) := χb.tsupport_eq
  have hψt : tsupport ψ = Metric.closedBall s₀ (3 * m / 4) := ψb.tsupport_eq
  have hball : ∀ r, r ≤ 3 * m / 4 → Metric.closedBall s₀ r ⊆ Ioo a b := by
    intro r hr x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    constructor <;> linarith
  have hχs : tsupport χ ⊆ Ioo a b := hχt ▸ hball _ (by linarith)
  have hψs : tsupport ψ ⊆ Ioo a b := hψt ▸ hball _ le_rfl
  have hχ0 : χ s₀ = 1 := χb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hψχ : ∀ s ∈ tsupport χ, ψ s = 1 := fun s hs =>
    ψb.one_of_mem_closedBall (by rw [hχt] at hs; exact hs)
  obtain ⟨M, hM⟩ := (hχ.continuous_deriv le_rfl).bounded_above_of_compact_support hχc.deriv
  set C₀ : ℝ := 2 * M ^ 2 + 8 * r₂ ^ 2 + 1
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨(2 * π)⁻¹ * C₀ * (r₁ ^ 2)⁻¹, by positivity, ?_⟩
  intro U F hU hKU hF S
  have hcyl : ∀ s ∈ Ioo a b, ∀ θ, cyl s θ ∈ U := fun s hs θ =>
    hKU (cyl_mem_annulus h₁ (h₁₀.le.trans h₀₂.le) (Ioo_subset_Icc_self hs))
  have hΦc := continuousOn_energyDensity hU hF
  set Φ := energyDensity F
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z => by simp only [Φ, energyDensity]; positivity
  -- Step 1: the mode sum
  have step1 := sum_traceWeight_gmode_le hU hcyl hF hχ hχs hχc s₀ S
  have hg0 : ∀ n, gmode χ F n s₀ = circleCoeff r₀ F n := by
    intro n
    rw [gmode, circleCoeff]
    congr 1
    funext θ
    rw [G, hχ0, Complex.ofReal_one, one_mul]
  simp only [hg0] at step1
  -- Step 2: the pointwise bound
  have hpt : ∀ s θ, ‖Gbar χ F s θ‖ ^ 2 + ‖G χ F s θ‖ ^ 2 ≤ C₀ * (ψ s * Φ (cyl s θ)) := by
    intro s θ
    by_cases hs : s ∈ tsupport χ
    · rw [hψχ s hs, one_mul]
      have hχ1 : |χ s| ≤ 1 := by
        rw [abs_of_nonneg χb.nonneg]; exact χb.le_one
      have hcn : ‖cyl s θ‖ ≤ r₂ := by
        rw [norm_cyl]
        have := (hχs hs).2
        calc Real.exp s ≤ Real.exp b := Real.exp_le_exp.mpr this.le
          _ = r₂ := Real.exp_log h₂
      have hMs : |deriv χ s| ≤ M := by simpa using hM s
      have hGb : ‖Gbar χ F s θ‖ ≤ M * ‖F (cyl s θ)‖ + 2 * r₂ * ‖localDbar F (cyl s θ)‖ := by
        rw [Gbar_eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hMs (norm_nonneg _)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
            Complex.norm_conj]
          have : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [this]
          calc |χ s| * (2 * ‖cyl s θ‖ * ‖localDbar F (cyl s θ)‖)
              ≤ 1 * (2 * r₂ * ‖localDbar F (cyl s θ)‖) := by
                apply mul_le_mul hχ1 _ (by positivity) zero_le_one
                gcongr
            _ = _ := one_mul _
      have hG : ‖G χ F s θ‖ ≤ ‖F (cyl s θ)‖ := by
        rw [G, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hχ1
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hMs
      have e1 := pow_le_pow_left₀ (norm_nonneg _) hGb 2
      have e2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
      simp only [Φ, energyDensity, C₀]
      nlinarith [sq_nonneg (M * ‖F (cyl s θ)‖ - 2 * r₂ * ‖localDbar F (cyl s θ)‖),
        sq_nonneg ‖F (cyl s θ)‖, sq_nonneg ‖localDbar F (cyl s θ)‖, sq_nonneg M, sq_nonneg r₂]
    · rw [Gbar_eq_zero_of_not_mem hU hcyl hF hχ hχs hs, G_eq_zero_of_not_mem hU hcyl hF hχ hχs hs]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact mul_nonneg hC₀ (mul_nonneg ψb.nonneg (hΦ0 _))
  -- Step 3: integrate the pointwise bound
  have hQc : Continuous fun p : ℝ × ℝ => ψ p.1 * Φ (cyl p.1 p.2) :=
    continuous_supported_mul_real isOpen_Ioo ψb.continuous hψs
      (hΦc.comp continuous_cyl.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ univ) => hcyl p.1 hp.1 p.2)
  have hQint : Integrable fun s => ∫ θ in -π..π, ψ s * Φ (cyl s θ) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s θ => ψ s * Φ (cyl s θ)) hQc _ _).integrable_of_hasCompactSupport ?_
    refine ψb.hasCompactSupport.mono' fun s hs => ?_
    by_contra h
    apply hs
    have h0 : ψ s = 0 := image_eq_zero_of_notMem_tsupport h
    simp [h0]
  have hLc : Continuous fun s =>
      (2 * π)⁻¹ * ∫ θ in -π..π, (‖Gbar χ F s θ‖ ^ 2 + ‖G χ F s θ‖ ^ 2) := by
    refine continuous_const.mul ?_
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((continuous_Gbar hU hcyl hF hχ hχs).norm.pow 2).add
      ((continuous_G hU hcyl hF hχ hχs).norm.pow 2)
  have step3 : ∫ s, (2 * π)⁻¹ * ∫ θ in -π..π, (‖Gbar χ F s θ‖ ^ 2 + ‖G χ F s θ‖ ^ 2) ≤
      (2 * π)⁻¹ * C₀ * ∫ s, ∫ θ in -π..π, ψ s * Φ (cyl s θ) := by
    rw [mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => ?_)
      ((hQint.const_mul _).const_mul _) (Eventually.of_forall fun s => ?_)
    · refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg neg_pi_lt_pi.le
        fun θ _ => by positivity)
    · dsimp only
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on neg_pi_lt_pi.le ?_ ?_ fun θ _ => hpt s θ
      · exact ((((continuous_Gbar hU hcyl hF hχ hχs).comp (Continuous.prodMk_right s)).norm.pow
          2).add (((continuous_G hU hcyl hF hχ hχs).comp
            (Continuous.prodMk_right s)).norm.pow 2)).intervalIntegrable _ _
      · exact (continuous_const.mul (hQc.comp (Continuous.prodMk_right s))).intervalIntegrable _ _
  -- Step 4: back to the plane
  set Ψ : ℂ → ℝ := fun z => ψ (Real.log ‖z‖) * Φ z / ‖z‖ ^ 2
  have hψlog : ∀ z : ℂ, ψ (Real.log ‖z‖) ≠ 0 → z ≠ 0 → z ∈ annulus r₁ r₂ ∧ r₁ < ‖z‖ := by
    intro z hz hz0
    have hl := hψs (subset_tsupport _ hz)
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have e1 : r₁ < ‖z‖ := by
      have := Real.exp_lt_exp.mpr hl.1
      rwa [Real.exp_log h₁, Real.exp_log hn] at this
    have e2 : ‖z‖ < r₂ := by
      have := Real.exp_lt_exp.mpr hl.2
      rwa [Real.exp_log h₂, Real.exp_log hn] at this
    exact ⟨⟨e1.le, e2.le⟩, e1⟩
  have hcv : ∫ z, Ψ z = ∫ s, ∫ θ in -π..π, ψ s * Φ (cyl s θ) := by
    rw [integral_cyl_eq]
    · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Ψ, norm_cyl, Real.log_exp]
      field_simp
    · -- integrability in polar coordinates
      set ρ₁ := Real.exp (s₀ - 3 * m / 4)
      set ρ₂ := Real.exp (s₀ + 3 * m / 4)
      have hρ₁ : 0 < ρ₁ := Real.exp_pos _
      have hsub : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc (-π) π,
          Complex.polarCoord.symm p ∈ U ∧ Complex.polarCoord.symm p ≠ 0 := by
        intro p hp
        have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos (hρ₁.trans_le hp.1.1)]
        have hr₁ : r₁ ≤ ρ₁ := by
          rw [← Real.exp_log h₁]; exact Real.exp_le_exp.mpr (by linarith)
        have hr₂ : ρ₂ ≤ r₂ := by
          rw [← Real.exp_log h₂]; exact Real.exp_le_exp.mpr (by linarith)
        refine ⟨hKU ⟨?_, ?_⟩, ?_⟩
        · rw [hn]; linarith [hp.1.1]
        · rw [hn]; linarith [hp.1.2]
        · rw [← norm_ne_zero_iff, hn]; exact (hρ₁.trans_le hp.1.1).ne'
      have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 • Ψ (Complex.polarCoord.symm p))
          (Icc ρ₁ ρ₂ ×ˢ Icc (-π) π) := by
        have hps : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
          simp only [Complex.polarCoord_symm_apply]; fun_prop
        refine continuousOn_fst.smul ?_
        refine ContinuousOn.div ?_ ?_ ?_
        · refine ContinuousOn.mul ?_ ?_
          · refine ψb.continuous.comp_continuousOn (ContinuousOn.log ?_ ?_)
            · exact hps.norm.continuousOn
            · intro p hp; exact norm_ne_zero_iff.mpr (hsub p hp).2
          · exact hΦc.comp hps.continuousOn fun p hp => (hsub p hp).1
        · exact (hps.norm.pow 2).continuousOn
        · intro p hp; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hsub p hp).2)
      refine (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).of_forall_diff_eq_zero
        ((measurableSet_Ioi).prod measurableSet_Ioo) ?_
      intro p ⟨hp, hpC⟩
      have hp1 : 0 < p.1 := hp.1
      have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      have hnot : p.1 ∉ Icc ρ₁ ρ₂ := fun h => hpC ⟨h, Ioo_subset_Icc_self hp.2⟩
      have hψ0 : ψ (Real.log p.1) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [hψt, Metric.mem_closedBall, Real.dist_eq, abs_le]
        intro h
        apply hnot
        constructor
        · rw [← Real.exp_log hp1]; exact Real.exp_le_exp.mpr (by linarith [h.1])
        · rw [← Real.exp_log hp1]; exact Real.exp_le_exp.mpr (by linarith [h.2])
      simp [Ψ, hψ0]
  have step4 : ∫ z, Ψ z ≤ (r₁ ^ 2)⁻¹ * ∫ z in annulus r₁ r₂, Φ z := by
    have hint : IntegrableOn Φ (annulus r₁ r₂) :=
      (hΦc.mono hKU).integrableOn_compact (isCompact_annulus r₁ r₂)
    rw [← integral_indicator ((isCompact_annulus r₁ r₂).isClosed.measurableSet),
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_)
      ((hint.integrable_indicator ((isCompact_annulus r₁ r₂).isClosed.measurableSet)).const_mul _)
      (Eventually.of_forall fun z => ?_)
    · exact div_nonneg (mul_nonneg ψb.nonneg (hΦ0 z)) (by positivity)
    · dsimp only [Ψ]
      by_cases hz : ψ (Real.log ‖z‖) = 0
      · rw [hz, zero_mul, zero_div]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun z _ => hΦ0 z) z)
      by_cases hz0 : z = 0
      · simp [hz0]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun z _ => hΦ0 z) _)
      obtain ⟨hzK, hzr⟩ := hψlog z hz hz0
      rw [indicator_of_mem hzK]
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [div_le_iff₀ (by positivity)]
      have hψ1 : ψ (Real.log ‖z‖) ≤ 1 := ψb.le_one
      have hr2 : r₁ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ h₁.le hzr.le 2
      calc ψ (Real.log ‖z‖) * Φ z ≤ 1 * Φ z := mul_le_mul_of_nonneg_right hψ1 (hΦ0 z)
        _ = (r₁ ^ 2)⁻¹ * Φ z * r₁ ^ 2 := by field_simp
        _ ≤ (r₁ ^ 2)⁻¹ * Φ z * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hr2 (mul_nonneg (by positivity) (hΦ0 z))
  calc ∑ n ∈ S, KreinAtlas.traceWeight n * ‖circleCoeff r₀ F n‖ ^ 2
      ≤ _ := step1
    _ ≤ _ := step3
    _ = (2 * π)⁻¹ * C₀ * ∫ z, Ψ z := by rw [hcv]
    _ ≤ (2 * π)⁻¹ * C₀ * ((r₁ ^ 2)⁻¹ * ∫ z in annulus r₁ r₂, Φ z) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = _ := by ring

end ArithCoh.Jorgenson.Gluing.NeckTrace
