module

public import RequestProject.Jorgenson.Gluing.CapRobinDerivWronskian
public import RequestProject.Jorgenson.Gluing.CapModeExist
public import RequestProject.Jorgenson.Gluing.ConvergenceDerivEntries

/-!
# The Robin datum of the cap mode solutions is differentiable in `μ`, with `0 ≤ ∂μ b ≤ 4 M_δ`

For `δ > 0`, the Robin datum of the constructed cap mode solutions (`capModeSolutions`) at
`S₀ = log(√2 δ)` is, as a function of `μ`, `capRobin hδ μ n` (`= robin n` for `μ ≥ 0`, `0`
otherwise). Writing `u = e^{φ/2} v` with `v'' = V_μ v`, `V_μ = V_0 + 4μ e^{2φ}`,
`robin = v'(S₀)/v(S₀) + φ'(S₀)/2`, and for `μ, μ' ≥ 0` the Wronskian identity
(`wronskian_eq_integral`) gives the exact **difference formula** (`capRobin_sub`)

  `b(μ') − b(μ) = 4(μ' − μ) ∫_{-∞}^{S₀} e^{2φ} r_μ r_{μ'}`,   `r_μ(t) = v_μ(t)/v_μ(S₀) ∈ (0, 1]`.

The log-ratio bound (`abs_log_ratio_le`) gives `r_{μ'}(t) → r_μ(t)` as `μ' → μ`, and dominated
convergence (majorant `e^{2φ}`) gives

* **`capRobin_hasDerivAt`**: `HasDerivAt (fun m => capRobin hδ m n) (capRobinDeriv hδ μ n) μ`
  for `μ > 0`, with `capRobinDeriv hδ μ n = 4 ∫_{-∞}^{S₀} e^{2φ} r_μ² ∈ [0, 4 M_δ]`,
  `M_δ = ∫_{-∞}^{S₀} e^{2φ}`;
* **`capRobin_nonneg`**: `0 ≤ capRobin hδ μ n` (Lichnerowicz, `robin_nonneg`);
* **`capRobin_deriv_le`**: `|capRobinDeriv hδ μ n| ≤ capRobinConst δ · κ_ν(μ)`,
  `capRobinConst δ = 8 M_δ` (using `κ_ν ≥ ½`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

namespace ArithCoh.Jorgenson.Gluing.CapRobinDeriv

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.CollarDtN

/-- The Robin cut `S₀ = log(√2 δ)`. -/
def capS₀ (δ : ℝ) : ℝ := Real.log (Real.sqrt 2 * δ)

/-- The `μ`-coefficient of the cap mode potential, `e^{2φ}` (`V_μ = V_0 + 4μ e^{2φ}`). -/
def capE (δ : ℝ) (t : ℝ) : ℝ := Real.exp (2 * capPhi δ t)

/-- The conjugated cap mode potential `V_μ`. -/
def capV (δ μ : ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  capModePotential ((n : ℝ) + 1 / 2) μ (capPhi δ) (capPhiD δ) (capPhiDD δ) s

/-- **The Robin datum of the cap mode solutions, as a function of `μ`** (`0` for `μ < 0`). -/
def capRobin {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : ℝ :=
  if h : 0 ≤ μ then (capModeSolutions hδ h (capS₀ δ)).robin n else 0

/-- The normalized conjugated mode solution `r_μ(t) = v_μ(t)/v_μ(S₀)` (`0` for `μ < 0`). -/
def capR {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  if h : 0 ≤ μ then capConjV hδ h n t / capConjV hδ h n (capS₀ δ) else 0

/-- **The `μ`-derivative of the Robin datum**: `4 ∫_{-∞}^{S₀} e^{2φ} r_μ²`. -/
def capRobinDeriv {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : ℝ :=
  4 * ∫ t in Iic (capS₀ δ), capE δ t * capR hδ μ n t ^ 2

/-- The constant `D = 8 ∫_{-∞}^{S₀} e^{2φ}` of `|∂μ b| ≤ D κ_ν`. -/
def capRobinConst (δ : ℝ) : ℝ := 8 * ∫ t in Iic (capS₀ δ), capE δ t

/-! ### Basic facts -/

theorem capE_pos (δ t : ℝ) : 0 < capE δ t := Real.exp_pos _

theorem capE_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capE δ) := by
  have := capPhi_continuous hδ
  unfold capE; fun_prop

theorem capV_add (δ μ μ' : ℝ) (n : ℤ) (s : ℝ) :
    capV δ μ' n s = capV δ μ n s + 4 * (μ' - μ) * capE δ s := by
  unfold capV capModePotential capE; ring

theorem capV_nonneg {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) (s : ℝ) : 0 ≤ capV δ μ n s :=
  capModePotential_nonneg hμ (capPhiDD_nonpos hδ s)

theorem capE_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ t, |capE δ t| ≤ C * Real.exp (2 * t) := by
  obtain ⟨C₀, -, h₀⟩ := capModeQ_bound hδ (le_refl (0 : ℝ)) 0
  obtain ⟨C₁, -, h₁⟩ := capModeQ_bound hδ zero_le_one 0
  refine ⟨(C₀ + C₁) / 4, fun t => ?_⟩
  have e : capE δ t = (capModeQ δ 1 0 t - capModeQ δ 0 0 t) / 4 := by
    unfold capE capModeQ capModePotential; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := abs_sub (capModeQ δ 1 0 t) (capModeQ δ 0 0 t)
  have := h₀ t
  have := h₁ t
  have he := Real.exp_pos (2 * t)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  nlinarith

theorem capE_integrableOn {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : IntegrableOn (capE δ) (Iic r) := by
  obtain ⟨C, hC⟩ := capE_bound hδ
  exact integrableOn_of_abs_le_exp (capE_continuous hδ) hC r

theorem capConjV_isTipSol {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    IsTipSol |(n : ℝ)| (capV δ μ n) (capConjV hδ hμ n) (capConjV' hδ hμ n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := capConjV_spec hδ hμ n
  exact ⟨h1, h2, h3, h4, h5⟩

/-- For `μ' ≥ 0`, the solution at `μ'` is a tip solution of `V_μ + 4(μ' − μ) e^{2φ}`. -/
theorem capConjV_isTipSol' {δ μ' : ℝ} (hδ : 0 < δ) (hμ' : 0 ≤ μ') (μ : ℝ) (n : ℤ) :
    IsTipSol |(n : ℝ)| (fun s => capV δ μ n s + 4 * (μ' - μ) * capE δ s)
      (capConjV hδ hμ' n) (capConjV' hδ hμ' n) := by
  have h := capConjV_isTipSol hδ hμ' n
  have e : (fun s => capV δ μ n s + 4 * (μ' - μ) * capE δ s) = capV δ μ' n :=
    funext fun s => (capV_add δ μ μ' n s).symm
  rw [e]; exact h

theorem capR_eq {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) (t : ℝ) :
    capR hδ μ n t = capConjV hδ hμ n t / capConjV hδ hμ n (capS₀ δ) := by
  rw [capR, dif_pos hμ]

theorem capR_nonneg {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) (t : ℝ) : 0 ≤ capR hδ μ n t := by
  by_cases hμ : 0 ≤ μ
  · rw [capR_eq hδ hμ]; exact ((capConjV_isTipSol hδ hμ n).div_pos _ _).le
  · rw [capR, dif_neg hμ]

theorem capR_pos {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) (t : ℝ) : 0 < capR hδ μ n t := by
  rw [capR_eq hδ hμ]; exact (capConjV_isTipSol hδ hμ n).div_pos _ _

theorem capR_le_one {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) {t : ℝ} (ht : t ≤ capS₀ δ) :
    capR hδ μ n t ≤ 1 := by
  by_cases hμ : 0 ≤ μ
  · rw [capR_eq hδ hμ]; exact (capConjV_isTipSol hδ hμ n).div_le_one (capV_nonneg hδ hμ n) ht
  · rw [capR, dif_neg hμ]; norm_num

theorem capR_continuous {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : Continuous (capR hδ μ n) := by
  by_cases hμ : 0 ≤ μ
  · have e : capR hδ μ n = fun t => capConjV hδ hμ n t / capConjV hδ hμ n (capS₀ δ) :=
      funext (capR_eq hδ hμ n)
    rw [e]; exact (capConjV_isTipSol hδ hμ n).continuous.div_const _
  · have e : capR hδ μ n = fun _ => 0 := funext fun t => by rw [capR, dif_neg hμ]
    rw [e]; exact continuous_const

/-- `robin = v'(S₀)/v(S₀) + φ'(S₀)/2`. -/
theorem capRobin_eq {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    capRobin hδ μ n = capConjV' hδ hμ n (capS₀ δ) / capConjV hδ hμ n (capS₀ δ) +
      capPhiD δ (capS₀ δ) / 2 := by
  rw [capRobin, dif_pos hμ]
  have hne := (capConjV_isTipSol hδ hμ n).hne (capS₀ δ)
  simp only [CapModeSolutions.robin, capModeSolutions, capUnconj, capUnconjD]
  rw [← capS₀]
  field_simp [(Real.exp_pos (capPhi δ (capS₀ δ) / 2)).ne']

/-- `capRobin` is the Robin datum of `capModeSolutions hδ hμ S`, for any cut `S`. -/
theorem capRobin_eq_robin {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (S : ℝ) (n : ℤ) :
    capRobin hδ μ n = (capModeSolutions hδ hμ S).robin n := by
  rw [capRobin, dif_pos hμ]; rfl

/-! ### The three hypotheses -/

theorem capRobin_nonneg {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : 0 ≤ capRobin hδ μ n := by
  by_cases hμ : 0 ≤ μ
  · rw [capRobin, dif_pos hμ]
    exact (capModeSolutions hδ hμ (capS₀ δ)).robin_nonneg hδ hμ (le_refl _) n
  · rw [capRobin, dif_neg hμ]

/-- **The difference formula**: `b(μ') − b(μ) = 4(μ' − μ) ∫_{-∞}^{S₀} e^{2φ} r_μ r_{μ'}`. -/
theorem capRobin_sub {δ μ μ' : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (n : ℤ) :
    capRobin hδ μ' n - capRobin hδ μ n =
      4 * (μ' - μ) * ∫ t in Iic (capS₀ δ), capE δ t * (capR hδ μ n t * capR hδ μ' n t) := by
  obtain ⟨C, hC⟩ := capE_bound hδ
  have hv := capConjV_isTipSol hδ hμ n
  have hw := capConjV_isTipSol' hδ hμ' μ n
  have hW := wronskian_eq_integral (capE_continuous hδ) hC (capV_nonneg hδ hμ n)
    (fun s => by rw [← capV_add]; exact capV_nonneg hδ hμ' n s) hv hw (capS₀ δ)
  have hvS := hv.hne (capS₀ δ)
  have hwS := hw.hne (capS₀ δ)
  have e : ∀ t, capE δ t * (capR hδ μ n t * capR hδ μ' n t) =
      capE δ t * (capConjV hδ hμ n t * capConjV hδ hμ' n t) /
        (capConjV hδ hμ n (capS₀ δ) * capConjV hδ hμ' n (capS₀ δ)) := fun t => by
    rw [capR_eq hδ hμ, capR_eq hδ hμ']; field_simp
  simp_rw [e]
  rw [integral_div, capRobin_eq hδ hμ, capRobin_eq hδ hμ', ← mul_div_assoc, ← hW]
  field_simp
  ring

/-- The ratio `r_{μ'}(t) → r_μ(t)` as `μ' → μ` (`μ > 0`, `t ≤ S₀`). -/
theorem tendsto_capR {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (n : ℤ) {t : ℝ} (ht : t ≤ capS₀ δ) :
    Tendsto (fun y => capR hδ y n t) (𝓝 μ) (𝓝 (capR hδ μ n t)) := by
  obtain ⟨C, hC⟩ := capE_bound hδ
  set M := ∫ x in Iic (capS₀ δ), capE δ x
  have hpos : ∀ᶠ y in 𝓝 μ, 0 ≤ y := (lt_mem_nhds hμ).mono fun y hy => hy.le
  have hlog : ∀ y, 0 ≤ y →
      |Real.log (capR hδ y n t) - Real.log (capR hδ μ n t)| ≤
        |4 * (y - μ)| * M * (capS₀ δ - t) := by
    intro y hy
    have hv := capConjV_isTipSol hδ hμ.le n
    have hw := capConjV_isTipSol' hδ hy μ n
    have h := abs_log_ratio_le (capE_continuous hδ) hC (fun t => (capE_pos δ t).le)
      (capV_nonneg hδ hμ.le n) (fun s => by rw [← capV_add]; exact capV_nonneg hδ hy n s)
      hv hw ht
    rw [← Real.log_div (capR_pos hδ hy n t).ne' (capR_pos hδ hμ.le n t).ne',
      capR_eq hδ hy, capR_eq hδ hμ.le]
    convert h using 3
    have := hv.hne t; have := hv.hne (capS₀ δ); have := hw.hne t; have := hw.hne (capS₀ δ)
    field_simp
  have hlim : Tendsto (fun y => Real.log (capR hδ y n t)) (𝓝 μ)
      (𝓝 (Real.log (capR hδ μ n t))) := by
    have hb : Tendsto (fun y => |4 * (y - μ)| * M * (capS₀ δ - t)) (𝓝 μ) (𝓝 0) := by
      have : Continuous fun y : ℝ => |4 * (y - μ)| * M * (capS₀ δ - t) := by fun_prop
      simpa using this.tendsto μ
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hb)
    filter_upwards [hpos] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact hlog y hy
  have h := (Real.continuous_exp.tendsto _).comp hlim
  rw [Function.comp_def, Real.exp_log (capR_pos hδ hμ.le n t)] at h
  refine h.congr' ?_
  filter_upwards [hpos] with y hy
  exact Real.exp_log (capR_pos hδ hy n t)

/-- **`∂μ capRobin = capRobinDeriv`** for `μ > 0`. -/
theorem capRobin_hasDerivAt {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (n : ℤ) :
    HasDerivAt (fun m => capRobin hδ m n) (capRobinDeriv hδ μ n) μ := by
  rw [hasDerivAt_iff_tendsto_slope]
  let S := capS₀ δ
  set F : ℝ → ℝ → ℝ := fun y t => 4 * (capE δ t * (capR hδ μ n t * capR hδ y n t))
  have hpos : ∀ᶠ y in 𝓝[≠] μ, 0 ≤ y :=
    nhdsWithin_le_nhds ((lt_mem_nhds hμ).mono fun y hy => hy.le)
  have hslope : ∀ᶠ y in 𝓝[≠] μ, slope (fun m => capRobin hδ m n) μ y =
      ∫ t in Iic S, F y t := by
    filter_upwards [hpos, self_mem_nhdsWithin] with y hy hne
    rw [slope_def_field, capRobin_sub hδ hμ.le hy, integral_const_mul]
    show _ = 4 * ∫ t in Iic (capS₀ δ), _
    have : y - μ ≠ 0 := sub_ne_zero.mpr hne
    field_simp
  have hlim : Tendsto (fun y => ∫ t in Iic S, F y t) (𝓝[≠] μ)
      (𝓝 (∫ t in Iic S, 4 * (capE δ t * (capR hδ μ n t * capR hδ μ n t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 4 * capE δ t)
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      ((capE_integrableOn hδ S).const_mul 4) ?_
    · exact (continuous_const.mul ((capE_continuous hδ).mul
        ((capR_continuous hδ μ n).mul (capR_continuous hδ y n)))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      have ht' : t ≤ S := ht
      have h1 := capR_nonneg hδ μ n t
      have h2 := capR_nonneg hδ y n t
      have h3 := capR_le_one hδ μ n ht'
      have h4 := capR_le_one hδ y n ht'
      have hE := capE_pos δ t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : capR hδ μ n t * capR hδ y n t ≤ 1 := by nlinarith
      nlinarith
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      exact (((tendsto_capR hδ hμ n ht).const_mul (capR hδ μ n t)).const_mul
        (capE δ t)).const_mul 4 |>.mono_left nhdsWithin_le_nhds
  have hval : (∫ t in Iic S, 4 * (capE δ t * (capR hδ μ n t * capR hδ μ n t))) =
      capRobinDeriv hδ μ n := by
    rw [capRobinDeriv, integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; ring
  rw [hval] at hlim
  exact hlim.congr' (hslope.mono fun y hy => hy.symm)

theorem capRobinDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) :
    0 ≤ capRobinDeriv hδ μ n :=
  mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Iic fun t _ =>
    mul_nonneg (capE_pos δ t).le (sq_nonneg _))

theorem capRobinDeriv_le {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) :
    capRobinDeriv hδ μ n ≤ 4 * ∫ t in Iic (capS₀ δ), capE δ t := by
  rw [capRobinDeriv]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ (capE_integrableOn hδ _)
    measurableSet_Iic fun t ht => ?_) (by norm_num)
  · refine Integrable.mono' (capE_integrableOn hδ _)
      ((capE_continuous hδ).mul ((capR_continuous hδ μ n).pow 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := capR_nonneg hδ μ n t
    have h3 := capR_le_one hδ μ n (t := t) ht
    have hE := capE_pos δ t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : capR hδ μ n t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have h1 := capR_nonneg hδ μ n t
    have h3 := capR_le_one hδ μ n (t := t) ht
    have hE := capE_pos δ t
    have : capR hδ μ n t ^ 2 ≤ 1 := by nlinarith
    nlinarith

theorem capRobinConst_nonneg (δ : ℝ) : 0 ≤ capRobinConst δ :=
  mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Iic fun t _ => (capE_pos δ t).le)

/-- **`|∂μ b| ≤ D κ_ν(μ)`** with `D = capRobinConst δ = 8 ∫_{-∞}^{S₀} e^{2φ}`. -/
theorem capRobin_deriv_le {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    |capRobinDeriv hδ μ n| ≤ capRobinConst δ * collarKappa ((n : ℝ) + 1 / 2) μ := by
  rw [abs_of_nonneg (capRobinDeriv_nonneg hδ μ n)]
  have h1 := capRobinDeriv_le hδ μ n
  have hκ := Convergence.half_le_collarKappa n hμ
  have hM : 0 ≤ ∫ t in Iic (capS₀ δ), capE δ t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => (capE_pos δ t).le
  rw [capRobinConst]
  nlinarith

end ArithCoh.Jorgenson.Gluing.CapRobinDeriv
