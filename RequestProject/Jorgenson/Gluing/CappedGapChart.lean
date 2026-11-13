module

public import RequestProject.Jorgenson.Gluing.CappedUniformGapCyl
public import RequestProject.Jorgenson.Gluing.CappedHSChart

/-!
# The cap-side Poincaré inequality in the chart (uniform gap, capped side, chart link)

`CappedUniformGapCyl` proves the cap-side Poincaré inequality with gap `1/64` for the cylinder
energies `capCylEnergy`, `capCylMass` of a frame `G` with a tip hypothesis. Here the link to the
chart:

* `capG δ F = e^{-φ/2} · cylFrame ½ F` (with `capGs`, `capGθ`), the unitary NS frame of a chart
  function `F` on the convex cap `capProfile' δ` (`φ = capPhi δ`), is `CylinderC1`
  (`capFrame_cylinderC1`);
* the **pointwise chart identities** (`capProfile'` generalisation of the flat-collar identities
  `fc_dbarDensity_cyl`, `fc_scalarDensity_cyl`): with the spin weights `Ar = ρ`, `Hm = ρ^{-1/2}`,
  `ρ = capProfile' δ`, `e^{2s} Hm |∂̄F|² = ¼ |G_s + (φ'/2) G + i G_θ|²` and
  `e^{2s} Ar Hm |F|² = e^{2φ} |G|²` (`cap_dbar_cyl`, `cap_mass_cyl`);
* `CapDisc`: a chart `j` whose closed disc `|z| ≤ R` carries the cap profile `capProfile' δ`;
  `CapDisc.energy_ann`, `CapDisc.mass_ann`: the chart integrals over `{ρ₁ < |z| ≤ ρ₂}` are
  `capCylEnergy`, `capCylMass` on `[log ρ₁, log ρ₂]`; `CapDisc.tendsto_energy`,
  `CapDisc.tendsto_mass`: as the inner radius goes to `0` they tend to the disc integrals;
* `capG_tip`: the tip hypothesis `htip` of `capCyl_poincare_tip` for a chart function continuous
  at `0`, with `c(s) = e^{(s−φ)/2} F(0)`;
* **`CapDisc.poincare`**: for every smooth section whose chart representative vanishes on the
  circle `|z| = r` (`0 < r ≤ R`),
  `(1/64) ∫_{|z| ≤ r} (L² density) ≤ ∫_{|z| ≤ r} (∂̄ density)`; the constant is absolute
  (independent of `δ`, i.e. of the cap length).
-/

@[expose] public noncomputable section

open scoped Real Topology Interval ContDiff
open Set MeasureTheory Filter Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.UniformGap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedGapChart

/-! ### Multiplying a cylinder triple by a weight in `s` -/

theorem cylinderC1_mulReal {τ a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
    {m m' : ℝ → ℝ} (hm : ∀ s, HasDerivAt m (m' s) s) (hm' : Continuous m') :
    CylinderC1 τ a b (fun s θ => (m s : ℂ) * G s θ)
      (fun s θ => (m s : ℂ) * Gs s θ + (m' s : ℂ) * G s θ)
      (fun s θ => (m s : ℂ) * Gθ s θ) := by
  have hmc : Continuous m := continuous_iff_continuousAt.mpr fun s => (hm s).continuousAt
  have hM : ContinuousOn (fun p : ℝ × ℝ => (m p.1 : ℂ)) (Ioo a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp (hmc.comp continuous_fst)).continuousOn
  have hM' : ContinuousOn (fun p : ℝ × ℝ => (m' p.1 : ℂ)) (Ioo a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp (hm'.comp continuous_fst)).continuousOn
  refine ⟨hM.mul hG.cont, (hM.mul hG.cont_s).add (hM'.mul hG.cont), hM.mul hG.cont_θ,
    fun s hs θ => ?_, fun s hs θ => (hG.deriv_θ s hs θ).const_mul _, fun s hs => ?_⟩
  · have := ((hm s).ofReal_comp).mul (hG.deriv_s s hs θ)
    convert this using 1; ring
  · simp only [hG.twist s hs]; ring

/-! ### The unitary NS frame on the cap -/

/-- The weight `e^{-φ/2}`. -/
def capW (δ s : ℝ) : ℝ := Real.exp (-(capPhi δ s / 2))

/-- Its derivative `-(φ'/2) e^{-φ/2}`. -/
def capW' (δ s : ℝ) : ℝ := -(capPhiD δ s / 2) * capW δ s

theorem capW_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : HasDerivAt (capW δ) (capW' δ s) s := by
  have h1 : HasDerivAt (fun x => -(capPhi δ x / 2)) (-(capPhiD δ s / 2)) s :=
    ((capPhi_hasDerivAt hδ s).div_const 2).neg
  have h := h1.exp
  show HasDerivAt (fun x => Real.exp (-(capPhi δ x / 2)))
    (-(capPhiD δ s / 2) * Real.exp (-(capPhi δ s / 2))) s
  convert h using 1
  ring

theorem capW_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capW δ) :=
  continuous_iff_continuousAt.mpr fun s => (capW_hasDerivAt hδ s).continuousAt

theorem capW'_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capW' δ) :=
  ((capPhiD_contDiff hδ).continuous.div_const 2).neg.mul (capW_continuous hδ)

/-- The unitary NS frame `G = e^{-φ/2} · cylFrame ½ F` of a chart function on the cap. -/
def capG (δ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) : ℂ := (capW δ s : ℂ) * cylFrame (1 / 2) F s θ

/-- `∂_s G`. -/
def capGs (δ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) : ℂ :=
  (capW δ s : ℂ) * cylFrameS (1 / 2) F s θ + (capW' δ s : ℂ) * cylFrame (1 / 2) F s θ

/-- `∂_θ G`. -/
def capGθ (δ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) : ℂ := (capW δ s : ℂ) * cylFrameθ (1 / 2) F s θ

/-- **The cap frame is in the regularity class** wherever the chart function is `C¹`. -/
theorem capFrame_cylinderC1 {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (hcyl : ∀ s ∈ Ioo a b, ∀ θ, cyl s θ ∈ U) :
    CylinderC1 (1 / 2) a b (capG δ F) (capGs δ F) (capGθ δ F) :=
  cylinderC1_mulReal (cylinderC1_cylFrame (1 / 2) hU hF hcyl) (capW_hasDerivAt hδ)
    (capW'_continuous hδ)

/-- `G_s + (φ'/2) G + i G_θ = e^{-φ/2} (g_s + i g_θ)`. -/
theorem capGs_add {δ : ℝ} (F : ℂ → ℂ) (s θ : ℝ) :
    capGs δ F s θ + ((capPhiD δ s / 2 : ℝ) : ℂ) * capG δ F s θ + Complex.I * capGθ δ F s θ =
      (capW δ s : ℂ) * (cylFrameS (1 / 2) F s θ + Complex.I * cylFrameθ (1 / 2) F s θ) := by
  simp only [capGs, capG, capGθ, capW']
  push_cast
  ring

/-! ### The conformal factor at `z = e^{s+iθ}` -/

theorem capProfile'_cyl {δ : ℝ} (hδ : 0 < δ) (s θ : ℝ) :
    capProfile' δ (cyl s θ) = Real.exp (capPhi δ s - s) ^ 2 := by
  have h := exp_two_capPhi hδ (norm_cyl s θ)
  rw [norm_cyl] at h
  have hs : 0 < Real.exp s := Real.exp_pos s
  have e1 : Real.exp (capPhi δ s - s) ^ 2 * Real.exp s ^ 2 = Real.exp (2 * capPhi δ s) := by
    rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have : capProfile' δ (cyl s θ) * Real.exp s ^ 2 = Real.exp (capPhi δ s - s) ^ 2 *
      Real.exp s ^ 2 := by rw [e1, h]; ring
  exact mul_right_cancel₀ (pow_ne_zero 2 hs.ne') this

theorem sqrt_capProfile'_cyl {δ : ℝ} (hδ : 0 < δ) (s θ : ℝ) :
    Real.sqrt (capProfile' δ (cyl s θ)) = Real.exp (capPhi δ s - s) := by
  rw [capProfile'_cyl hδ, Real.sqrt_sq (Real.exp_pos _).le]

/-- The exponentials in terms of `u = e^{φ/2}`, `v = e^{s/2}`. -/
theorem exp_uv (a s : ℝ) :
    Real.exp (a - s) = Real.exp (a / 2) ^ 2 / Real.exp (s / 2) ^ 2 ∧
      Real.exp (-(a / 2)) = (Real.exp (a / 2))⁻¹ ∧
      Real.exp s = Real.exp (s / 2) ^ 2 ∧ Real.exp (2 * a) = Real.exp (a / 2) ^ 4 ∧
      Real.exp (1 / 2 * s) = Real.exp (s / 2) := by
  refine ⟨?_, Real.exp_neg _, ?_, ?_, by congr 1; ring⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **The ∂̄-density on the cap in the cylinder frame**:
`e^{2s} ρ^{-1/2} |∂̄F|² = ¼ |G_s + (φ'/2) G + i G_θ|²`. -/
theorem cap_dbar_cyl {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} {s θ : ℝ}
    (hF : DifferentiableAt ℝ F (cyl s θ)) :
    Real.exp s ^ 2 * (1 / Real.sqrt (capProfile' δ (cyl s θ)) *
        ‖localDbar F (cyl s θ)‖ ^ 2) =
      1 / 4 * ‖capGs δ F s θ + ((capPhiD δ s / 2 : ℝ) : ℂ) * capG δ F s θ +
        Complex.I * capGθ δ F s θ‖ ^ 2 := by
  have hd : 1 / 4 * ‖cylFrameS (1 / 2) F s θ + Complex.I * cylFrameθ (1 / 2) F s θ‖ ^ 2 =
      Real.exp (1 / 2 * s) ^ 2 * Real.exp s ^ 2 * ‖localDbar F (cyl s θ)‖ ^ 2 :=
    norm_sq_cylFrame_dbar (τ := 1 / 2) hF (hasDerivAt_cylFrame_s hF) (hasDerivAt_cylFrame_θ hF)
  rw [capGs_add, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show 1 / 4 * (capW δ s ^ 2 * ‖cylFrameS (1 / 2) F s θ +
        Complex.I * cylFrameθ (1 / 2) F s θ‖ ^ 2) = capW δ s ^ 2 *
        (1 / 4 * ‖cylFrameS (1 / 2) F s θ + Complex.I * cylFrameθ (1 / 2) F s θ‖ ^ 2) by ring]
  change _ = capW δ s ^ 2 * (1 / 4 * ‖_ + Complex.I * _‖ ^ 2)
  rw [hd, sqrt_capProfile'_cyl hδ, capW]
  obtain ⟨e1, e2, e3, -, e5⟩ := exp_uv (capPhi δ s) s
  rw [e1, e2, e3, e5]
  have hu := Real.exp_pos (capPhi δ s / 2)
  have hv := Real.exp_pos (s / 2)
  field_simp

/-- **The `L²` density on the cap in the cylinder frame**:
`e^{2s} ρ ρ^{-1/2} |F|² = e^{2φ} |G|²`. -/
theorem cap_mass_cyl {δ : ℝ} (hδ : 0 < δ) (F : ℂ → ℂ) (s θ : ℝ) :
    Real.exp s ^ 2 * (capProfile' δ (cyl s θ) * (1 / Real.sqrt (capProfile' δ (cyl s θ)) *
        ‖F (cyl s θ)‖ ^ 2)) =
      Real.exp (2 * capPhi δ s) * ‖capG δ F s θ‖ ^ 2 := by
  rw [capG, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_sq_cylFrame,
    sqrt_capProfile'_cyl hδ, capProfile'_cyl hδ, capW]
  obtain ⟨e1, e2, e3, e4, e5⟩ := exp_uv (capPhi δ s) s
  rw [e1, e2, e3, e4, e5]
  have hu := Real.exp_pos (capPhi δ s / 2)
  have hv := Real.exp_pos (s / 2)
  field_simp

/-! ### The tip -/

theorem untwist_mul_cylFrame (F : ℂ → ℂ) (s θ : ℝ) :
    untwist (1 / 2) θ * cylFrame (1 / 2) F s θ = (Real.exp (s / 2) : ℂ) * F (cyl s θ) := by
  rw [cylFrame, untwist, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem untwist_mul_capG {δ : ℝ} (F : ℂ → ℂ) (s θ : ℝ) :
    untwist (1 / 2) θ * capG δ F s θ =
      (Real.exp ((s - capPhi δ s) / 2) : ℂ) * F (cyl s θ) := by
  rw [capG, mul_left_comm, untwist_mul_cylFrame, ← mul_assoc, ← Complex.ofReal_mul, capW,
    ← Real.exp_add]
  congr 3
  ring

/-- **The tip hypothesis from continuity at the tip**: with `c(s) = e^{(s−φ)/2} F(0)`,
`∫ |e^{-iθ/2} G(s, θ) − c(s)|² dθ → 0` as `s → −∞`. -/
theorem capG_tip {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (hF : ContinuousAt F 0) :
    Tendsto (fun s => ∫ θ in -π..π, ‖untwist (1 / 2) θ * capG δ F s θ -
        (Real.exp ((s - capPhi δ s) / 2) : ℂ) * F 0‖ ^ 2) atBot (𝓝 0) := by
  set K : ℝ := δ * Real.exp ((Real.log 2 - capConst) / 2) with hK
  have hK0 : 0 < K := mul_pos hδ (Real.exp_pos _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := min 1 (ε / (8 * π * K)) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (div_pos hε (by positivity))
  obtain ⟨η, hη, hFη⟩ := Metric.continuousAt_iff.mp hF ε' hε'0
  -- eventually `e^s < η` and `e^s ≤ δ`
  have hev : ∀ᶠ s : ℝ in atBot, Real.exp s < η ∧ Real.exp s ≤ δ := by
    have h1 := (Real.tendsto_exp_atBot.eventually (gt_mem_nhds hη))
    have h2 := (Real.tendsto_exp_atBot.eventually (ge_mem_nhds hδ))
    exact h1.and h2
  filter_upwards [hev] with s ⟨hsη, hsδ⟩
  have hτ : capTau δ s ≤ 1 := by
    rw [capTau, div_le_one (pow_pos hδ 2), show 2 * s = s + s by ring, Real.exp_add]
    nlinarith [Real.exp_pos s]
  have hE := exp_sub_capPhi_le hδ hτ
  have hpt : ∀ θ, ‖untwist (1 / 2) θ * capG δ F s θ -
      (Real.exp ((s - capPhi δ s) / 2) : ℂ) * F 0‖ ^ 2 ≤ K * ε' := by
    intro θ
    rw [untwist_mul_capG, ← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((s - capPhi δ s) / 2) = s - capPhi δ s by
        push_cast; ring]
    have hz : dist (cyl s θ) 0 < η := by rw [dist_zero_right, norm_cyl]; exact hsη
    have h1 : ‖F (cyl s θ) - F 0‖ < ε' := by
      have := hFη hz; rwa [dist_eq_norm] at this
    have h2 : ‖F (cyl s θ) - F 0‖ ^ 2 ≤ ε' := by
      have : ε' ≤ 1 := min_le_left _ _
      have h0 := norm_nonneg (F (cyl s θ) - F 0)
      nlinarith
    exact mul_le_mul hE h2 (sq_nonneg _) hK0.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (C := K * ε') (f := fun θ => ‖untwist (1 / 2) θ * capG δ F s θ -
      (Real.exp ((s - capPhi δ s) / 2) : ℂ) * F 0‖ ^ 2)
    (fun θ _ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt θ)
  rw [dist_zero_right]
  have hpi : |π - -π| = 2 * π := by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
  rw [hpi] at hint
  have hε2 : ε' ≤ ε / (8 * π * K) := min_le_right _ _
  have : K * ε' * (2 * π) ≤ ε / 4 := by
    calc K * ε' * (2 * π) ≤ K * (ε / (8 * π * K)) * (2 * π) := by gcongr
      _ = ε / 4 := by field_simp; ring
  linarith

/-! ### Exhausting the disc by annuli -/

theorem annRegion_subset_closedBall (a r : ℝ) : annRegion a r ⊆ closedBall (0 : ℂ) r :=
  fun z hz => by rw [mem_closedBall, dist_zero_right]; exact hz.2

/-- **The annuli `{e^{s₀} < |z| ≤ r}` exhaust the disc** as `s₀ → −∞`. -/
theorem tendsto_annRegion_integral {Ψ : ℂ → ℝ} {r : ℝ} (hΨ : IntegrableOn Ψ (closedBall (0 : ℂ) r)) :
    Tendsto (fun s₀ : ℝ => ∫ z, (annRegion (Real.exp s₀) r).indicator Ψ z) atBot
      (𝓝 (∫ z, (closedBall (0 : ℂ) r).indicator Ψ z)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall (0 : ℂ) r).indicator fun z => ‖Ψ z‖) (Eventually.of_forall fun s₀ => ?_)
    (Eventually.of_forall fun s₀ => Eventually.of_forall fun z => ?_) ?_ ?_
  · exact ((hΨ.mono_set (annRegion_subset_closedBall _ _)).integrable_indicator
      (measurableSet_annRegion _ _)).aestronglyMeasurable
  · by_cases h : z ∈ annRegion (Real.exp s₀) r
    · rw [indicator_of_mem h, indicator_of_mem (annRegion_subset_closedBall _ _ h)]
    · rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun _ _ => norm_nonneg _) z
  · exact IntegrableOn.integrable_indicator (f := fun z => ‖Ψ z‖) hΨ.norm measurableSet_closedBall
  · filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Real.tendsto_exp_atBot.eventually (gt_mem_nhds hpos)] with s₀ hs₀
    by_cases h : ‖z‖ ≤ r
    · rw [indicator_of_mem (show z ∈ closedBall (0 : ℂ) r by
          rwa [mem_closedBall, dist_zero_right]),
        indicator_of_mem (show z ∈ annRegion (Real.exp s₀) r from ⟨hs₀, h⟩)]
    · rw [indicator_of_notMem (show z ∉ closedBall (0 : ℂ) r by
          rwa [mem_closedBall, dist_zero_right]),
        indicator_of_notMem (fun hm : z ∈ annRegion (Real.exp s₀) r => h hm.2)]

/-! ### Cap discs in a chart -/

section Disc

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- **A cap disc** of the chart `j`: the closed disc `|z| ≤ R` (inside a slightly larger closed
disc `|z| ≤ R₁` of the chart target) carries the convex cap `capProfile' δ` as area weight and the
NS spin weight `capProfile' δ ^ {-1/2}` as line metric. -/
structure CapDisc (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  j : 𝔛.ι
  δ : ℝ
  R : ℝ
  R₁ : ℝ
  δ_pos : 0 < δ
  R_pos : 0 < R
  lt : R < R₁
  sub : closedBall (0 : ℂ) R₁ ⊆ (complexFibreLineFrameChart 𝔛 j).target
  area : ∀ z : ℂ, ‖z‖ ≤ R → Ar.weight j z = capProfile' δ z
  metric : ∀ z : ℂ, ‖z‖ ≤ R → Hm.weight j z = 1 / Real.sqrt (capProfile' δ z)

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (D : CapDisc Ar Hm) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

namespace CapDisc

theorem mem_target {z : ℂ} (hz : ‖z‖ ≤ D.R₁) : z ∈ (complexFibreLineFrameChart 𝔛 D.j).target :=
  D.sub (by rw [mem_closedBall, dist_zero_right]; exact hz)

theorem mem_target' {z : ℂ} (hz : ‖z‖ ≤ D.R) : z ∈ (complexFibreLineFrameChart 𝔛 D.j).target :=
  D.mem_target (hz.trans D.lt.le)

theorem cyl_mem_target {s : ℝ} (hs : s < Real.log D.R₁) (θ : ℝ) :
    cyl s θ ∈ (complexFibreLineFrameChart 𝔛 D.j).target :=
  D.mem_target (by
    rw [norm_cyl]; exact ((Real.lt_log_iff_exp_lt (D.R_pos.trans D.lt)).mp hs).le)

/-- **The cap frame of a smooth section is `C¹` on every strip `(a, log R₁)`.** -/
theorem cylinderC1 (a : ℝ) :
    CylinderC1 (1 / 2) a (Real.log D.R₁) (capG D.δ (chartRep 𝔛 f D.j))
      (capGs D.δ (chartRep 𝔛 f D.j)) (capGθ D.δ (chartRep 𝔛 f D.j)) :=
  capFrame_cylinderC1 D.δ_pos (complexFibreLineFrameChart 𝔛 D.j).open_target
    ((chartRep_contDiffOn 𝔛 f D.j).of_le (by exact_mod_cast le_top))
    fun s hs θ => D.cyl_mem_target hs.2 θ

theorem dbarDensity_eq {z : ℂ} (hz : ‖z‖ ≤ D.R) :
    complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j z =
      1 / Real.sqrt (capProfile' D.δ z) * ‖localDbar (chartRep 𝔛 f D.j) z‖ ^ 2 := by
  rw [AtlasPort.complexFibreLineDbarEnergyDensity, D.metric z hz,
    complexFibreOriginalLineDbarCoefficient_eq_representative _ f _ (D.mem_target' hz),
    Complex.normSq_eq_norm_sq]
  rfl

theorem scalarDensity_eq {z : ℂ} (hz : ‖z‖ ≤ D.R) :
    complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f D.j z =
      capProfile' D.δ z * (1 / Real.sqrt (capProfile' D.δ z) * ‖chartRep 𝔛 f D.j z‖ ^ 2) := by
  rw [AtlasPort.complexFibreLineScalarEnergyDensity, D.area z hz, D.metric z hz,
    complexFibreOriginalLineCoefficient_eq_representative _ f _ (D.mem_target' hz),
    Complex.normSq_eq_norm_sq]
  rfl

theorem norm_cyl_le {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (h₂ : ρ₂ ≤ D.R) {s : ℝ}
    (hs : s ∈ Ioc (Real.log ρ₁) (Real.log ρ₂)) (θ : ℝ) : ‖cyl s θ‖ ≤ D.R := by
  rw [norm_cyl]; exact ((Real.le_log_iff_exp_le (h₁.trans_le h₁₂)).mp hs.2).trans h₂

/-- **(1) The chart ∂̄-energy over an annulus of the cap disc is the cylinder cap energy.** -/
theorem energy_ann {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (h₂ : ρ₂ ≤ D.R) :
    ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j) z =
      capCylEnergy D.δ (Real.log ρ₁) (Real.log ρ₂) (capG D.δ (chartRep 𝔛 f D.j))
        (capGs D.δ (chartRep 𝔛 f D.j)) (capGθ D.δ (chartRep 𝔛 f D.j)) := by
  rw [integral_annRegion_cyl _ h₁ h₁₂ ((complexFibreLineDbarEnergyDensity_continuousOn _ _ f _).mono
      fun z hz => D.mem_target' ((show ‖z‖ ≤ ρ₂ from hz.2).trans h₂)), capCylEnergy,
    intervalIntegral.integral_of_le (Real.log_le_log h₁ h₁₂)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hz := D.norm_cyl_le h₁ h₁₂ h₂ hs θ
  rw [D.dbarDensity_eq f hz]
  exact cap_dbar_cyl D.δ_pos (differentiableAt_chartRep f D.j (D.mem_target' hz))

/-- **(1) The chart `L²` mass over an annulus of the cap disc is the cylinder cap mass.** -/
theorem mass_ann {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (h₂ : ρ₂ ≤ D.R) :
    ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f D.j) z =
      capCylMass D.δ (Real.log ρ₁) (Real.log ρ₂) (capG D.δ (chartRep 𝔛 f D.j)) := by
  rw [integral_annRegion_cyl _ h₁ h₁₂
      ((complexFibreLineScalarEnergyDensity_continuousOn _ _ _ f _).mono
      fun z hz => D.mem_target' ((show ‖z‖ ≤ ρ₂ from hz.2).trans h₂)), capCylMass,
    intervalIntegral.integral_of_le (Real.log_le_log h₁ h₁₂)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hz := D.norm_cyl_le h₁ h₁₂ h₂ hs θ
  rw [D.scalarDensity_eq f hz]
  exact cap_mass_cyl D.δ_pos _ s θ

theorem integrableOn_dbar {r : ℝ} (hr : r ≤ D.R) :
    IntegrableOn (complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j) (closedBall (0 : ℂ) r) :=
  ((complexFibreLineDbarEnergyDensity_continuousOn _ _ f _).mono fun z hz => D.mem_target'
    (by rw [mem_closedBall, dist_zero_right] at hz; linarith)).integrableOn_compact
    (isCompact_closedBall _ _)

theorem integrableOn_scalar {r : ℝ} (hr : r ≤ D.R) :
    IntegrableOn (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f D.j) (closedBall (0 : ℂ) r) :=
  ((complexFibreLineScalarEnergyDensity_continuousOn _ _ _ f _).mono fun z hz => D.mem_target'
    (by rw [mem_closedBall, dist_zero_right] at hz; linarith)).integrableOn_compact
    (isCompact_closedBall _ _)

/-- **(1) The disc ∂̄-energy is the limit of the cylinder cap energies** as the inner radius
`e^{s₀} → 0`. -/
theorem tendsto_energy {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.R) :
    Tendsto (fun s₀ => capCylEnergy D.δ s₀ (Real.log r) (capG D.δ (chartRep 𝔛 f D.j))
        (capGs D.δ (chartRep 𝔛 f D.j)) (capGθ D.δ (chartRep 𝔛 f D.j))) atBot
      (𝓝 (∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j) z)) := by
  refine (tendsto_annRegion_integral (D.integrableOn_dbar f hr)).congr' ?_
  filter_upwards [eventually_le_atBot (Real.log r)] with s₀ hs₀
  have := D.energy_ann f (Real.exp_pos s₀) ((Real.le_log_iff_exp_le hr0).mp hs₀) hr
  rwa [Real.log_exp] at this

/-- **(1) The disc `L²` mass is the limit of the cylinder cap masses.** -/
theorem tendsto_mass {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.R) :
    Tendsto (fun s₀ => capCylMass D.δ s₀ (Real.log r) (capG D.δ (chartRep 𝔛 f D.j))) atBot
      (𝓝 (∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f D.j) z)) := by
  refine (tendsto_annRegion_integral (D.integrableOn_scalar f hr)).congr' ?_
  filter_upwards [eventually_le_atBot (Real.log r)] with s₀ hs₀
  have := D.mass_ann f (Real.exp_pos s₀) ((Real.le_log_iff_exp_le hr0).mp hs₀) hr
  rwa [Real.log_exp] at this

/-- **(2) The tip hypothesis** for a smooth section: `c(s) = e^{(s−φ)/2} f(0)`. -/
theorem tip :
    Tendsto (fun s => ∫ θ in -π..π, ‖untwist (1 / 2) θ * capG D.δ (chartRep 𝔛 f D.j) s θ -
        (Real.exp ((s - capPhi D.δ s) / 2) : ℂ) * chartRep 𝔛 f D.j 0‖ ^ 2) atBot (𝓝 0) :=
  capG_tip D.δ_pos ((chartRep_contDiffOn 𝔛 f D.j).continuousOn.continuousAt
    ((complexFibreLineFrameChart 𝔛 D.j).open_target.mem_nhds
      (D.mem_target' (by rw [norm_zero]; exact D.R_pos.le))))

/-- **(3) The cap-side Poincaré inequality in the chart**: for a smooth section whose chart
representative vanishes on the circle `|z| = r` (`0 < r ≤ R`),
`(1/64) ∫_{|z| ≤ r} (L² density) ≤ ∫_{|z| ≤ r} (∂̄ density)`.
The constant `1/64` is absolute: independent of `δ` (the cap length) and of `r`. -/
theorem poincare {r : ℝ} (hr0 : 0 < r) (hr : r ≤ D.R)
    (hzero : ∀ z : ℂ, ‖z‖ = r → chartRep 𝔛 f D.j z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineScalarEnergyDensity 𝔛 Ar Hm f D.j) z ≤
      ∫ z, (closedBall (0 : ℂ) r).indicator (complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j) z := by
  have hb : Real.log r < Real.log D.R₁ := Real.log_lt_log hr0 (hr.trans_lt D.lt)
  have hzG : ∀ θ, capG D.δ (chartRep 𝔛 f D.j) (Real.log r) θ = 0 := fun θ => by
    rw [capG, cylFrame, hzero _ (by rw [norm_cyl, Real.exp_log hr0]), mul_zero, mul_zero]
  have hE : ∀ s₀ ≤ Real.log r, capCylEnergy D.δ s₀ (Real.log r) (capG D.δ (chartRep 𝔛 f D.j))
      (capGs D.δ (chartRep 𝔛 f D.j)) (capGθ D.δ (chartRep 𝔛 f D.j)) ≤
      ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j) z := by
    intro s₀ hs₀
    have h := D.energy_ann f (Real.exp_pos s₀) ((Real.le_log_iff_exp_le hr0).mp hs₀) hr
    rw [Real.log_exp] at h
    rw [← h]
    exact integral_mono (((D.integrableOn_dbar f hr).mono_set
        (annRegion_subset_closedBall _ _)).integrable_indicator (measurableSet_annRegion _ _))
      ((D.integrableOn_dbar f hr).integrable_indicator measurableSet_closedBall)
      fun z => indicator_le_indicator_of_subset (annRegion_subset_closedBall _ _)
        (fun z => dbarDensity_nonneg 𝔛 Hm f D.j z) z
  have key : ∀ s₁ ≤ Real.log r, 1 / 64 * capCylMass D.δ s₁ (Real.log r)
      (capG D.δ (chartRep 𝔛 f D.j)) ≤ ∫ z, (closedBall (0 : ℂ) r).indicator
        (complexFibreLineDbarEnergyDensity 𝔛 Hm f D.j) z := fun s₁ h1 =>
    capCyl_poincare_tip (fun a => D.cylinderC1 f a) D.δ_pos hb hzG ⟨_, D.tip f⟩ hE h1
  exact le_of_tendsto ((D.tendsto_mass f hr0 hr).const_mul (1 / 64))
    (eventually_atBot.2 ⟨Real.log r, key⟩)

end CapDisc

end Disc

end ArithCoh.Jorgenson.Gluing.CappedGapChart
