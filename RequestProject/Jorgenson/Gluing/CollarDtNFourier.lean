module

public import RequestProject.Jorgenson.Gluing.CollarDtNAnnulus
public import RequestProject.Jorgenson.Gluing.CollarDtNFlatLink

/-!
# Fourier modes on the flat collar cylinder: Parseval and the Dirichlet lower bound (B4b/B6)

On the flat cylinder `[0, L] × S¹` (coordinates `(s, θ)`, `θ ∈ [-π, π]`) a section in the
cylinder frame (`cylFrame τ F` of `CollarDtNFlatLink`) is a function `G(s, θ)` with the
**twisted periodicity** `G(s, π) = e^{2πiτ} G(s, -π)` (`τ = ½`: NS, antiperiodic). Its mode
profiles are

  `gₙ(s) = cylMode τ G n s = (2π)⁻¹ ∫_{-π}^{π} e^{-i(n+τ)θ} G(s, θ) dθ`

(Mathlib's `fourierCoeffOn` of the untwisted `e^{-iτθ} G(s, θ)`), so that `G = Σ gₙ e^{i(n+τ)θ}`.

**Regularity class** (`CylinderC1 τ a b G Gs Gθ`, `a < 0`, `L < b`): `G`, `Gs`, `Gθ` jointly
continuous on the open strip `(a, b) × ℝ`, `Gs`/`Gθ` the partial derivatives there, and the
twisted periodicity. This is satisfied by `cylFrame τ F` for `F` that is `C¹` on an open set
containing the closed annulus (`cylinderC1_cylFrame`), e.g. a chart coefficient of a smooth
AtlasPort section on the collar.

Results:
* `hasDerivAt_cylMode`, `continuousOn_cylMode`: `gₙ` is `C¹` on `(a, b)` with `gₙ' = cylMode τ Gs n`
  (differentiation under the integral sign, local version);
* `cylMode_dbar`: the mode of `e^{-iτθ}(G_s + i G_θ)` is `gₙ' − (n+τ) gₙ` (integration by parts
  with the twist);
* `hasSum_modeEnergy` (**Parseval for the energy**):
  `Σₙ [¼ ∫₀ᴸ |gₙ' − νₙ gₙ|² + μ ∫₀ᴸ |gₙ|²] = (2π)⁻¹ ∫₀ᴸ ∫_{-π}^{π} ¼ |G_s + i G_θ|² + μ |G|²`;
* `modeQuad_le_cylEnergy`, `annulusModeQuad_le_cylEnergy` (**lower bound**, from
  `spin_mode_energy_ge_complex`): the explicit annulus form of the boundary mode values is at
  most `(2π)⁻¹ ×` the cylinder energy;
* `cylMode_cylFrame`, `traceCoord_eq_cylMode`, `modeValue_traceCoord`: the trace coordinates of
  `NeckTraceMap` are `√w · gₙ(log r₀)`, i.e. `modeValue` of a trace is the mode value `gₙ(log r₀)`.

**Normalization.** The cylinder energy `∫∫ ¼|G_s + iG_θ|² + μ|G|² ds dθ` is the AtlasPort
annulus energy (`flatCollar_dbarDensity_cyl`, `flatCollar_scalarDensity_cyl`, `dz = e^{2s} ds dθ`);
`annulusModeQuad` compares with **`(2π)⁻¹ ×`** it, the `2π` coming from Mathlib's normalized
Fourier coefficients (the trace coordinates are normalized coefficients).
-/

@[expose] public noncomputable section

open scoped Real Topology Interval
open Set MeasureTheory Filter intervalIntegral
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Local parametric integrals -/

theorem exists_closedBall_subset_Ioo {a b s₀ : ℝ} (h : s₀ ∈ Ioo a b) :
    ∃ δ > 0, Metric.closedBall s₀ δ ⊆ Ioo a b := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_Ioo s₀ h
  exact ⟨δ / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hb⟩

theorem continuous_slice {E : Type*} [TopologicalSpace E] {K : ℝ → ℝ → E} {V : Set ℝ}
    (hK : ContinuousOn (Function.uncurry K) (V ×ˢ univ)) {s : ℝ} (hs : s ∈ V) :
    Continuous (K s) := by
  rw [← continuousOn_univ]
  exact hK.comp (Continuous.prodMk_right s).continuousOn fun θ _ => ⟨hs, mem_univ _⟩

/-- Continuity of a parametric interval integral, the integrand being continuous only on an
open strip. -/
theorem continuousOn_intervalIntegral_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ → ℝ → E} {a b : ℝ} (hK : ContinuousOn (Function.uncurry K) (Ioo a b ×ˢ univ))
    (c d : ℝ) : ContinuousOn (fun s => ∫ θ in c..d, K s θ) (Ioo a b) := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_subset_Ioo hs₀
  set ρ : ℝ → ℝ := fun s => max (s₀ - δ) (min s (s₀ + δ)) with hρ
  have hρc : Continuous ρ := continuous_const.max (continuous_id.min continuous_const)
  have hρm : ∀ s, ρ s ∈ Metric.closedBall s₀ δ := by
    intro s
    rw [Real.closedBall_eq_Icc]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hKρ : Continuous (Function.uncurry fun s θ => K (ρ s) θ) := by
    have h : Continuous fun p : ℝ × ℝ => (ρ p.1, p.2) :=
      (hρc.comp continuous_fst).prodMk continuous_snd
    exact hK.comp_continuous h fun p => ⟨hsub (hρm p.1), mem_univ _⟩
  have hc := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hKρ c d).continuousAt (x := s₀)
  have heq : (fun s => ∫ θ in c..d, K (ρ s) θ) =ᶠ[𝓝 s₀] fun s => ∫ θ in c..d, K s θ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have : ρ s = s := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      simp only [hρ]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [this]
  exact (hc.congr heq).continuousWithinAt

theorem continuousOn_fourierCoeffOn_param {K : ℝ → ℝ → ℂ} {a b : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Ioo a b ×ˢ univ)) (n : ℤ) :
    ContinuousOn (fun s => fourierCoeffOn neg_pi_lt_pi (K s) n) (Ioo a b) := by
  simp_rw [fourierCoeffOn_eq]
  refine ContinuousOn.const_smul (continuousOn_intervalIntegral_param
    (K := fun s θ => fchar n θ • K s θ) ?_ _ _) _
  exact ((continuous_fchar n).comp continuous_snd).continuousOn.smul hK

/-- **Differentiation under the integral sign** for Fourier coefficients, local version. -/
theorem hasDerivAt_fourierCoeffOn_param_on {K K' : ℝ → ℝ → ℂ} {a b : ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Ioo a b ×ˢ univ))
    (hK' : ContinuousOn (Function.uncurry K') (Ioo a b ×ˢ univ))
    (hd : ∀ s ∈ Ioo a b, ∀ θ, HasDerivAt (fun s => K s θ) (K' s θ) s) (n : ℤ) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo a b) :
    HasDerivAt (fun s => fourierCoeffOn neg_pi_lt_pi (K s) n)
      (fourierCoeffOn neg_pi_lt_pi (K' s₀) n) s₀ := by
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_subset_Ioo hs₀
  simp_rw [fourierCoeffOn_eq]
  refine HasDerivAt.const_smul (1 / (π - -π) : ℝ) ?_
  have hc' : ContinuousOn (fun p : ℝ × ℝ => fchar n p.2 • K' p.1 p.2) (Ioo a b ×ˢ univ) :=
    ((continuous_fchar n).comp continuous_snd).continuousOn.smul hK'
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s₀ δ).prod
    (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn
    (hc'.mono (prod_mono hsub (subset_univ _)))
  have hball : Metric.ball s₀ δ ⊆ Ioo a b := Metric.ball_subset_closedBall.trans hsub
  have hcs : ∀ x ∈ Ioo a b, Continuous fun t => fchar n t • K x t := fun x hx =>
    (continuous_fchar n).smul (continuous_slice hK hx)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -π) (b := π) (F := fun x t => fchar n t • K x t)
    (F' := fun x t => fchar n t • K' x t) (x₀ := s₀) (bound := fun _ => B)
    (Metric.ball_mem_nhds s₀ hδ)
    (eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun x hx =>
      (hcs x (hball hx)).aestronglyMeasurable)
    ((hcs s₀ hs₀).intervalIntegrable _ _)
    (((continuous_fchar n).smul (continuous_slice hK' hs₀)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      have ht' : t ∈ Icc (-π) π := by
        rw [uIoc_of_le neg_pi_lt_pi.le] at ht; exact Ioc_subset_Icc_self ht
      exact hB (x, t) ⟨Metric.ball_subset_closedBall hx, ht'⟩)
    intervalIntegral.intervalIntegrable_const
    (Eventually.of_forall fun t _ x hx => (hd x (hball hx) t).const_smul (fchar n t))
  exact key.2

/-! ### The twist -/

/-- The untwisting factor `e^{-iτθ}`. -/
def untwist (τ θ : ℝ) : ℂ := Complex.exp (-((τ : ℂ) * (θ : ℂ) * Complex.I))

/-- The twist `e^{2πiτ}` of the cylinder frame across `θ = ±π`. -/
def twistPhase (τ : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * (τ : ℂ) * Complex.I)

theorem norm_untwist (τ θ : ℝ) : ‖untwist τ θ‖ = 1 := by
  rw [untwist, show -((τ : ℂ) * (θ : ℂ) * Complex.I) = ((-(τ * θ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem continuous_untwist (τ : ℝ) : Continuous (untwist τ) := by
  unfold untwist; fun_prop

theorem hasDerivAt_untwist (τ θ : ℝ) :
    HasDerivAt (untwist τ) (-((τ : ℂ) * Complex.I) * untwist τ θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => -((τ : ℂ) * (θ : ℂ) * Complex.I))
      (-((τ : ℂ) * Complex.I)) θ := by
    have := (((hasDerivAt_id θ).ofReal_comp.const_mul (τ : ℂ)).mul_const Complex.I).neg
    simpa using this
  convert h1.cexp using 1
  rw [untwist]; ring

theorem untwist_pi_mul_twistPhase (τ : ℝ) : untwist τ π * twistPhase τ = untwist τ (-π) := by
  rw [untwist, untwist, twistPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

/-! ### The regularity class and the mode profiles -/

/-- **The regularity class on the cylinder** over the open strip `(a, b) × ℝ`: `G`, `Gs = ∂_s G`,
`Gθ = ∂_θ G` jointly continuous there and the twisted periodicity
`G(s, π) = e^{2πiτ} G(s, -π)`. -/
structure CylinderC1 (τ a b : ℝ) (G Gs Gθ : ℝ → ℝ → ℂ) : Prop where
  cont : ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ univ)
  cont_s : ContinuousOn (Function.uncurry Gs) (Ioo a b ×ˢ univ)
  cont_θ : ContinuousOn (Function.uncurry Gθ) (Ioo a b ×ˢ univ)
  deriv_s : ∀ s ∈ Ioo a b, ∀ θ, HasDerivAt (fun s => G s θ) (Gs s θ) s
  deriv_θ : ∀ s ∈ Ioo a b, ∀ θ, HasDerivAt (G s) (Gθ s θ) θ
  twist : ∀ s ∈ Ioo a b, G s π = twistPhase τ * G s (-π)

/-- **The mode profile** `gₙ(s) = (2π)⁻¹ ∫ e^{-i(n+τ)θ} G(s,θ) dθ`. -/
def cylMode (τ : ℝ) (G : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) : ℂ :=
  fourierCoeffOn neg_pi_lt_pi (fun θ => untwist τ θ * G s θ) n

theorem continuousOn_untwisted {τ a b : ℝ} {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun s θ => untwist τ θ * G s θ) (Ioo a b ×ˢ univ) :=
  ((continuous_untwist τ).comp continuous_snd).continuousOn.mul hG

theorem continuousOn_cylMode {τ a b : ℝ} {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ univ)) (n : ℤ) :
    ContinuousOn (cylMode τ G n) (Ioo a b) :=
  continuousOn_fourierCoeffOn_param (continuousOn_untwisted hG) n

section Modes

variable {τ a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
include hG

/-- **`gₙ` is differentiable with `gₙ' = ` the mode of `G_s`.** -/
theorem hasDerivAt_cylMode (n : ℤ) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (cylMode τ G n) (cylMode τ Gs n s) s :=
  hasDerivAt_fourierCoeffOn_param_on (K := fun s θ => untwist τ θ * G s θ)
    (K' := fun s θ => untwist τ θ * Gs s θ) (continuousOn_untwisted hG.cont)
    (continuousOn_untwisted hG.cont_s)
    (fun s hs θ => (hG.deriv_s s hs θ).const_mul (untwist τ θ)) n hs

/-- **The mode of `e^{-iτθ}(G_s + i G_θ)` is `gₙ' − (n+τ) gₙ`.** -/
theorem cylMode_dbar {s : ℝ} (hs : s ∈ Ioo a b) (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ => untwist τ θ * (Gs s θ + Complex.I * Gθ s θ)) n =
      cylMode τ Gs n s - ((((n : ℝ) + τ : ℝ)) : ℂ) * cylMode τ G n s := by
  have hGc := continuous_slice hG.cont hs
  have hGsc := continuous_slice hG.cont_s hs
  have hGθc := continuous_slice hG.cont_θ hs
  have hu := continuous_untwist τ
  have hK : ∀ θ, HasDerivAt (fun θ => untwist τ θ * G s θ)
      (-((τ : ℂ) * Complex.I) * (untwist τ θ * G s θ) + untwist τ θ * Gθ s θ) θ := fun θ => by
    convert (hasDerivAt_untwist τ θ).mul (hG.deriv_θ s hs θ) using 1; ring
  have hK'c : Continuous fun θ =>
      -((τ : ℂ) * Complex.I) * (untwist τ θ * G s θ) + untwist τ θ * Gθ s θ :=
    (continuous_const.mul (hu.mul hGc)).add (hu.mul hGθc)
  have hper : untwist τ (-π) * G s (-π) = untwist τ π * G s π := by
    rw [hG.twist s hs, ← mul_assoc, untwist_pi_mul_twistPhase]
  have hparts := fourierCoeffOn_deriv_periodic hK hK'c hper n
  have c1 : Continuous fun θ => -((τ : ℂ) * Complex.I) * (untwist τ θ * G s θ) :=
    continuous_const.mul (hu.mul hGc)
  have c2 : Continuous fun θ => untwist τ θ * Gθ s θ := hu.mul hGθc
  have c3 : Continuous fun θ => untwist τ θ * Gs s θ := hu.mul hGsc
  have c4 : Continuous fun θ => Complex.I * (untwist τ θ * Gθ s θ) := continuous_const.mul c2
  rw [fourierCoeffOn_add' c1 c2,
    fourierCoeffOn_const_mul' (fun θ => untwist τ θ * G s θ)] at hparts
  have e : (fun θ => untwist τ θ * (Gs s θ + Complex.I * Gθ s θ)) =
      fun θ => untwist τ θ * Gs s θ + Complex.I * (untwist τ θ * Gθ s θ) := by
    funext θ; ring
  rw [e, fourierCoeffOn_add' c3 c4,
    fourierCoeffOn_const_mul' (fun θ => untwist τ θ * Gθ s θ)]
  have h2 : fourierCoeffOn neg_pi_lt_pi (fun θ => untwist τ θ * Gθ s θ) n =
      ((n : ℂ) * Complex.I + (τ : ℂ) * Complex.I) * cylMode τ G n s := by
    unfold cylMode; linear_combination hparts
  rw [h2]
  unfold cylMode
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Parseval in `θ` at fixed `s`** for the energy density. -/
theorem hasSum_cylMode_density {s : ℝ} (hs : s ∈ Ioo a b) (μ : ℝ) :
    HasSum (fun n : ℤ => 1 / 4 * ‖cylMode τ Gs n s - ((((n : ℝ) + τ : ℝ)) : ℂ) * cylMode τ G n s‖ ^ 2
        + μ * ‖cylMode τ G n s‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in -π..π,
        (1 / 4 * ‖Gs s θ + Complex.I * Gθ s θ‖ ^ 2 + μ * ‖G s θ‖ ^ 2)) := by
  have hGc := continuous_slice hG.cont hs
  have hGsc := continuous_slice hG.cont_s hs
  have hGθc := continuous_slice hG.cont_θ hs
  have hu := continuous_untwist τ
  have h1 := hasSum_sq_fourierCoeffOn'
    (k := fun θ => untwist τ θ * (Gs s θ + Complex.I * Gθ s θ))
    (hu.mul (hGsc.add (continuous_const.mul hGθc)))
  have h2 := hasSum_sq_fourierCoeffOn' (k := fun θ => untwist τ θ * G s θ) (hu.mul hGc)
  have e1 : (fun n => ‖fourierCoeffOn neg_pi_lt_pi
      (fun θ => untwist τ θ * (Gs s θ + Complex.I * Gθ s θ)) n‖ ^ 2) =
      fun n : ℤ => ‖cylMode τ Gs n s - ((((n : ℝ) + τ : ℝ)) : ℂ) * cylMode τ G n s‖ ^ 2 :=
    funext fun n => by rw [cylMode_dbar hG hs]
  rw [e1] at h1
  simp only [norm_mul, norm_untwist, one_mul] at h1 h2
  have := (h1.mul_left (1 / 4)).add (h2.mul_left μ)
  convert this using 1
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · ring
  · exact (continuous_const.mul ((hGsc.add (continuous_const.mul hGθc)).norm.pow 2)).intervalIntegrable _ _
  · exact (continuous_const.mul (hGc.norm.pow 2)).intervalIntegrable _ _

end Modes

/-! ### Parseval for the energy -/

/-- The (complex) mode energy `¼ ∫₀ᴸ |g' − νg|² + μ ∫₀ᴸ |g|²`. -/
def modeEnergy (ν μ L : ℝ) (g g' : ℝ → ℂ) : ℝ :=
  1 / 4 * (∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2) + μ * ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2

/-- The flat-cylinder energy `∫₀ᴸ ∫_{-π}^{π} ¼ |G_s + i G_θ|² + μ |G|²`. -/
def cylEnergy (μ L : ℝ) (G Gs Gθ : ℝ → ℝ → ℂ) : ℝ :=
  ∫ s in (0 : ℝ)..L, ∫ θ in -π..π, (1 / 4 * ‖Gs s θ + Complex.I * Gθ s θ‖ ^ 2 + μ * ‖G s θ‖ ^ 2)

section Parseval

variable {τ a b L μ : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
  (hL : 0 ≤ L) (ha : a < 0) (hb : L < b)
include hG hL ha hb

theorem Icc_subset_strip : Icc 0 L ⊆ Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem uIoc_subset_strip : Ι 0 L ⊆ Ioo a b :=
  uIoc_subset_uIcc.trans ((uIcc_of_le hL).symm ▸ Icc_subset_strip hG hL ha hb)

/-- **Parseval for the cylinder energy**:
`Σₙ modeEnergy (n+τ) μ L gₙ gₙ' = (2π)⁻¹ · cylEnergy μ L G Gs Gθ`. -/
theorem hasSum_modeEnergy (hμ : 0 ≤ μ) :
    HasSum (fun n : ℤ => modeEnergy ((n : ℝ) + τ) μ L (cylMode τ G n) (cylMode τ Gs n))
      ((2 * π)⁻¹ * cylEnergy μ L G Gs Gθ) := by
  have hI := Icc_subset_strip hG hL ha hb
  have hI' := uIoc_subset_strip hG hL ha hb
  set Fn : ℤ → ℝ → ℝ := fun n t =>
    1 / 4 * ‖cylMode τ Gs n t - ((((n : ℝ) + τ : ℝ)) : ℂ) * cylMode τ G n t‖ ^ 2 +
      μ * ‖cylMode τ G n t‖ ^ 2 with hFn
  set f : ℝ → ℝ := fun t => (2 * π)⁻¹ * ∫ θ in -π..π,
    (1 / 4 * ‖Gs t θ + Complex.I * Gθ t θ‖ ^ 2 + μ * ‖G t θ‖ ^ 2) with hf
  have hcG : ∀ n, ContinuousOn (cylMode τ G n) (Ioo a b) := continuousOn_cylMode hG.cont
  have hcGs : ∀ n, ContinuousOn (cylMode τ Gs n) (Ioo a b) := continuousOn_cylMode hG.cont_s
  have hcA : ∀ n : ℤ, ContinuousOn
      (fun t => ‖cylMode τ Gs n t - ((((n : ℝ) + τ : ℝ)) : ℂ) * cylMode τ G n t‖ ^ 2) (Ioo a b) :=
    fun n => ((hcGs n).sub (continuousOn_const.mul (hcG n))).norm.pow 2
  have hcB : ∀ n : ℤ, ContinuousOn (fun t => ‖cylMode τ G n t‖ ^ 2) (Ioo a b) :=
    fun n => (hcG n).norm.pow 2
  have hcF : ∀ n, ContinuousOn (Fn n) (Ioo a b) := fun n =>
    (continuousOn_const.mul (hcA n)).add (continuousOn_const.mul (hcB n))
  have hFnn : ∀ n t, 0 ≤ Fn n t := fun n t => by simp only [hFn]; positivity
  have hsum : ∀ t ∈ Ioo a b, HasSum (fun n => Fn n t) (f t) := fun t ht =>
    hasSum_cylMode_density hG ht μ
  have hcf : ContinuousOn f (Ioo a b) := by
    refine continuousOn_const.mul (continuousOn_intervalIntegral_param ?_ _ _)
    exact (continuous_const.continuousOn.mul ((hG.cont_s.add
      (continuousOn_const.mul hG.cont_θ)).norm.pow 2)).add
      (continuous_const.continuousOn.mul (hG.cont.norm.pow 2))
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := L) (F := Fn) (f := f) Fn
    (fun n => ((hcF n).mono hI').aestronglyMeasurable measurableSet_uIoc)
    (fun n => Eventually.of_forall fun t _ => (Real.norm_of_nonneg (hFnn n t)).le)
    (Eventually.of_forall fun t ht => (hsum t (hI' ht)).summable)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hL]
      exact (hcf.mono hI).congr fun t ht => (hsum t (hI ht)).tsum_eq)
    (Eventually.of_forall fun t ht => hsum t (hI' ht))
  have hii : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioo a b) → IntervalIntegrable g volume 0 L :=
    fun hg => (hg.mono hI).intervalIntegrable_of_Icc hL
  convert key using 1
  · funext n
    simp only [hFn, modeEnergy]
    rw [intervalIntegral.integral_add
      (hii (g := fun t => 1 / 4 * ‖cylMode τ Gs n t - ((((n : ℝ) + τ : ℝ)) : ℂ) *
        cylMode τ G n t‖ ^ 2) (continuousOn_const.mul (hcA n)))
      (hii (g := fun t => μ * ‖cylMode τ G n t‖ ^ 2) (continuousOn_const.mul (hcB n))),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · simp only [hf, cylEnergy]
    rw [intervalIntegral.integral_const_mul]

/-- `gₙ` is `C¹` on `[0, L]`: `HasDerivAt` everywhere there and `gₙ'` continuous. -/
theorem cylMode_C1_Icc (n : ℤ) :
    (∀ t ∈ Icc 0 L, HasDerivAt (cylMode τ G n) (cylMode τ Gs n t) t) ∧
      ContinuousOn (cylMode τ Gs n) (Icc 0 L) :=
  ⟨fun _ ht => hasDerivAt_cylMode hG n (Icc_subset_strip hG hL ha hb ht),
    (continuousOn_cylMode hG.cont_s n).mono (Icc_subset_strip hG hL ha hb)⟩

end Parseval

/-! ### The Dirichlet lower bound -/

/-- The explicit annulus form of two sequences of boundary mode values `(xₙ, yₙ)`. -/
def modeQuad (τ μ L : ℝ) (x y : ℤ → ℂ) : ℝ :=
  ∑' n : ℤ, (quad (spinAnnulusBlock (n + τ) μ L) (x n).re (y n).re +
    quad (spinAnnulusBlock (n + τ) μ L) (x n).im (y n).im)

theorem annulusModeQuad_eq_modeQuad (τ μ L : ℝ) (φ : TwoCircleTraceSpace) :
    annulusModeQuad τ μ L φ =
      modeQuad τ μ L (modeValue τ (Realify.down φ.fst)) (modeValue τ (Realify.down φ.snd)) := rfl

/-- The per-mode lower bound (`spin_mode_energy_ge_complex`) in `modeEnergy` form. -/
theorem quad_le_modeEnergy {L : ℝ} (hL : 0 < L) (ν : ℝ) {μ : ℝ} (hμ : 0 < μ) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L)) :
    quad (spinAnnulusBlock ν μ L) (g 0).re (g L).re + quad (spinAnnulusBlock ν μ L) (g 0).im (g L).im
      ≤ modeEnergy ν μ L g g' :=
  spin_mode_energy_ge_complex hL ν hμ hg hg'

section Lower

variable {τ a b L μ : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
  (hL : 0 < L) (ha : a < 0) (hb : L < b) (hμ : 0 < μ)
include hG hL ha hb hμ

/-- **The cylinder energy bounds the explicit annulus form of its boundary modes**:
`modeQuad τ μ L (gₙ(0)) (gₙ(L)) ≤ (2π)⁻¹ · cylEnergy μ L G Gs Gθ`. -/
theorem modeQuad_le_cylEnergy :
    modeQuad τ μ L (fun n => cylMode τ G n 0) (fun n => cylMode τ G n L) ≤
      (2 * π)⁻¹ * cylEnergy μ L G Gs Gθ := by
  have hS := hasSum_modeEnergy hG hL.le ha hb hμ.le
  have hle : ∀ n : ℤ, quad (spinAnnulusBlock (n + τ) μ L) (cylMode τ G n 0).re
      (cylMode τ G n L).re + quad (spinAnnulusBlock (n + τ) μ L) (cylMode τ G n 0).im
      (cylMode τ G n L).im ≤ modeEnergy ((n : ℝ) + τ) μ L (cylMode τ G n) (cylMode τ Gs n) :=
    fun n => quad_le_modeEnergy hL _ hμ (cylMode_C1_Icc hG hL.le ha hb n).1
      (cylMode_C1_Icc hG hL.le ha hb n).2
  unfold modeQuad
  by_cases hs : Summable fun n : ℤ => quad (spinAnnulusBlock (n + τ) μ L) (cylMode τ G n 0).re
      (cylMode τ G n L).re + quad (spinAnnulusBlock (n + τ) μ L) (cylMode τ G n 0).im
      (cylMode τ G n L).im
  · exact hasSum_le hle hs.hasSum hS
  · rw [tsum_eq_zero_of_not_summable hs]
    refine hS.nonneg fun n => ?_
    unfold modeEnergy
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..L, ‖cylMode τ Gs n t - (((n : ℝ) + τ : ℝ) : ℂ) *
        cylMode τ G n t‖ ^ 2 := integral_nonneg hL.le fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..L, ‖cylMode τ G n t‖ ^ 2 :=
      integral_nonneg hL.le fun _ _ => sq_nonneg _
    positivity

/-- **Lower half of the annulus mode Dirichlet principle** for the regularity class
`CylinderC1`: if the boundary datum `φ` has mode values `gₙ(0)`, `gₙ(L)`, then
`annulusModeQuad τ μ L φ ≤ (2π)⁻¹ · cylEnergy μ L G Gs Gθ`. -/
theorem annulusModeQuad_le_cylEnergy (φ : TwoCircleTraceSpace)
    (h₁ : ∀ n, modeValue τ (Realify.down φ.fst) n = cylMode τ G n 0)
    (h₂ : ∀ n, modeValue τ (Realify.down φ.snd) n = cylMode τ G n L) :
    annulusModeQuad τ μ L φ ≤ (2 * π)⁻¹ * cylEnergy μ L G Gs Gθ := by
  rw [annulusModeQuad_eq_modeQuad, show modeValue τ (Realify.down φ.fst) =
    fun n => cylMode τ G n 0 from funext h₁, show modeValue τ (Realify.down φ.snd) =
    fun n => cylMode τ G n L from funext h₂]
  exact modeQuad_le_cylEnergy hG hL ha hb hμ

end Lower

/-! ### Shifting the annulus to `[0, L]` -/

theorem CylinderC1.shift {τ a b : ℝ} {G Gs Gθ : ℝ → ℝ → ℂ} (hG : CylinderC1 τ a b G Gs Gθ)
    (c : ℝ) :
    CylinderC1 τ (a - c) (b - c) (fun s θ => G (s + c) θ) (fun s θ => Gs (s + c) θ)
      (fun s θ => Gθ (s + c) θ) := by
  have hm : ∀ s ∈ Ioo (a - c) (b - c), s + c ∈ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont : ∀ {K : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry K) (Ioo a b ×ˢ univ) →
      ContinuousOn (Function.uncurry fun s θ => K (s + c) θ) (Ioo (a - c) (b - c) ×ˢ univ) :=
    fun hK => hK.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hm p.1 hp.1, mem_univ _⟩
  refine ⟨hcont hG.cont, hcont hG.cont_s, hcont hG.cont_θ, fun s hs θ => ?_,
    fun s hs θ => hG.deriv_θ _ (hm s hs) θ, fun s hs => hG.twist _ (hm s hs)⟩
  have := (hG.deriv_s _ (hm s hs) θ).comp_add_const s c
  exact this

theorem cylMode_shift (τ : ℝ) (G : ℝ → ℝ → ℂ) (c : ℝ) (n : ℤ) (s : ℝ) :
    cylMode τ (fun s θ => G (s + c) θ) n s = cylMode τ G n (s + c) := rfl

/-! ### The cylinder frame of a chart coefficient -/

section Frame

/-- `∂_s` of the cylinder frame. -/
def cylFrameS (τ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) : ℂ :=
  (τ : ℂ) * cylFrame τ F s θ + Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) *
    fderiv ℝ F (cyl s θ) (cyl s θ)

/-- `∂_θ` of the cylinder frame. -/
def cylFrameθ (τ : ℝ) (F : ℂ → ℂ) (s θ : ℝ) : ℂ :=
  (τ : ℂ) * Complex.I * cylFrame τ F s θ +
    Complex.exp ((τ : ℂ) * ((s : ℂ) + (θ : ℂ) * Complex.I)) *
      fderiv ℝ F (cyl s θ) (Complex.I * cyl s θ)

theorem cylFrame_twist (τ : ℝ) (F : ℂ → ℂ) (s : ℝ) :
    cylFrame τ F s π = twistPhase τ * cylFrame τ F s (-π) := by
  rw [cylFrame, cylFrame, cyl_neg_pi, twistPhase, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **The cylinder frame of a `C¹` chart coefficient is in the regularity class.** -/
theorem cylinderC1_cylFrame (τ : ℝ) {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (hcyl : ∀ s ∈ Ioo a b, ∀ θ, cyl s θ ∈ U) :
    CylinderC1 τ a b (cylFrame τ F) (cylFrameS τ F) (cylFrameθ τ F) := by
  have hE : Continuous fun p : ℝ × ℝ =>
      Complex.exp ((τ : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by fun_prop
  have hFc : ContinuousOn (fun p : ℝ × ℝ => F (cyl p.1 p.2)) (Ioo a b ×ˢ univ) :=
    hF.continuousOn.comp continuous_cyl.continuousOn
      fun (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ univ) => hcyl p.1 hp.1 p.2
  have hdF : ∀ (w : ℝ × ℝ → ℂ), Continuous w →
      ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ F (cyl p.1 p.2) (w p)) (Ioo a b ×ˢ univ) := by
    intro w hw
    have h := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuous_cyl.continuousOn
      fun (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ univ) => hcyl p.1 hp.1 p.2
    exact h.clm_apply hw.continuousOn
  have hG : ContinuousOn (Function.uncurry (cylFrame τ F)) (Ioo a b ×ˢ univ) :=
    hE.continuousOn.mul hFc
  have hdiff : ∀ s ∈ Ioo a b, ∀ θ, DifferentiableAt ℝ F (cyl s θ) := fun s hs θ =>
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hcyl s hs θ))
  refine ⟨hG, ?_, ?_, fun s hs θ => hasDerivAt_cylFrame_s (hdiff s hs θ),
    fun s hs θ => hasDerivAt_cylFrame_θ (hdiff s hs θ), fun s _ => cylFrame_twist τ F s⟩
  · exact (continuousOn_const.mul hG).add (hE.continuousOn.mul (hdF _ continuous_cyl))
  · exact (continuousOn_const.mul hG).add
      (hE.continuousOn.mul (hdF _ (continuous_const.mul continuous_cyl)))

/-- **The modes of the cylinder frame are the rescaled circle coefficients**:
`gₙ(s) = e^{τs} F̂ₙ(e^s)`. -/
theorem cylMode_cylFrame (τ : ℝ) (F : ℂ → ℂ) (n : ℤ) (s : ℝ) :
    cylMode τ (cylFrame τ F) n s = (Real.exp (τ * s) : ℂ) * circleCoeff (Real.exp s) F n := by
  rw [cylMode, circleCoeff, Real.log_exp, ← fourierCoeffOn_const_mul']
  congr 1
  funext θ
  rw [untwist, cylFrame, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
  congr 2
  push_cast; ring_nf

end Frame

/-! ### Trace coordinates are mode values -/

section Trace

open ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (c : NeckCircle 𝔛)

/-- **Trace coordinates in the cylinder frame**: `traceCoord c f n = √w_{n+τ} · gₙ(log r₀)`,
`gₙ` the modes of `cylFrame τ (chartRep f)`. -/
theorem traceCoord_eq_cylMode (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (n : ℤ) :
    traceCoord c f n = (Real.sqrt (traceWeight (n + c.τ)) : ℂ) *
      cylMode c.τ (cylFrame c.τ (chartRep 𝔛 f c.j)) n (Real.log c.r₀) := by
  rw [traceCoord_eq_chartRep, cylMode_cylFrame, Real.exp_log c.r₀_pos, NeckCircle.factor,
    Real.rpow_def_of_pos c.r₀_pos]
  push_cast
  rw [mul_comm ((Real.log c.r₀ : ℝ) : ℂ) (c.τ : ℂ)]
  ring

/-- **`modeValue` of a trace is the mode value at the circle**:
`traceCoord c f n / √w = gₙ(log r₀)`. -/
theorem modeValue_traceCoord (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (φ : lp (fun _ : ℤ => ℂ) 2) (hφ : ∀ n, φ n = traceCoord c f n) (n : ℤ) :
    modeValue c.τ φ n = cylMode c.τ (cylFrame c.τ (chartRep 𝔛 f c.j)) n (Real.log c.r₀) := by
  rw [modeValue, hφ, traceCoord_eq_cylMode]
  have : (Real.sqrt (traceWeight (n + c.τ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (traceWeight_pos _)).ne'
  field_simp

end Trace

end ArithCoh.Jorgenson.Gluing.CollarDtN
