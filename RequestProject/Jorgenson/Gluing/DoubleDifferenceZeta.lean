module

public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonPolyakovSurface

/-!
# The double-difference ζ identity (gluing route, milestone G0 item 2)

For four closed-surface spectra (fibre pair `e₁, e₀`, capped-base pair `f₁, f₀`; see
`docs/Jorgenson/DESIGN_SPIKE_C3C4.md`, §2.2(a)), suppose that the two-term small-time heat
coefficients cancel in the alternating sum. Then the alternating sum of the branch's finite-part
values `HeatZetaBridge.twoTermZetaDerivativeValue` (`= ζ'(0)`) is the *convergent* integral

  `Σ± ζ'(0) = ∫₀^∞ D(t) dt / t`,  `D = θ⁺_{e₁} - θ⁺_{e₀} - θ⁺_{f₁} + θ⁺_{f₀}`,

with `θ⁺ = spectralTrace - #zero modes` (`PolyakovSurface.positiveTrace`); hence, with
`log det' = -ζ'(0)`, `Σ± log det' = -∫₀^∞ D(t) dt / t`.

* `derivValue_doubleDifference`: the statement for four abstract heat-type functions
  `F_j` with coefficients `(b_j, c_j)` in the cutoff-free normalization
  `ZetaContinuity.derivValue`, assuming only that each finite-part integrand
  `remainder F_j b_j c_j t / t` is integrable on `(0, ∞)`.
* `derivValue_doubleDifference_of_bounds`: the same with the integrability replaced by the
  explicit decay hypotheses: `F_j` measurable,
  `|F_j t - b_j/t - c_j| ≤ C t^κ` on `(0, 1]` (`κ > 0`, small time) and
  `|F_j t| ≤ C e^{-εt}` on `(1, ∞)` (`ε > 0`, large time).
* `doubleDifference_twoTermZetaDerivativeValue_positive`: the spectral version for
  `SpectralControl` / `TwoTermExpansion` data with arbitrary zero modes and arbitrary
  admissible cutoffs `a_j ∈ (0, E_j.time]`; the decay at `0` is the `TwoTermExpansion` remainder
  bound, the decay at `∞` comes from `SpectralControl` (positive spectrum, `θ⁺ = O(e^{-λ₁ t})`),
  both already used in `twoTermZetaDerivativeValue_eq_derivValue`.
* `doubleDifference_twoTermZetaDerivativeValue`: the design-spike signature (empty
  `ZeroIndex`, so `θ⁺ = spectralTrace`), and `doubleDifference_logDet`, the `log det` sign.
* `doubleDifference_integrand_integrable`: the integrability side lemma.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Jorgenson.ZetaContinuity

/-! ### Abstract heat-type functions -/

theorem remainder_doubleDifference_div (F₁ F₀ G₁ G₀ : ℝ → ℝ) {b₁ c₁ b₀ c₀ b₁' c₁' b₀' c₀' : ℝ}
    (hb : b₁ - b₀ - b₁' + b₀' = 0) (hc : c₁ - c₀ - c₁' + c₀' = 0) (t : ℝ) :
    remainder F₁ b₁ c₁ t / t - remainder F₀ b₀ c₀ t / t - remainder G₁ b₁' c₁' t / t +
        remainder G₀ b₀' c₀' t / t = (F₁ t - F₀ t - G₁ t + G₀ t) / t := by
  simp only [remainder, Set.indicator]
  split_ifs
  · rw [show b₁ = b₀ + b₁' - b₀' by linarith, show c₁ = c₀ + c₁' - c₀' by linarith]
    ring
  · ring

/-- **Double difference, abstract form.** If the leading and constant small-time coefficients
cancel in the alternating sum, the alternating sum of the finite-part values `derivValue` is the
convergent integral of `D(t)/t`, `D = F₁ - F₀ - G₁ + G₀`. -/
theorem derivValue_doubleDifference {F₁ F₀ G₁ G₀ : ℝ → ℝ} {b₁ c₁ b₀ c₀ b₁' c₁' b₀' c₀' : ℝ}
    (h₁ : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder F₀ b₀ c₀ t / t) (Ioi 0))
    (h₁' : IntegrableOn (fun t => remainder G₁ b₁' c₁' t / t) (Ioi 0))
    (h₀' : IntegrableOn (fun t => remainder G₀ b₀' c₀' t / t) (Ioi 0))
    (hb : b₁ - b₀ - b₁' + b₀' = 0) (hc : c₁ - c₀ - c₁' + c₀' = 0) :
    IntegrableOn (fun t => (F₁ t - F₀ t - G₁ t + G₀ t) / t) (Ioi 0) ∧
      derivValue F₁ b₁ c₁ - derivValue F₀ b₀ c₀ - derivValue G₁ b₁' c₁' +
          derivValue G₀ b₀' c₀' =
        ∫ t in Ioi 0, (F₁ t - F₀ t - G₁ t + G₀ t) / t := by
  have hpt := remainder_doubleDifference_div F₁ F₀ G₁ G₀ hb hc
  have hA : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t - remainder F₀ b₀ c₀ t / t)
      (Ioi 0) := h₁.sub h₀
  have hB : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t - remainder F₀ b₀ c₀ t / t -
      remainder G₁ b₁' c₁' t / t) (Ioi 0) := hA.sub h₁'
  have hC : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t - remainder F₀ b₀ c₀ t / t -
      remainder G₁ b₁' c₁' t / t + remainder G₀ b₀' c₀' t / t) (Ioi 0) := hB.add h₀'
  refine ⟨hC.congr_fun (fun t _ => hpt t) measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)]
  rw [integral_add hB h₀', integral_sub hA h₁', integral_sub h₁ h₀]
  unfold derivValue
  rw [show b₁ = b₀ + b₁' - b₀' by linarith, show c₁ = c₀ + c₁' - c₀' by linarith]
  ring

/-- The finite-part integrand is integrable under explicit decay at `0` and `∞`. -/
theorem remainder_div_integrableOn_of_bounds {F : ℝ → ℝ} {b c C κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hF : Measurable F)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, |F t - b / t - c| ≤ C * t ^ κ)
    (hl : ∀ t ∈ Ioi (1 : ℝ), |F t| ≤ C * Real.exp (-ε * t)) :
    IntegrableOn (fun t => remainder F b c t / t) (Ioi 0) := by
  refine Integrable.mono' (bound_integrable (C := C) hκ hε) ?_ ?_
  · refine (Measurable.div ?_ measurable_id).aestronglyMeasurable
    exact hF.sub (Measurable.indicator (by fun_prop) measurableSet_Ioc)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => remainder_div_le hs hl ht

/-- **Double difference with explicit decay hypotheses.** Each `F_j` is measurable, has the
two-term small-time behaviour `|F_j t - b_j/t - c_j| ≤ C t^κ` on `(0, 1]`, and decays as
`|F_j t| ≤ C e^{-εt}` on `(1, ∞)`. If `Σ± b_j = Σ± c_j = 0`, then
`Σ± derivValue F_j b_j c_j = ∫₀^∞ D(t)/t dt` (convergent). -/
theorem derivValue_doubleDifference_of_bounds {F₁ F₀ G₁ G₀ : ℝ → ℝ}
    {b₁ c₁ b₀ c₀ b₁' c₁' b₀' c₀' C κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hm₁ : Measurable F₁) (hm₀ : Measurable F₀) (hm₁' : Measurable G₁) (hm₀' : Measurable G₀)
    (hs₁ : ∀ t ∈ Ioc (0 : ℝ) 1, |F₁ t - b₁ / t - c₁| ≤ C * t ^ κ)
    (hs₀ : ∀ t ∈ Ioc (0 : ℝ) 1, |F₀ t - b₀ / t - c₀| ≤ C * t ^ κ)
    (hs₁' : ∀ t ∈ Ioc (0 : ℝ) 1, |G₁ t - b₁' / t - c₁'| ≤ C * t ^ κ)
    (hs₀' : ∀ t ∈ Ioc (0 : ℝ) 1, |G₀ t - b₀' / t - c₀'| ≤ C * t ^ κ)
    (hl₁ : ∀ t ∈ Ioi (1 : ℝ), |F₁ t| ≤ C * Real.exp (-ε * t))
    (hl₀ : ∀ t ∈ Ioi (1 : ℝ), |F₀ t| ≤ C * Real.exp (-ε * t))
    (hl₁' : ∀ t ∈ Ioi (1 : ℝ), |G₁ t| ≤ C * Real.exp (-ε * t))
    (hl₀' : ∀ t ∈ Ioi (1 : ℝ), |G₀ t| ≤ C * Real.exp (-ε * t))
    (hb : b₁ - b₀ - b₁' + b₀' = 0) (hc : c₁ - c₀ - c₁' + c₀' = 0) :
    IntegrableOn (fun t => (F₁ t - F₀ t - G₁ t + G₀ t) / t) (Ioi 0) ∧
      derivValue F₁ b₁ c₁ - derivValue F₀ b₀ c₀ - derivValue G₁ b₁' c₁' +
          derivValue G₀ b₀' c₀' =
        ∫ t in Ioi 0, (F₁ t - F₀ t - G₁ t + G₀ t) / t :=
  derivValue_doubleDifference
    (remainder_div_integrableOn_of_bounds hκ hε hm₁ hs₁ hl₁)
    (remainder_div_integrableOn_of_bounds hκ hε hm₀ hs₀ hl₀)
    (remainder_div_integrableOn_of_bounds hκ hε hm₁' hs₁' hl₁')
    (remainder_div_integrableOn_of_bounds hκ hε hm₀' hs₀' hl₀') hb hc

/-! ### Laplace / Tonelli form -/

theorem integral_exp_neg_mul_Ioi {t : ℝ} (ht : 0 < t) :
    ∫ lam in Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / t := by
  have h := integral_exp_mul_Ioi (a := -t) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [show (fun lam : ℝ => Real.exp (-(lam * t))) = fun lam => Real.exp (-t * lam) by
    funext lam; ring_nf, h]
  field_simp

theorem integrableOn_exp_neg_mul_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun lam : ℝ => Real.exp (-(lam * t))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0
  refine h.congr_fun (fun lam _ => ?_) measurableSet_Ioi
  ring_nf

/-- **Tonelli / Laplace form.** If `D(t)/t` is integrable on `(0, ∞)`, then
`∫₀^∞ D(t) dt/t = ∫₀^∞ T(λ) dλ` with `T(λ) = ∫₀^∞ e^{-λt} D(t) dt`. -/
theorem integral_div_eq_integral_laplace {D : ℝ → ℝ}
    (hD : IntegrableOn (fun t => D t / t) (Ioi 0)) :
    ∫ t in Ioi 0, D t / t = ∫ lam in Ioi 0, ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t := by
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  have hDm : AEStronglyMeasurable D μ := by
    refine (hD.aestronglyMeasurable.mul aestronglyMeasurable_id).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    show D t / t * t = D t
    field_simp
  have hinner : ∀ t, 0 < t → ∫ lam in Ioi 0, Real.exp (-(lam * t)) * D t = D t / t := by
    intro t ht
    rw [integral_mul_const, integral_exp_neg_mul_Ioi ht]; ring
  have hF : Integrable (Function.uncurry fun lam t => Real.exp (-(lam * t)) * D t)
      (μ.prod μ) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun lam t => Real.exp (-(lam * t)) * D t)
        (μ.prod μ) := by
      have hc : Continuous fun p : ℝ × ℝ => Real.exp (-(p.1 * p.2)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hDm.comp_snd
    rw [integrable_prod_iff' hm]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (integrableOn_exp_neg_mul_Ioi ht).mul_const (D t)
    · refine (hD.norm).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      simp only [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      rw [integral_mul_const, integral_exp_neg_mul_Ioi ht, abs_div, abs_of_pos ht]; ring
  rw [integral_integral_swap hF]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hinner t ht).symm)

/-- **Double difference, Laplace form**: `Σ± derivValue = ∫₀^∞ T(λ) dλ`,
`T(λ) = ∫₀^∞ e^{-λt} D(t) dt`. -/
theorem derivValue_doubleDifference_laplace {F₁ F₀ G₁ G₀ : ℝ → ℝ}
    {b₁ c₁ b₀ c₀ b₁' c₁' b₀' c₀' : ℝ}
    (h₁ : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder F₀ b₀ c₀ t / t) (Ioi 0))
    (h₁' : IntegrableOn (fun t => remainder G₁ b₁' c₁' t / t) (Ioi 0))
    (h₀' : IntegrableOn (fun t => remainder G₀ b₀' c₀' t / t) (Ioi 0))
    (hb : b₁ - b₀ - b₁' + b₀' = 0) (hc : c₁ - c₀ - c₁' + c₀' = 0) :
    derivValue F₁ b₁ c₁ - derivValue F₀ b₀ c₀ - derivValue G₁ b₁' c₁' +
        derivValue G₀ b₀' c₀' =
      ∫ lam in Ioi 0, ∫ t in Ioi 0,
        Real.exp (-(lam * t)) * (F₁ t - F₀ t - G₁ t + G₀ t) := by
  obtain ⟨hI, hV⟩ := derivValue_doubleDifference h₁ h₀ h₁' h₀' hb hc
  rw [hV, integral_div_eq_integral_laplace hI]

/-! ### Spectral form, via the branch's `twoTermZetaDerivativeValue` -/

open ArithCoh.Archimedean ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Archimedean.AtlasPort.PolyakovSurface

variable {ι₁ ι₀ κ₁ κ₀ : Type*} {e₁ : ι₁ → ℝ} {e₀ : ι₀ → ℝ} {f₁ : κ₁ → ℝ} {f₀ : κ₀ → ℝ}

/-- The double difference of the zero-mode-removed heat traces. -/
def doubleDifferenceTrace (e₁ : ι₁ → ℝ) (e₀ : ι₀ → ℝ) (f₁ : κ₁ → ℝ) (f₀ : κ₀ → ℝ)
    (t : ℝ) : ℝ :=
  positiveTrace e₁ t - positiveTrace e₀ t - positiveTrace f₁ t + positiveTrace f₀ t

/-- **Spectral double difference (general zero modes, general cutoffs).** -/
theorem doubleDifference_twoTermZetaDerivativeValue_positive
    (S₁ : SpectralControl e₁) (S₀ : SpectralControl e₀)
    (T₁ : SpectralControl f₁) (T₀ : SpectralControl f₀)
    (E₁ : TwoTermExpansion e₁) (E₀ : TwoTermExpansion e₀)
    (F₁ : TwoTermExpansion f₁) (F₀ : TwoTermExpansion f₀)
    {a₁ a₀ a₁' a₀' : ℝ} (ha₁ : 0 < a₁) (ha₁E : a₁ ≤ E₁.time) (ha₀ : 0 < a₀)
    (ha₀E : a₀ ≤ E₀.time) (ha₁' : 0 < a₁') (ha₁'F : a₁' ≤ F₁.time) (ha₀' : 0 < a₀')
    (ha₀'F : a₀' ≤ F₀.time)
    (hlead : E₁.leading - E₀.leading - F₁.leading + F₀.leading = 0)
    (hconst : (E₁.constantTerm - (Nat.card (ZeroIndex e₁) : ℝ)) -
        (E₀.constantTerm - (Nat.card (ZeroIndex e₀) : ℝ)) -
        (F₁.constantTerm - (Nat.card (ZeroIndex f₁) : ℝ)) +
        (F₀.constantTerm - (Nat.card (ZeroIndex f₀) : ℝ)) = 0) :
    IntegrableOn (fun t => doubleDifferenceTrace e₁ e₀ f₁ f₀ t / t) (Ioi 0) ∧
      twoTermZetaDerivativeValue e₁ E₁ a₁ - twoTermZetaDerivativeValue e₀ E₀ a₀ -
          twoTermZetaDerivativeValue f₁ F₁ a₁' + twoTermZetaDerivativeValue f₀ F₀ a₀' =
        ∫ t in Ioi 0, doubleDifferenceTrace e₁ e₀ f₁ f₀ t / t := by
  obtain ⟨i₁, v₁⟩ := twoTermZetaDerivativeValue_eq_derivValue S₁ E₁ ha₁ ha₁E
  obtain ⟨i₀, v₀⟩ := twoTermZetaDerivativeValue_eq_derivValue S₀ E₀ ha₀ ha₀E
  obtain ⟨i₁', v₁'⟩ := twoTermZetaDerivativeValue_eq_derivValue T₁ F₁ ha₁' ha₁'F
  obtain ⟨i₀', v₀'⟩ := twoTermZetaDerivativeValue_eq_derivValue T₀ F₀ ha₀' ha₀'F
  rw [v₁, v₀, v₁', v₀']
  exact derivValue_doubleDifference i₁ i₀ i₁' i₀' hlead hconst

/-- The integrability side lemma for the double-difference integrand. -/
theorem doubleDifference_integrand_integrable
    (S₁ : SpectralControl e₁) (S₀ : SpectralControl e₀)
    (T₁ : SpectralControl f₁) (T₀ : SpectralControl f₀)
    (E₁ : TwoTermExpansion e₁) (E₀ : TwoTermExpansion e₀)
    (F₁ : TwoTermExpansion f₁) (F₀ : TwoTermExpansion f₀)
    (hlead : E₁.leading - E₀.leading - F₁.leading + F₀.leading = 0)
    (hconst : (E₁.constantTerm - (Nat.card (ZeroIndex e₁) : ℝ)) -
        (E₀.constantTerm - (Nat.card (ZeroIndex e₀) : ℝ)) -
        (F₁.constantTerm - (Nat.card (ZeroIndex f₁) : ℝ)) +
        (F₀.constantTerm - (Nat.card (ZeroIndex f₀) : ℝ)) = 0) :
    IntegrableOn (fun t => doubleDifferenceTrace e₁ e₀ f₁ f₀ t / t) (Ioi 0) :=
  (doubleDifference_twoTermZetaDerivativeValue_positive S₁ S₀ T₁ T₀ E₁ E₀ F₁ F₀
    E₁.time_pos le_rfl E₀.time_pos le_rfl F₁.time_pos le_rfl F₀.time_pos le_rfl
    hlead hconst).1

theorem positiveTrace_of_isEmpty {ι : Type*} {e : ι → ℝ} [IsEmpty (ZeroIndex e)] (t : ℝ) :
    positiveTrace e t = spectralTrace e t := by
  simp [positiveTrace]

/-- **Double difference, design-spike signature.** Four spectra with no zero modes; if the
leading and constant heat coefficients cancel in the alternating sum, the alternating sum of the
finite-part `ζ'(0)` values equals `∫₀^∞ D(t) dt/t` with `D` the alternating sum of the heat
traces (the integral converges). -/
theorem doubleDifference_twoTermZetaDerivativeValue
    [IsEmpty (ZeroIndex e₁)] [IsEmpty (ZeroIndex e₀)] [IsEmpty (ZeroIndex f₁)]
    [IsEmpty (ZeroIndex f₀)]
    (S₁ : SpectralControl e₁) (S₀ : SpectralControl e₀)
    (T₁ : SpectralControl f₁) (T₀ : SpectralControl f₀)
    (E₁ : TwoTermExpansion e₁) (E₀ : TwoTermExpansion e₀)
    (F₁ : TwoTermExpansion f₁) (F₀ : TwoTermExpansion f₀)
    {a₁ a₀ a₁' a₀' : ℝ} (ha₁ : 0 < a₁) (ha₁E : a₁ ≤ E₁.time) (ha₀ : 0 < a₀)
    (ha₀E : a₀ ≤ E₀.time) (ha₁' : 0 < a₁') (ha₁'F : a₁' ≤ F₁.time) (ha₀' : 0 < a₀')
    (ha₀'F : a₀' ≤ F₀.time)
    (hlead : E₁.leading - E₀.leading - F₁.leading + F₀.leading = 0)
    (hconst : E₁.constantTerm - E₀.constantTerm - F₁.constantTerm + F₀.constantTerm = 0) :
    IntegrableOn (fun t => (spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t +
        spectralTrace f₀ t) / t) (Ioi 0) ∧
      twoTermZetaDerivativeValue e₁ E₁ a₁ - twoTermZetaDerivativeValue e₀ E₀ a₀ -
          twoTermZetaDerivativeValue f₁ F₁ a₁' + twoTermZetaDerivativeValue f₀ F₀ a₀' =
        ∫ t in Ioi 0, (spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t +
          spectralTrace f₀ t) / t := by
  have h := doubleDifference_twoTermZetaDerivativeValue_positive S₁ S₀ T₁ T₀ E₁ E₀ F₁ F₀
    ha₁ ha₁E ha₀ ha₀E ha₁' ha₁'F ha₀' ha₀'F hlead (by simpa using hconst)
  simpa only [doubleDifferenceTrace, positiveTrace_of_isEmpty] using h

/-- **Log-determinant form** (`log det = -twoTermZetaDerivativeValue`):
`Σ± log det = -∫₀^∞ D(t) dt / t`. -/
theorem doubleDifference_logDet
    [IsEmpty (ZeroIndex e₁)] [IsEmpty (ZeroIndex e₀)] [IsEmpty (ZeroIndex f₁)]
    [IsEmpty (ZeroIndex f₀)]
    (S₁ : SpectralControl e₁) (S₀ : SpectralControl e₀)
    (T₁ : SpectralControl f₁) (T₀ : SpectralControl f₀)
    (E₁ : TwoTermExpansion e₁) (E₀ : TwoTermExpansion e₀)
    (F₁ : TwoTermExpansion f₁) (F₀ : TwoTermExpansion f₀)
    {a₁ a₀ a₁' a₀' : ℝ} (ha₁ : 0 < a₁) (ha₁E : a₁ ≤ E₁.time) (ha₀ : 0 < a₀)
    (ha₀E : a₀ ≤ E₀.time) (ha₁' : 0 < a₁') (ha₁'F : a₁' ≤ F₁.time) (ha₀' : 0 < a₀')
    (ha₀'F : a₀' ≤ F₀.time)
    (hlead : E₁.leading - E₀.leading - F₁.leading + F₀.leading = 0)
    (hconst : E₁.constantTerm - E₀.constantTerm - F₁.constantTerm + F₀.constantTerm = 0) :
    (-twoTermZetaDerivativeValue e₁ E₁ a₁) - (-twoTermZetaDerivativeValue e₀ E₀ a₀) -
        ((-twoTermZetaDerivativeValue f₁ F₁ a₁') - (-twoTermZetaDerivativeValue f₀ F₀ a₀')) =
      -∫ t in Ioi 0, (spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t +
          spectralTrace f₀ t) / t := by
  rw [← (doubleDifference_twoTermZetaDerivativeValue S₁ S₀ T₁ T₀ E₁ E₀ F₁ F₀
    ha₁ ha₁E ha₀ ha₀E ha₁' ha₁'F ha₀' ha₀'F hlead hconst).2]
  ring

/-- **Spectral double difference, Laplace form** (no zero modes):
`Σ± log det = -∫₀^∞ T(λ) dλ`, `T(λ) = ∫₀^∞ e^{-λt} D(t) dt`. -/
theorem doubleDifference_logDet_laplace
    [IsEmpty (ZeroIndex e₁)] [IsEmpty (ZeroIndex e₀)] [IsEmpty (ZeroIndex f₁)]
    [IsEmpty (ZeroIndex f₀)]
    (S₁ : SpectralControl e₁) (S₀ : SpectralControl e₀)
    (T₁ : SpectralControl f₁) (T₀ : SpectralControl f₀)
    (E₁ : TwoTermExpansion e₁) (E₀ : TwoTermExpansion e₀)
    (F₁ : TwoTermExpansion f₁) (F₀ : TwoTermExpansion f₀)
    {a₁ a₀ a₁' a₀' : ℝ} (ha₁ : 0 < a₁) (ha₁E : a₁ ≤ E₁.time) (ha₀ : 0 < a₀)
    (ha₀E : a₀ ≤ E₀.time) (ha₁' : 0 < a₁') (ha₁'F : a₁' ≤ F₁.time) (ha₀' : 0 < a₀')
    (ha₀'F : a₀' ≤ F₀.time)
    (hlead : E₁.leading - E₀.leading - F₁.leading + F₀.leading = 0)
    (hconst : E₁.constantTerm - E₀.constantTerm - F₁.constantTerm + F₀.constantTerm = 0) :
    (-twoTermZetaDerivativeValue e₁ E₁ a₁) - (-twoTermZetaDerivativeValue e₀ E₀ a₀) -
        ((-twoTermZetaDerivativeValue f₁ F₁ a₁') - (-twoTermZetaDerivativeValue f₀ F₀ a₀')) =
      -∫ lam in Ioi 0, ∫ t in Ioi 0, Real.exp (-(lam * t)) *
        (spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t + spectralTrace f₀ t) := by
  have h := doubleDifference_twoTermZetaDerivativeValue S₁ S₀ T₁ T₀ E₁ E₀ F₁ F₀
    ha₁ ha₁E ha₀ ha₀E ha₁' ha₁'F ha₀' ha₀'F hlead hconst
  rw [← integral_div_eq_integral_laplace h.1, ← h.2]
  ring

end ArithCoh.Jorgenson.Gluing
