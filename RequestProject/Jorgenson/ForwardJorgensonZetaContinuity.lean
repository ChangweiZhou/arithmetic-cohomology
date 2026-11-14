module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Continuity of regularized determinants under uniform heat-trace control

This is the mechanism by which the paper passes from heat kernels to
determinants in §4 (proof of Theorem 3.12) and in [JoLu1, §4] (Theorem 3.11):
uniform convergence of (relative) zeta functions in half-planes, specialized to
the derivative at s = 0.

For a heat-type function F (zero modes already subtracted) with small-time
coefficients b₋₁, b₀, the derivative at 0 of its Mellin zeta function is the
finite-part value (cutoff 1, as in `HeatZetaBridge.twoTermZetaDerivativeValue`)

  ζ'(0) = ∫₀^∞ R(t) dt/t - b₋₁ + γ b₀,   R(t) = F(t) - 1_{(0,1]}(t) (b₋₁/t + b₀).

`derivValue_tendsto`: if F_ℓ → F pointwise, the coefficients converge, and
uniformly in ℓ
  |F_ℓ(t) - b₋₁,ℓ/t - b₀,ℓ| ≤ C t^κ on (0, 1]   (Theorem 4.5(b), uniform by 4.1/4.2),
  |F_ℓ(t)| ≤ C e^{-εt} on (1, ∞)               (Theorem 4.3/4.5(c), h⁰ = 0),
then ζ_ℓ'(0) → ζ'(0).

`derivValue_sub`: the value is additive, so relative determinants of compact
pairs are differences of determinants (the compact case of Proposition 3.10).

`theorem_3_12`: the ℓ → 0 step of Theorem 3.12 from these heat-kernel inputs. Its endpoint
is the **cusped** limit pair (Theorem 4.1), not the compact normalizations. The compact
metrics enter only through cusp erasing (Theorem 4.2 plus r-independence; see
`ForwardJorgensonCitedInputs.lean`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace ArithCoh.Jorgenson.ZetaContinuity

/-- The finite-part remainder R(t) = F(t) - 1_{(0,1]}(t)(b₋₁/t + b₀). -/
def remainder (F : ℝ → ℝ) (b c : ℝ) (t : ℝ) : ℝ :=
  F t - (Ioc 0 1).indicator (fun u => b / u + c) t

/-- ζ'(0) = ∫₀^∞ R(t)/t dt - b₋₁ + γ b₀. -/
def derivValue (F : ℝ → ℝ) (b c : ℝ) : ℝ :=
  (∫ t in Ioi 0, remainder F b c t / t) - b + Real.eulerMascheroniConstant * c

/-- The dominating function C t^{κ-1} on (0,1], C e^{-εt} on (1,∞). -/
def bound (C κ ε : ℝ) (t : ℝ) : ℝ :=
  (Ioc 0 1).indicator (fun u => C * u ^ (κ - 1)) t + (Ioi 1).indicator (fun u => C * Real.exp (-ε * u)) t

theorem bound_integrable {C κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    Integrable (bound C κ ε) (volume.restrict (Ioi 0)) := by
  have h1 : IntegrableOn (fun u : ℝ => C * u ^ (κ - 1)) (Ioc 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < κ - 1)).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
  have h2 : IntegrableOn (fun u : ℝ => C * Real.exp (-ε * u)) (Ioi 1) :=
    (exp_neg_integrableOn_Ioi 1 hε).const_mul C
  exact ((h1.integrable_indicator measurableSet_Ioc).add
    (h2.integrable_indicator measurableSet_Ioi)).restrict

/-- Uniform heat-trace control of a family. -/
structure UniformControl {α : Type*} (l : Filter α) (F : α → ℝ → ℝ) (b c : α → ℝ) where
  C : ℝ
  κ : ℝ
  ε : ℝ
  κ_pos : 0 < κ
  ε_pos : 0 < ε
  measurable : ∀ᶠ n in l, Measurable (F n)
  small : ∀ᶠ n in l, ∀ t ∈ Ioc (0 : ℝ) 1, |F n t - b n / t - c n| ≤ C * t ^ κ
  large : ∀ᶠ n in l, ∀ t ∈ Ioi (1 : ℝ), |F n t| ≤ C * Real.exp (-ε * t)

theorem remainder_div_le {F : ℝ → ℝ} {b c C κ ε : ℝ}
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, |F t - b / t - c| ≤ C * t ^ κ)
    (hl : ∀ t ∈ Ioi (1 : ℝ), |F t| ≤ C * Real.exp (-ε * t)) {t : ℝ} (ht : 0 < t) :
    ‖remainder F b c t / t‖ ≤ bound C κ ε t := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    have hn : t ∉ Ioi (1 : ℝ) := fun h => absurd h1 (not_le.mpr h)
    simp only [remainder, bound, indicator_of_mem hm, indicator_of_notMem hn, add_zero]
    rw [div_le_iff₀ ht, mul_assoc, ← Real.rpow_add_one ht.ne']
    have := hs t hm
    rw [show κ - 1 + 1 = κ by ring]
    calc |F t - (b / t + c)| = |F t - b / t - c| := by ring_nf
      _ ≤ C * t ^ κ := this
  · have hm : t ∈ Ioi (1 : ℝ) := lt_of_not_ge h1
    have hn : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    simp only [remainder, bound, indicator_of_mem hm, indicator_of_notMem hn, zero_add, sub_zero]
    rw [div_le_iff₀ ht]
    have h := hl t hm
    have hC : 0 ≤ C * Real.exp (-ε * t) := (abs_nonneg _).trans h
    nlinarith [mem_Ioi.mp hm]

/-- **Continuity of ζ'(0)** under uniform heat-trace control. -/
theorem derivValue_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {b c : α → ℝ} (U : UniformControl l F b c)
    {F₀ : ℝ → ℝ} {b₀ c₀ : ℝ}
    (hF : ∀ t, 0 < t → Tendsto (fun n => F n t) l (𝓝 (F₀ t)))
    (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => derivValue (F n) (b n) (c n)) l (𝓝 (derivValue F₀ b₀ c₀)) := by
  unfold derivValue
  refine Tendsto.add (Tendsto.sub ?_ hb) (hc.const_mul _)
  refine tendsto_integral_filter_of_dominated_convergence (bound U.C U.κ U.ε) ?_ ?_
    (bound_integrable U.κ_pos U.ε_pos) ?_
  · filter_upwards [U.measurable] with n hn
    refine (Measurable.div ?_ measurable_id).aestronglyMeasurable
    exact hn.sub (Measurable.indicator (by fun_prop) measurableSet_Ioc)
  · filter_upwards [U.small, U.large] with n hs hl
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => remainder_div_le hs hl ht
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    unfold remainder
    by_cases h1 : t ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem h1]
      exact (((hF t ht).sub ((hb.div_const t).add hc))).div_const t
    · simp only [indicator_of_notMem h1, sub_zero]
      exact (hF t ht).div_const t

/-- Additivity: the value of a difference is the difference of values. -/
theorem derivValue_sub {F₁ F₀ : ℝ → ℝ} {b₁ c₁ b₀ c₀ : ℝ}
    (h₁ : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder F₀ b₀ c₀ t / t) (Ioi 0)) :
    derivValue (fun t => F₁ t - F₀ t) (b₁ - b₀) (c₁ - c₀) =
      derivValue F₁ b₁ c₁ - derivValue F₀ b₀ c₀ := by
  unfold derivValue
  have : (fun t => remainder (fun t => F₁ t - F₀ t) (b₁ - b₀) (c₁ - c₀) t / t) =
      fun t => remainder F₁ b₁ c₁ t / t - remainder F₀ b₀ c₀ t / t := by
    funext t
    unfold remainder
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem h]; ring
    · simp only [indicator_of_notMem h]; ring
  rw [this, integral_sub h₁ h₀]
  ring

/-- **Theorem 3.12, ℓ → 0 step (cusped endpoint)**, from the §4 heat-kernel inputs. Along
the degeneration, the relative S-heat trace (with h⁰ = 0 no zero modes are subtracted)
F_ℓ = Tr(K_{µ₁,ℓ}; K_{µ₀,ℓ})[S] satisfies uniform control (Theorems 4.1, 4.3, 4.5) and
converges pointwise, with converging coefficients, to the S-heat trace of the **cusped**
limit pair (X₁, µ₁; X₀, µ₀): the punctured normalizations with the limit metrics, which are
hyperbolic in the cusps (Theorem 4.1, p. 25; Definition 4.4, Theorem 4.5). So `F₁`, `F₀`
are cusped S-traces, not compact ones. Then the relative log-determinants
log det*Δ_rel,ℓ = -ζ_ℓ'(0) converge to the cusped relative S-log-determinant
(Definition 4.6), here `-derivValue F₁ b₁ c₁ - -derivValue F₀ b₀ c₀`.

The `F₁ - F₀` shape asks for *individual* cusped S-traces with integrable remainders
(`h₁`, `h₀`). These exist only if the cusped S-Laplacian has discrete spectrum and
trace-class heat kernel (the NS-twist simplification of `ROADMAP_REVIEW.md` M2, which is
unverified). Otherwise apply `derivValue_tendsto` directly, with `F₀ :=` the cusped relative
trace of Definition 4.4.

**Do not instantiate `F₁`, `F₀` with the compact S-heat traces of the normalizations
(X′ᵢ, µ′ᵢ).** The cusped and compact heat traces differ pointwise in t; only the
determinants are expected to agree. So `hF` is unsatisfiable for them in general.
The compact metrics µ′ᵢ enter only through cusp erasing: Theorem 4.2 (p. 27) is an r → 0
limit for the different family µ^{(r)}, and joining it to this ℓ → 0 limit (p. 31) needs the
unproved S-analogue of Proposition 3.10's "for every r". Both are stated as named Props in
`ForwardJorgensonCitedInputs.lean`: `SCuspErasing`, `SCuspErasingRIndependence` and
`Theorem312Cusped`, and the compact-endpoint form actually used is `Theorem312Compact`. -/
theorem theorem_3_12 {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : α → ℝ → ℝ} {b c : α → ℝ} (U : UniformControl l F b c)
    {F₁ F₀ : ℝ → ℝ} {b₁ c₁ b₀ c₀ : ℝ}
    (h₁ : IntegrableOn (fun t => remainder F₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder F₀ b₀ c₀ t / t) (Ioi 0))
    (hF : ∀ t, 0 < t → Tendsto (fun n => F n t) l (𝓝 (F₁ t - F₀ t)))
    (hb : Tendsto b l (𝓝 (b₁ - b₀))) (hc : Tendsto c l (𝓝 (c₁ - c₀))) :
    Tendsto (fun n => -derivValue (F n) (b n) (c n)) l
      (𝓝 (-derivValue F₁ b₁ c₁ - -derivValue F₀ b₀ c₀)) := by
  have h := (derivValue_tendsto U (F₀ := fun t => F₁ t - F₀ t) hF hb hc).neg
  rw [derivValue_sub h₁ h₀] at h
  convert h using 2
  ring

/-- **Theorem 3.11** from Propositions 3.8 and 3.10 and the Polyakov formula.
`cRel ℓ` is the relative hyperbolic structure constant c_{Δ,hyp}(X_{ℓ,1}; X_{ℓ,0})
and `sev ℓ` the relative small-eigenvalue term; `cRelLim`, `sevLim` are the
same on the limit surfaces. Polyakov (Prop 1.1, [JoLu2 §7]) writes the
difference of structure constants for metrics hyperbolic near the nodes as
cRel plus an anomaly integral `pol ℓ` supported away from the (isometric)
collars, which converges; on the limit, Prop 3.10 plus Polyakov give the
compact difference c'₁ - c'₀ = cRelLim + polLim.

`sevLim` is the relative small-eigenvalue term of the **cusped** limit pair, as in Prop 3.8.
The printed Thm 3.11 (p. 21) writes sev of the compact normalizations (X′ᵢ, µ′ᵢ) instead and
swaps indices in its second display; both are recorded in `PAPER_STATUS.md`. Thm 3.13 uses the
form without sev terms. That form needs sev(X_ℓ) → sev(cusped limit), which the paper does not
derive (review M3), so it is cited directly as `CitedInputs.Theorem311Compact`. -/
theorem theorem_3_11 {α : Type*} {l : Filter α}
    (c₁ c₀ cRel sev pol : α → ℝ) (c₁' c₀' cRelLim sevLim polLim : ℝ)
    (prop38 : Tendsto (fun n => cRel n - sev n) l (𝓝 (cRelLim - sevLim)))
    (polyakov : ∀ᶠ n in l, c₁ n - c₀ n = cRel n + pol n)
    (polyakov_lim : Tendsto pol l (𝓝 polLim))
    (prop310 : c₁' - c₀' = cRelLim + polLim) :
    Tendsto (fun n => (c₁ n - c₀ n) - sev n) l (𝓝 ((c₁' - c₀') - sevLim)) := by
  have h := prop38.add polyakov_lim
  rw [prop310]
  refine (h.congr' ?_).congr' (Eventually.of_forall fun _ => rfl) |>.trans ?_
  · filter_upwards [polyakov] with n hn
    rw [hn]; ring
  · rw [show cRelLim - sevLim + polLim = cRelLim + polLim - sevLim by ring]

end ArithCoh.Jorgenson.ZetaContinuity
