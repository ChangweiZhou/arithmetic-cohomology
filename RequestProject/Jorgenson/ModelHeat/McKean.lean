module

public import Mathlib

/-!
# The scalar heat kernel on the hyperbolic plane (McKean's formula)

Convention. `Δ` is the Laplace–Beltrami operator of the Poincaré metric `(dx² + dy²)/y²`,
`Δ = y² (∂ₓ² + ∂ᵧ²)` (non-positive, spectrum of `-Δ` in `[1/4, ∞)`). The heat kernel of
`∂ₜ = Δ` on `h` depends only on `ρ = d(z, w)` and is given by McKean's formula

  `K_h(t, ρ) = √2 e^{-t/4} / (4πt)^{3/2} · ∫_ρ^∞ r e^{-r²/(4t)} / √(cosh r - cosh ρ) dr`.

The branch's Wentworth operator `∂̄*∂̄` equals `¼ (-Δ)`, so its heat kernel is `K_h(t/4, ρ)`
(more generally the heat kernel of `c·(-Δ)` is `K_h(c t, ρ)`); D4 should rescale time accordingly.

Lean definition. We substitute `r = √(ρ² + u²)` (`u ∈ (0, ∞)`), which removes the
endpoint singularity: the reduced integrand

  `u e^{-(ρ²+u²)/(4t)} / √(cosh √(ρ²+u²) - cosh ρ)`

is bounded by `√2 e^{-(ρ²+u²)/(4t)}` (`integrand_le`), because
`cosh √(ρ²+u²) - cosh ρ ≥ u²/2` (`half_sq_le_cosh_gap`). `heatKernel_eq_mcKean` proves that
this agrees with McKean's integral over `r ∈ (ρ, ∞)` for `ρ ≥ 0`.

Proved here:
* `heatKernel_pos`: positivity for `t > 0`;
* `heatKernel_le`: the Gaussian bound `K_h(t, ρ) ≤ e^{-t/4} e^{-ρ²/(4t)} / (4πt)`;
* `heatKernel_le_exp_neg`: for every `k ≥ 0`, `K_h(t, ρ) ≤ e^{-t/4} e^{k² t} e^{-k|ρ|}/(4πt)`;
* `heatKernel_le_split`: for `δ ≤ |ρ|`,
  `K_h(t, ρ) ≤ e^{-t/4} e^{2t} e^{-δ²/(8t)} e^{-|ρ|} / (4πt)` (off-diagonal small-time decay);
* `continuousOn_heatKernel`: joint continuity on `(0, ∞) × ℝ`;
* `heatKernel_neg`: evenness in `ρ`.

Not proved here: that `K_h` solves the heat equation `∂ₜ K = ∂ρ² K + coth ρ ∂ρ K` and its
smoothness (differentiation under the integral sign), and the delta-initial condition.
-/

@[expose] public noncomputable section

open Real MeasureTheory Set Filter Topology

namespace ArithCoh.Jorgenson.ModelHeat

/-- `cosh a - cosh b ≥ (a² - b²)/2` for `0 ≤ b ≤ a`. -/
theorem half_sq_sub_le_cosh_sub {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (a ^ 2 - b ^ 2) / 2 ≤ Real.cosh a - Real.cosh b := by
  set p := (a + b) / 2
  set q := (a - b) / 2
  have hp : 0 ≤ p := by simp only [p]; linarith
  have hq : 0 ≤ q := by simp only [q]; linarith
  have ha : a = p + q := by simp only [p, q]; ring
  have hb' : b = p - q := by simp only [p, q]; ring
  have hdiff : Real.cosh a - Real.cosh b = 2 * (Real.sinh p * Real.sinh q) := by
    rw [ha, hb', Real.cosh_add, Real.cosh_sub]; ring
  have h1 : p ≤ Real.sinh p := Real.self_le_sinh_iff.mpr hp
  have h2 : q ≤ Real.sinh q := Real.self_le_sinh_iff.mpr hq
  have h3 : p * q ≤ Real.sinh p * Real.sinh q := mul_le_mul h1 h2 hq (hp.trans h1)
  have h4 : (a ^ 2 - b ^ 2) / 2 = 2 * (p * q) := by rw [ha, hb']; ring
  rw [hdiff, h4]; linarith

/-- The key lower bound behind the bounded reduced integrand. -/
theorem half_sq_le_cosh_gap (ρ u : ℝ) :
    u ^ 2 / 2 ≤ Real.cosh (Real.sqrt (ρ ^ 2 + u ^ 2)) - Real.cosh ρ := by
  have hab : |ρ| ≤ Real.sqrt (ρ ^ 2 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
  have h := half_sq_sub_le_cosh_sub (abs_nonneg ρ) hab
  rw [Real.cosh_abs, Real.sq_sqrt (by positivity), sq_abs] at h
  linarith

/-- The reduced McKean integrand (after `r = √(ρ² + u²)`). -/
def integrand (t ρ u : ℝ) : ℝ :=
  u * Real.exp (-(ρ ^ 2 + u ^ 2) / (4 * t)) /
    Real.sqrt (Real.cosh (Real.sqrt (ρ ^ 2 + u ^ 2)) - Real.cosh ρ)

theorem cosh_gap_pos (ρ : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < Real.cosh (Real.sqrt (ρ ^ 2 + u ^ 2)) - Real.cosh ρ :=
  lt_of_lt_of_le (by positivity) (half_sq_le_cosh_gap ρ u)

theorem integrand_nonneg (t ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ integrand t ρ u := by
  unfold integrand; positivity

theorem integrand_pos (t ρ : ℝ) {u : ℝ} (hu : 0 < u) : 0 < integrand t ρ u := by
  unfold integrand
  exact div_pos (mul_pos hu (Real.exp_pos _)) (Real.sqrt_pos.mpr (cosh_gap_pos ρ hu))

/-- The reduced integrand is bounded by a Gaussian (no endpoint singularity). -/
theorem integrand_le (t ρ : ℝ) {u : ℝ} (hu : 0 < u) :
    integrand t ρ u ≤ Real.sqrt 2 * Real.exp (-(ρ ^ 2 + u ^ 2) / (4 * t)) := by
  unfold integrand
  set G := Real.cosh (Real.sqrt (ρ ^ 2 + u ^ 2)) - Real.cosh ρ
  have hG : 0 < G := cosh_gap_pos ρ hu
  have hD : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  have hkey : u ≤ Real.sqrt 2 * Real.sqrt G := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    have := half_sq_le_cosh_gap ρ u
    linarith
  rw [div_le_iff₀ hD]
  have he := Real.exp_pos (-(ρ ^ 2 + u ^ 2) / (4 * t))
  nlinarith

/-- The Gaussian majorant, split. -/
theorem exp_split {t : ℝ} (ht : 0 < t) (ρ u : ℝ) :
    Real.exp (-(ρ ^ 2 + u ^ 2) / (4 * t)) =
      Real.exp (-ρ ^ 2 / (4 * t)) * Real.exp (-(1 / (4 * t)) * u ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

theorem measurable_integrand (t ρ : ℝ) : Measurable (integrand t ρ) := by
  unfold integrand; fun_prop

theorem integrableOn_integrand {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    IntegrableOn (integrand t ρ) (Ioi 0) := by
  have hg : Integrable (fun u => Real.sqrt 2 * Real.exp (-ρ ^ 2 / (4 * t)) *
      Real.exp (-(1 / (4 * t)) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine Integrable.mono' hg.integrableOn
    (measurable_integrand t ρ).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
  rw [Real.norm_of_nonneg (integrand_nonneg t ρ (le_of_lt hu)), mul_assoc, ← exp_split ht]
  exact integrand_le t ρ hu

/-- The model heat kernel `K_h(t, ρ)` on the hyperbolic plane (McKean), in reduced form. The
prefactor `(4πt)·√(4πt)` is `(4πt)^{3/2}`. -/
def heatKernel (t ρ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (-t / 4) / ((4 * π * t) * Real.sqrt (4 * π * t)) *
    ∫ u in Ioi (0 : ℝ), integrand t ρ u

theorem heatKernel_neg (t ρ : ℝ) : heatKernel t (-ρ) = heatKernel t ρ := by
  simp [heatKernel, integrand, Real.cosh_neg]

theorem integral_integrand_pos {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    0 < ∫ u in Ioi (0 : ℝ), integrand t ρ u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => integrand_nonneg t ρ (le_of_lt hu))
    (integrableOn_integrand ht ρ)]
  have : Function.support (integrand t ρ) ∩ Ioi 0 = Ioi 0 := by
    ext u
    simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
    exact fun hu => (integrand_pos t ρ hu).ne'
  rw [this, Real.volume_Ioi]
  simp

theorem prefactor_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.sqrt 2 * Real.exp (-t / 4) / ((4 * π * t) * Real.sqrt (4 * π * t)) := by
  have : 0 < 4 * π * t := by positivity
  have : 0 < Real.sqrt (4 * π * t) := Real.sqrt_pos.mpr this
  positivity

/-- Positivity of the model heat kernel. -/
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (ρ : ℝ) : 0 < heatKernel t ρ :=
  mul_pos (prefactor_pos ht) (integral_integrand_pos ht ρ)

/-- **Gaussian upper bound**: `K_h(t, ρ) ≤ e^{-t/4} e^{-ρ²/(4t)} / (4πt)`. -/
theorem heatKernel_le {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    heatKernel t ρ ≤ Real.exp (-t / 4) * Real.exp (-ρ ^ 2 / (4 * t)) / (4 * π * t) := by
  have hint : ∫ u in Ioi (0 : ℝ), integrand t ρ u ≤
      Real.sqrt 2 * Real.exp (-ρ ^ 2 / (4 * t)) * (Real.sqrt (4 * π * t) / 2) := by
    calc ∫ u in Ioi (0 : ℝ), integrand t ρ u
        ≤ ∫ u in Ioi (0 : ℝ), Real.sqrt 2 * Real.exp (-ρ ^ 2 / (4 * t)) *
            Real.exp (-(1 / (4 * t)) * u ^ 2) := by
          refine setIntegral_mono_on (integrableOn_integrand ht ρ)
            ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).integrableOn
            measurableSet_Ioi fun u hu => ?_
          rw [mul_assoc, ← exp_split ht]
          exact integrand_le t ρ hu
      _ = Real.sqrt 2 * Real.exp (-ρ ^ 2 / (4 * t)) * (Real.sqrt (4 * π * t) / 2) := by
          rw [integral_const_mul, integral_gaussian_Ioi]
          congr 3
          field_simp
  have hP := prefactor_pos ht
  have h4 : 0 < 4 * π * t := by positivity
  have hs : 0 < Real.sqrt (4 * π * t) := Real.sqrt_pos.mpr h4
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc heatKernel t ρ
      ≤ Real.sqrt 2 * Real.exp (-t / 4) / ((4 * π * t) * Real.sqrt (4 * π * t)) *
          (Real.sqrt 2 * Real.exp (-ρ ^ 2 / (4 * t)) * (Real.sqrt (4 * π * t) / 2)) :=
        mul_le_mul_of_nonneg_left hint hP.le
    _ = Real.exp (-t / 4) * Real.exp (-ρ ^ 2 / (4 * t)) / (4 * π * t) := by
        field_simp
        rw [h2]

/-- `ρ²/(4t) ≥ k|ρ| - k²t`, the AM–GM step turning the Gaussian into exponential decay. -/
theorem exp_gauss_le_exp {t : ℝ} (ht : 0 < t) (ρ k : ℝ) :
    Real.exp (-ρ ^ 2 / (4 * t)) ≤ Real.exp (k ^ 2 * t) * Real.exp (-k * |ρ|) := by
  rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
  nlinarith [sq_nonneg (|ρ| - 2 * k * t)]

/-- Exponential decay form of the Gaussian bound (any rate `k`). -/
theorem heatKernel_le_exp_neg {t : ℝ} (ht : 0 < t) (ρ k : ℝ) :
    heatKernel t ρ ≤
      Real.exp (-t / 4) * Real.exp (k ^ 2 * t) * Real.exp (-k * |ρ|) / (4 * π * t) := by
  refine (heatKernel_le ht ρ).trans ?_
  have h4 : 0 < 4 * π * t := by positivity
  have h := exp_gauss_le_exp ht ρ k
  have he := Real.exp_pos (-t / 4)
  rw [div_le_div_iff_of_pos_right h4]
  calc Real.exp (-t / 4) * Real.exp (-ρ ^ 2 / (4 * t))
      ≤ Real.exp (-t / 4) * (Real.exp (k ^ 2 * t) * Real.exp (-k * |ρ|)) :=
        mul_le_mul_of_nonneg_left h he.le
    _ = _ := by ring

/-- Off-diagonal form: if `δ ≤ |ρ|` then
`K_h(t, ρ) ≤ e^{-t/4} e^{2t} e^{-δ²/(8t)} e^{-|ρ|}/(4πt)`. -/
theorem heatKernel_le_split {t : ℝ} (ht : 0 < t) {ρ δ : ℝ} (hδ : 0 ≤ δ) (hρ : δ ≤ |ρ|) :
    heatKernel t ρ ≤ Real.exp (-t / 4) * Real.exp (2 * t) * Real.exp (-δ ^ 2 / (8 * t)) *
      Real.exp (-|ρ|) / (4 * π * t) := by
  refine (heatKernel_le ht ρ).trans ?_
  have h4 : 0 < 4 * π * t := by positivity
  rw [mul_assoc (Real.exp (-t / 4) * Real.exp (2 * t)), mul_assoc (Real.exp (-t / 4))]
  gcongr
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : δ ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs ρ]; exact pow_le_pow_left₀ hδ hρ 2
  have h2 : -ρ ^ 2 / (4 * t) = -ρ ^ 2 / (8 * t) + -ρ ^ 2 / (8 * t) := by field_simp; ring
  have h3 : -ρ ^ 2 / (8 * t) ≤ -δ ^ 2 / (8 * t) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have h5 : -ρ ^ 2 / (8 * t) ≤ 2 * t + -|ρ| := by
    rw [div_le_iff₀ (by positivity)]
    have : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
    nlinarith [sq_nonneg (|ρ| - 4 * t)]
  linarith

/-! ### Continuity -/

theorem continuousAt_integrand {p : ℝ × ℝ} (ht : 0 < p.1) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun q : ℝ × ℝ => integrand q.1 q.2 u) p := by
  unfold integrand
  have hG := cosh_gap_pos p.2 hu
  have h4 : (4 * p.1) ≠ 0 := by positivity
  apply ContinuousAt.div
  · fun_prop (disch := exact h4)
  · fun_prop
  · exact (Real.sqrt_pos.mpr hG).ne'

/-- Joint continuity of `K_h` at every point with `t > 0` (dominated convergence). -/
theorem continuousAt_heatKernel {p : ℝ × ℝ} (ht : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => heatKernel q.1 q.2) p := by
  unfold heatKernel
  have h4 : 0 < 4 * π * p.1 := by positivity
  apply ContinuousAt.mul
  · have hs : 0 < Real.sqrt (4 * π * p.1) := Real.sqrt_pos.mpr h4
    have hne : (4 * π * p.1) * Real.sqrt (4 * π * p.1) ≠ 0 := by positivity
    fun_prop (disch := exact hne)
  · set t := p.1
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo (t / 2) (2 * t) :=
      (continuous_fst.tendsto p).eventually (Ioo_mem_nhds (by linarith) (by linarith))
    apply continuousAt_of_dominated
      (bound := fun u => Real.sqrt 2 * Real.exp (-(1 / (8 * t)) * u ^ 2))
    · exact Eventually.of_forall fun q => (measurable_integrand _ _).aestronglyMeasurable
    · filter_upwards [hev] with q hq
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      rw [Real.norm_of_nonneg (integrand_nonneg _ _ (le_of_lt hu))]
      refine (integrand_le _ _ hu).trans ?_
      have hq1 : 0 < q.1 := by linarith [hq.1]
      gcongr
      rw [neg_div, neg_mul, neg_le_neg_iff]
      calc 1 / (8 * t) * u ^ 2 = u ^ 2 / (8 * t) := by ring
        _ ≤ u ^ 2 / (4 * q.1) :=
          div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith [hq.2])
        _ ≤ (q.2 ^ 2 + u ^ 2) / (4 * q.1) := by gcongr; nlinarith [sq_nonneg q.2]
    · exact ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).restrict
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => continuousAt_integrand ht hu

theorem continuousOn_heatKernel :
    ContinuousOn (fun q : ℝ × ℝ => heatKernel q.1 q.2) {q | 0 < q.1} :=
  fun _ hp => (continuousAt_heatKernel hp).continuousWithinAt

/-! ### Agreement with McKean's integral -/

/-- McKean's formula in its original form: for `ρ ≥ 0`,
`K_h(t, ρ) = √2 e^{-t/4}/(4πt)^{3/2} ∫_ρ^∞ r e^{-r²/(4t)} / √(cosh r - cosh ρ) dr`. -/
theorem heatKernel_eq_mcKean (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    heatKernel t ρ =
      Real.sqrt 2 * Real.exp (-t / 4) / ((4 * π * t) * Real.sqrt (4 * π * t)) *
        ∫ r in Ioi ρ, r * Real.exp (-r ^ 2 / (4 * t)) / Real.sqrt (Real.cosh r - Real.cosh ρ) := by
  unfold heatKernel
  congr 1
  set f : ℝ → ℝ := fun u => Real.sqrt (ρ ^ 2 + u ^ 2)
  have himg : f '' Ioi 0 = Ioi ρ := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      show ρ < Real.sqrt (ρ ^ 2 + u ^ 2)
      rw [Real.lt_sqrt hρ]
      have : 0 < u ^ 2 := by have := (mem_Ioi.mp hu); positivity
      linarith
    · intro hr
      have hr' : ρ < r := hr
      refine ⟨Real.sqrt (r ^ 2 - ρ ^ 2), Real.sqrt_pos.mpr (by nlinarith), ?_⟩
      show Real.sqrt (ρ ^ 2 + Real.sqrt (r ^ 2 - ρ ^ 2) ^ 2) = r
      rw [Real.sq_sqrt (by nlinarith), show ρ ^ 2 + (r ^ 2 - ρ ^ 2) = r ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (u / Real.sqrt (ρ ^ 2 + u ^ 2)) (Ioi 0) u := by
    intro u hu
    have hS : 0 < ρ ^ 2 + u ^ 2 := by have := (mem_Ioi.mp hu); positivity
    have h1 : HasDerivAt (fun v => ρ ^ 2 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (ρ ^ 2)
    have h2 := h1.sqrt hS.ne'
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h2 using 1
    have : 0 < Real.sqrt (ρ ^ 2 + u ^ 2) := Real.sqrt_pos.mpr hS
    field_simp
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv h
    have hu' : 0 < u := hu
    have hv' : 0 < v := hv
    simp only [f] at h
    rw [Real.sqrt_inj (by positivity) (by positivity)] at h
    have : u ^ 2 = v ^ 2 := by linarith
    exact (pow_left_inj₀ hu'.le hv'.le two_ne_zero).mp this
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  have hS : 0 < ρ ^ 2 + u ^ 2 := by positivity
  have hs : 0 < Real.sqrt (ρ ^ 2 + u ^ 2) := Real.sqrt_pos.mpr hS
  simp only [f, integrand, smul_eq_mul, Real.sq_sqrt hS.le]
  rw [abs_of_pos (div_pos hu' hs)]
  field_simp

end ArithCoh.Jorgenson.ModelHeat
