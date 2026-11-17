import RequestProject.Zhang.SupNormL2

/-!
# Zhang (1992), §3: the sup norm versus `L²` bound on a compact Riemann surface

`SupNormL2.lean` proves the local estimate for a holomorphic `f` that is
continuous on all of `ℂ`. Here we remove that artificial hypothesis (only
holomorphy on a disc is used, via a continuous radial retraction onto a
closed disc), allow an arbitrary Lipschitz weight, and assemble the global
estimate on a finite atlas.

* `norm_sq_le_ball_average'`: `π ρ² |f(x)|² ≤ ∫_{B(x,ρ)} |f|²` for `f`
  holomorphic on `B(x, R)`, `ρ < R`.
* `weighted_sup_le_L2_general`: for a weight `Φ` that is `Λ`-Lipschitz on
  `B(x, ρ)`: `|f(x)|² e^{−Φ(x)} ≤ (π ρ²)⁻¹ e^{Λρ} ∫_{B(x,ρ)} |f|² e^{−Φ}`.
* `weighted_sup_le_L2_power`: for sections of `L^{⊗ n} ⊗ M`, with local
  weight `Φ = nφ + ψ` (`φ, ψ` the local weights of `L` and `M`,
  `Λ₁`- and `Λ₂`-Lipschitz) and radius `1/n`:
  `|f(x)|² e^{−nφ(x) − ψ(x)} ≤ (n²/π) e^{Λ₁ + Λ₂} ∫_{B(x,1/n)} |f|² e^{−nφ − ψ}`.
* **`sup_le_L2_atlas`** (the global estimate): on a space `X` with a measure
  `μ` covered by finitely many chart pieces `K_i`, if a section `s` of
  `L^{⊗ n} ⊗ M` has pointwise norm `N(x) = |f_i(φ_i x)|² e^{−nφ_i − ψ_i}`
  on `K_i`, the chart functions are holomorphic on discs of a fixed margin
  `r₀` around `φ_i(K_i)`, the weights are uniformly Lipschitz there, and the
  chart integrals are dominated by `C_A ∫_X N dμ` (`hcomp`: the area density
  is bounded below on the chart pieces), then for every `n ≥ 1/r₀`,

    `N(x) ≤ C_A e^{Λ₁ + Λ₂} π⁻¹ · n² · ∫_X N dμ` for all `x`,

  i.e. `‖s‖_sup ≤ C · n · ‖s‖_{L²}` with `C` independent of `n`.

The comparison `hcomp` is an explicit hypothesis: proving it for the
branch's frame atlas and area measure `complexFibreGlobalAreaMeasure`
(change of variables in the chart, the density is continuous and positive
on a compact chart piece) is not done here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Real

namespace ArithCoh.Zhang

/-- The radial retraction of `ℂ` onto `closedBall x ρ`. -/
def ballRetract (x : ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  x + (ρ / max ρ ‖z - x‖ : ℝ) • (z - x)

theorem ballRetract_continuous (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : Continuous (ballRetract x ρ) := by
  unfold ballRetract
  refine continuous_const.add (Continuous.smul ?_ (continuous_id.sub continuous_const))
  refine continuous_const.div ((continuous_const.max ((continuous_id.sub continuous_const).norm)))
    fun z => (lt_of_lt_of_le hρ (le_max_left _ _)).ne'

theorem ballRetract_eq_self (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ closedBall x ρ) :
    ballRetract x ρ z = z := by
  unfold ballRetract
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [max_eq_left hz, div_self hρ.ne', one_smul, add_sub_cancel]

theorem ballRetract_mem (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    ballRetract x ρ z ∈ closedBall x ρ := by
  unfold ballRetract
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hm : 0 < max ρ ‖z - x‖ := lt_of_lt_of_le hρ (le_max_left _ _)
  rw [abs_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

/-- **Sub-mean-value property**, only holomorphy on the disc assumed. -/
theorem norm_sq_le_ball_average' (f : ℂ → ℂ) (x : ℂ) {R ρ : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hρ : 0 < ρ) (hρR : ρ < R) :
    π * ρ ^ 2 * ‖f x‖ ^ 2 ≤ ∫ z in ball x ρ, ‖f z‖ ^ 2 := by
  set R' := (ρ + R) / 2 with hR'
  have hρR' : ρ < R' := by rw [hR']; linarith
  have hR'R : R' < R := by rw [hR']; linarith
  have hR'0 : 0 < R' := hρ.trans hρR'
  set g := f ∘ ballRetract x R' with hg
  have hcl : closedBall x R' ⊆ ball x R := closedBall_subset_ball hR'R
  have hgc : Continuous g :=
    (hf.continuousOn.mono hcl).comp_continuous (ballRetract_continuous x hR'0)
      (fun z => ballRetract_mem x hR'0 z)
  have hgf : ∀ z ∈ closedBall x R', g z = f z := fun z hz => by
    simp only [hg, Function.comp_apply, ballRetract_eq_self x hR'0 hz]
  have hgd : DifferentiableOn ℂ g (ball x R') := by
    refine (hf.mono (ball_subset_ball hR'R.le)).congr fun z hz => hgf z (ball_subset_closedBall hz)
  have h := norm_sq_le_ball_average g hgc x hgd hρ hρR'
  rw [hgf x (mem_closedBall_self hR'0.le)] at h
  refine h.trans_eq (setIntegral_congr_fun measurableSet_ball fun z hz => ?_)
  change ‖g z‖ ^ 2 = ‖f z‖ ^ 2
  rw [hgf z (ball_subset_closedBall (ball_subset_ball hρR'.le hz))]

/-- **Weighted local estimate** for a `Λ`-Lipschitz weight `Φ` on `B(x, ρ)`. -/
theorem weighted_sup_le_L2_general (f : ℂ → ℂ) (Φ : ℂ → ℝ) (x : ℂ) {R ρ Λ : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hρ : 0 < ρ) (hρR : ρ < R)
    (hΦc : ContinuousOn Φ (closedBall x ρ)) (hΛ : 0 ≤ Λ)
    (hL : ∀ z ∈ ball x ρ, |Φ z - Φ x| ≤ Λ * ‖z - x‖) :
    ‖f x‖ ^ 2 * exp (-Φ x) ≤
      (π * ρ ^ 2)⁻¹ * exp (Λ * ρ) * ∫ z in ball x ρ, ‖f z‖ ^ 2 * exp (-Φ z) := by
  have hmv := norm_sq_le_ball_average' f x hf hρ hρR
  have hweight : ∀ z ∈ ball x ρ, exp (-Φ x) ≤ exp (Λ * ρ) * exp (-Φ z) := by
    intro z hz
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h1 := hL z hz
    have h2 : ‖z - x‖ < ρ := by rw [← dist_eq_norm]; exact hz
    have h4 : Φ z - Φ x ≤ Λ * ‖z - x‖ := (le_abs_self _).trans h1
    have h5 : Λ * ‖z - x‖ ≤ Λ * ρ := mul_le_mul_of_nonneg_left h2.le hΛ
    linarith
  have hcl : closedBall x ρ ⊆ ball x R := closedBall_subset_ball hρR
  have hfc : ContinuousOn (fun z => ‖f z‖ ^ 2) (closedBall x ρ) :=
    ((hf.continuousOn.mono hcl).norm).pow 2
  have hint : ∀ {g : ℂ → ℝ}, ContinuousOn g (closedBall x ρ) → IntegrableOn g (ball x ρ) :=
    fun hg => (hg.integrableOn_compact (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  have hπρ : 0 < π * ρ ^ 2 := by positivity
  have hmono : ∫ z in ball x ρ, ‖f z‖ ^ 2 * exp (-Φ x) ≤
      ∫ z in ball x ρ, exp (Λ * ρ) * (‖f z‖ ^ 2 * exp (-Φ z)) := by
    refine setIntegral_mono_on (hint (hfc.mul continuousOn_const))
      (hint (continuousOn_const.mul (hfc.mul (hΦc.neg.rexp)))) measurableSet_ball fun z hz => ?_
    have := hweight z hz
    have h0 : 0 ≤ ‖f z‖ ^ 2 := by positivity
    nlinarith
  rw [integral_mul_const, integral_const_mul] at hmono
  have hexp : 0 < exp (-Φ x) := exp_pos _
  calc ‖f x‖ ^ 2 * exp (-Φ x)
      = (π * ρ ^ 2)⁻¹ * ((π * ρ ^ 2 * ‖f x‖ ^ 2) * exp (-Φ x)) := by field_simp
    _ ≤ (π * ρ ^ 2)⁻¹ * ((∫ z in ball x ρ, ‖f z‖ ^ 2) * exp (-Φ x)) := by gcongr
    _ ≤ (π * ρ ^ 2)⁻¹ * (exp (Λ * ρ) * ∫ z in ball x ρ, ‖f z‖ ^ 2 * exp (-Φ z)) := by gcongr
    _ = _ := by ring

/-- **Sections of `L^{⊗ n} ⊗ M`, radius `1/n`.** -/
theorem weighted_sup_le_L2_power (f : ℂ → ℂ) (φ ψ : ℂ → ℝ) (x : ℂ) {R Λ₁ Λ₂ : ℝ} (n : ℕ)
    (hn : 0 < n) (hf : DifferentiableOn ℂ f (ball x R)) (hR : (n : ℝ)⁻¹ < R)
    (hφc : ContinuousOn φ (closedBall x (n : ℝ)⁻¹)) (hψc : ContinuousOn ψ (closedBall x (n : ℝ)⁻¹))
    (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (hφ : ∀ z ∈ ball x (n : ℝ)⁻¹, |φ z - φ x| ≤ Λ₁ * ‖z - x‖)
    (hψ : ∀ z ∈ ball x (n : ℝ)⁻¹, |ψ z - ψ x| ≤ Λ₂ * ‖z - x‖) :
    ‖f x‖ ^ 2 * exp (-(n * φ x + ψ x)) ≤
      ((n : ℝ) ^ 2 / π) * exp (Λ₁ + Λ₂) *
        ∫ z in ball x (n : ℝ)⁻¹, ‖f z‖ ^ 2 * exp (-(n * φ z + ψ z)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  have hlip : ∀ z ∈ ball x (n : ℝ)⁻¹,
      |(n * φ z + ψ z) - (n * φ x + ψ x)| ≤ (n * Λ₁ + Λ₂) * ‖z - x‖ := by
    intro z hz
    have e : (n * φ z + ψ z) - (n * φ x + ψ x) = n * (φ z - φ x) + (ψ z - ψ x) := by ring
    rw [e]
    calc |n * (φ z - φ x) + (ψ z - ψ x)| ≤ |n * (φ z - φ x)| + |ψ z - ψ x| := abs_add_le _ _
      _ = n * |φ z - φ x| + |ψ z - ψ x| := by rw [abs_mul, abs_of_pos hnR]
      _ ≤ n * (Λ₁ * ‖z - x‖) + Λ₂ * ‖z - x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hφ z hz) hnR.le) (hψ z hz)
      _ = _ := by ring
  have h := weighted_sup_le_L2_general f (fun z => n * φ z + ψ z) x hf hρ hR
    ((continuousOn_const.mul hφc).add hψc) (by positivity) hlip
  have hcoef : (π * ((n : ℝ)⁻¹) ^ 2)⁻¹ = (n : ℝ) ^ 2 / π := by field_simp
  have hexp : exp ((n * Λ₁ + Λ₂) * (n : ℝ)⁻¹) ≤ exp (Λ₁ + Λ₂) := by
    apply exp_le_exp.mpr
    have : (n * Λ₁ + Λ₂) * (n : ℝ)⁻¹ = Λ₁ + Λ₂ * (n : ℝ)⁻¹ := by field_simp
    rw [this]
    have : Λ₂ * (n : ℝ)⁻¹ ≤ Λ₂ := by
      calc Λ₂ * (n : ℝ)⁻¹ ≤ Λ₂ * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hn1) hΛ₂
        _ = Λ₂ := mul_one _
    linarith
  rw [hcoef] at h
  have hI : 0 ≤ ∫ z in ball x (n : ℝ)⁻¹, ‖f z‖ ^ 2 * exp (-(n * φ z + ψ z)) :=
    setIntegral_nonneg measurableSet_ball fun z _ => by positivity
  refine h.trans ?_
  have hc : 0 ≤ (n : ℝ) ^ 2 / π := by positivity
  gcongr

/-- **The global sup-norm vs `L²` estimate on a finite atlas.** See the
module docstring for the meaning of the hypotheses; `hcomp` is the
comparison of chart integrals with the global integral. -/
theorem sup_le_L2_atlas {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*}
    (K : ι → Set X) (hcover : ∀ x, ∃ i, x ∈ K i) (chart : ι → X → ℂ)
    (n : ℕ) (hn : 0 < n) (r₀ : ℝ) (hr₀ : (n : ℝ)⁻¹ < r₀)
    (f : ι → ℂ → ℂ) (φ ψ : ι → ℂ → ℝ) (Λ₁ Λ₂ CA : ℝ) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (N : X → ℝ)
    (hN : ∀ i, ∀ x ∈ K i, N x = ‖f i (chart i x)‖ ^ 2 *
      exp (-(n * φ i (chart i x) + ψ i (chart i x))))
    (hhol : ∀ i, ∀ x ∈ K i, DifferentiableOn ℂ (f i) (ball (chart i x) r₀))
    (hφc : ∀ i, ∀ x ∈ K i, ContinuousOn (φ i) (closedBall (chart i x) r₀))
    (hψc : ∀ i, ∀ x ∈ K i, ContinuousOn (ψ i) (closedBall (chart i x) r₀))
    (hφ : ∀ i, ∀ x ∈ K i, ∀ z ∈ ball (chart i x) r₀,
      |φ i z - φ i (chart i x)| ≤ Λ₁ * ‖z - chart i x‖)
    (hψ : ∀ i, ∀ x ∈ K i, ∀ z ∈ ball (chart i x) r₀,
      |ψ i z - ψ i (chart i x)| ≤ Λ₂ * ‖z - chart i x‖)
    (hcomp : ∀ i, ∀ x ∈ K i, ∫ z in ball (chart i x) (n : ℝ)⁻¹,
      ‖f i z‖ ^ 2 * exp (-(n * φ i z + ψ i z)) ≤ CA * ∫ y, N y ∂μ) :
    ∀ x, N x ≤ (n : ℝ) ^ 2 * (exp (Λ₁ + Λ₂) / π * CA) * ∫ y, N y ∂μ := by
  intro x
  obtain ⟨i, hi⟩ := hcover x
  have hsub : ball (chart i x) (n : ℝ)⁻¹ ⊆ ball (chart i x) r₀ := ball_subset_ball hr₀.le
  have hloc := weighted_sup_le_L2_power (f i) (φ i) (ψ i) (chart i x) n hn (hhol i x hi) hr₀
    ((hφc i x hi).mono (closedBall_subset_closedBall hr₀.le))
    ((hψc i x hi).mono (closedBall_subset_closedBall hr₀.le)) hΛ₁ hΛ₂
    (fun z hz => hφ i x hi z (hsub hz)) (fun z hz => hψ i x hi z (hsub hz))
  rw [hN i x hi]
  have hc : 0 ≤ ((n : ℝ) ^ 2 / π) * exp (Λ₁ + Λ₂) := by positivity
  calc _ ≤ ((n : ℝ) ^ 2 / π) * exp (Λ₁ + Λ₂) *
        ∫ z in ball (chart i x) (n : ℝ)⁻¹, ‖f i z‖ ^ 2 * exp (-(n * φ i z + ψ i z)) := hloc
    _ ≤ ((n : ℝ) ^ 2 / π) * exp (Λ₁ + Λ₂) * (CA * ∫ y, N y ∂μ) :=
        mul_le_mul_of_nonneg_left (hcomp i x hi) hc
    _ = _ := by ring

end ArithCoh.Zhang
