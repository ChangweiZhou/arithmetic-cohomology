module

public import RequestProject.Jorgenson.Surface.PaperJ
public import RequestProject.Jorgenson.Degeneration.FayActualOneNodePeriods
public import RequestProject.Theta.Core.Theta

/-!
# θ with characteristics along a one-node degeneration

For `P : OneNodePeriods ι` (Ω_t on `ι ⊕ Unit`, top block → Ω₀, cross entries → a, corner
`Ω_t(∗,∗) - log τ_t/(2πi) → c`, so `Im Ω_t(∗,∗) → +∞`) and real characteristics
`α β : ι ⊕ Unit → ℝ`:

* `OneNodePeriods.thetaChar_tendsto`: if the node A-component `α (.inr ())` is `0`, then
  `θ[α,β](0,Ω_t) → θ[α∘inl, β∘inl](0,Ω₀)`. The node B-component `β (.inr ())` is arbitrary: it
  only multiplies the `n_{g+1} ≠ 0` terms by a phase, and those terms die.
* `OneNodePeriods.thetaChar_tendsto_zero`: if `k + α (.inr ()) ≠ 0` for every `k : ℤ` (e.g. the
  node A-component is `½`), then *every* term has nonzero node coordinate and `θ[α,β](0,Ω_t) → 0`.
* `OneNodePeriods.theorem_2_4_char`: the log-corrected θ-norm limit (Thm 2.4 shape) for
  `thetaCharNormSq`, under node A-component `0`.

Half-integral versions (`ArithCoh.Theta.HalfChar`, the convention of `IsSpinCharacteristic`:
`ε.1` = A-cycle values = the shift `α = ε.1/2` inside the quadratic form, `ε.2` = B-cycle values
= `β = ε.2/2` in the phase):

* `OneNodePeriods.halfChar_theta_tendsto` (`ε.1 (.inr ()) = 0`) and
  `OneNodePeriods.halfChar_theta_tendsto_zero` (`ε.1 (.inr ()) ≠ 0`, i.e. `= 1`: the
  Ramond-along-the-vanishing-cycle case, θ → 0);
* `OneNodePeriods.eventually_halfChar_theta_ne_zero`: uniformly over the (finitely many) `ε` with
  node A-component `0` and restriction `ε₀`, eventually `θ[ε](0,Ω_t) ≠ 0` once `θ[ε₀](0,Ω₀) ≠ 0`;
* `actual_thetaChar_norm_limit`, `actual_halfChar_theta_tendsto`: on Codex's actual plumbing
  period matrices `N.bPeriodMatrix`.
-/

@[expose] public noncomputable section

open Complex Filter Topology Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|θ[α,β]-term| = exp(-π (n+α)ᵀ Im Ω (n+α))` for real `α, β`. -/
theorem norm_thetaCharTerm (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) (n : ι → ℤ) :
    ‖thetaCharTerm Ω α β n‖ = Real.exp (-π * quad (imMat Ω) (fun i => (n i : ℝ) + α i)) := by
  have hx : ∀ i, ((n i : ℂ) + (α i : ℂ)) = ((((n i : ℝ) + α i) : ℝ) : ℂ) := by
    intro i; push_cast; ring
  rw [thetaCharTerm, Complex.norm_exp]
  congr 1
  simp only [hx]
  set x : ι → ℝ := fun i => (n i : ℝ) + α i
  have hL : (∑ i, ((x i : ℝ) : ℂ) * (β i : ℂ)) = ((∑ i, x i * β i : ℝ) : ℂ) := by push_cast; rfl
  rw [hL, add_re]
  have h2 : (2 * π * I * ((∑ i, x i * β i : ℝ) : ℂ)).re = 0 := by
    simp [mul_re, mul_im]
  rw [h2, add_zero]
  have : (π * I * ∑ i, ∑ j, ((x i : ℝ) : ℂ) * Ω i j * ((x j : ℝ) : ℂ)).re =
      -π * (∑ i, ∑ j, ((x i : ℝ) : ℂ) * Ω i j * ((x j : ℝ) : ℂ)).im := by
    rw [mul_assoc, re_ofReal_mul, I_mul_re]; ring
  rw [this, quad]
  congr 1
  simp only [im_sum, imMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_im, mul_re]

/-- Shifted Gaussian summability on `ℤ^ι`. -/
theorem summable_gauss_shift {c : ℝ} (hc : 0 < c) (α : ι → ℝ) :
    Summable fun n : ι → ℤ => Real.exp (-c * ∑ i, ((n i : ℝ) + α i) ^ 2) := by
  refine ((summable_gauss (ι := ι) (c := c / 2) (by positivity)).mul_left
    (Real.exp (c * ∑ i, α i ^ 2))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have : ∀ i, ((n i : ℤ) : ℝ) ^ 2 / 2 - α i ^ 2 ≤ ((n i : ℝ) + α i) ^ 2 := fun i => by
    nlinarith [sq_nonneg ((n i : ℝ) + 2 * α i)]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hs
  nlinarith

/-- The real θ[α,β]-series converges absolutely when `Im Ω` dominates a Gaussian. -/
theorem summable_thetaCharTerm_of_bound (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ quad (imMat Ω) x) :
    Summable fun n => ‖thetaCharTerm Ω α β n‖ := by
  refine (summable_gauss_shift (ι := ι) (c := π * c) (by positivity) α).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_thetaCharTerm, Real.exp_le_exp]
  have := h fun i => (n i : ℝ) + α i
  nlinarith [Real.pi_pos]

/-- The real θ[α,β]-constant as the theta package's `thetaChar α β Ω 0`. -/
theorem thetaChar_zero_eq_riemannThetaChar (α β : ι → ℝ) (Ω : Matrix ι ι ℂ) :
    ArithCoh.Theta.thetaChar α β Ω 0 = riemannThetaChar Ω α β := by
  unfold ArithCoh.Theta.thetaChar riemannThetaChar
  refine tsum_congr fun n => ?_
  simp [thetaCharTerm, ArithCoh.Theta.thetaQuad, ArithCoh.Theta.thetaPair,
    ArithCoh.Theta.intVec, ArithCoh.Theta.realVec]

/-- A half-integral characteristic's theta constant as `riemannThetaChar`. -/
theorem halfChar_theta_eq_riemannThetaChar (ε : ArithCoh.Theta.HalfChar ι) (Ω : Matrix ι ι ℂ) :
    ε.theta Ω 0 = riemannThetaChar Ω (fun i => ((ε.1 i).val : ℝ) / 2)
      (fun i => ((ε.2 i).val : ℝ) / 2) :=
  thetaChar_zero_eq_riemannThetaChar _ _ _

/-- Restriction of a characteristic on `ι ⊕ Unit` to `ι` (forget the node coordinate). -/
def restrictChar (ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit)) : ArithCoh.Theta.HalfChar ι :=
  (fun i => ε.1 (.inl i), fun i => ε.2 (.inl i))

namespace OneNodePeriods

variable {P : OneNodePeriods ι}

/-- Along the degeneration, `x ↦ xᵀ Im Ω_t x → +∞` for any real `x` with nonzero node
coordinate. -/
theorem quad_tendsto_atTop (P : OneNodePeriods ι) (x : ι ⊕ Unit → ℝ) (hx : x (.inr ()) ≠ 0) :
    Tendsto (fun t => quad (P.Y t) x) P.F atTop := by
  have hm : 0 < x (.inr ()) ^ 2 := by positivity
  have hc : Tendsto (fun t => quad (top (P.Y t)) (fun i => x (.inl i)) +
      (∑ i, x (.inl i) * cross (P.Y t) i) * x (.inr ())) P.F
      (𝓝 (quad (imMat P.Ω0) (fun i => x (.inl i)) +
        (∑ i, x (.inl i) * ((P.a i).im + (P.a i).im)) * x (.inr ()))) := by
    refine Tendsto.add ?_ ((tendsto_finset_sum _ fun i _ =>
      tendsto_const_nhds.mul (P.cross_im i)).mul tendsto_const_nhds)
    unfold quad
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (tendsto_const_nhds.mul (P.top_im i j)).mul tendsto_const_nhds
  have hd : Tendsto (fun t => corner (P.Y t) * x (.inr ()) ^ 2) P.F atTop :=
    P.corner_im.atTop_mul_const hm
  refine (hc.add_atTop hd).congr fun t => ?_
  rw [quad_split]

/-- A θ[α,β]-term with nonzero shifted node coordinate tends to `0`. -/
theorem thetaCharTerm_tendsto_zero (P : OneNodePeriods ι) (α β : ι ⊕ Unit → ℝ)
    (n : ι ⊕ Unit → ℤ) (hn : (n (.inr ()) : ℝ) + α (.inr ()) ≠ 0) :
    Tendsto (fun t => thetaCharTerm (P.Ω t) α β n) P.F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_thetaCharTerm]
  have hq := P.quad_tendsto_atTop (fun k => (n k : ℝ) + α k) hn
  have := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (hq.const_mul_atTop Real.pi_pos)))
  refine this.congr fun t => ?_
  simp only [Function.comp_apply, Y, neg_mul]

/-- Dominated convergence for the θ[α,β]-series along the degeneration. -/
theorem thetaChar_tendsto_of_terms {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad (imMat P.Ω0) x) (α β : ι ⊕ Unit → ℝ)
    (g : (ι ⊕ Unit → ℤ) → ℂ)
    (hg : ∀ n, Tendsto (fun t => thetaCharTerm (P.Ω t) α β n) P.F (𝓝 (g n))) :
    Tendsto (fun t => riemannThetaChar (P.Ω t) α β) P.F (𝓝 (∑' n, g n)) := by
  have hev := eventually_uniform_lower P.Y (imMat P.Ω0) hlam hY0 P.top_im _ P.cross_im P.corner_im
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => Real.exp (-(π * (lam / 4)) * ∑ k, ((n k : ℤ) + α k) ^ 2))
    (summable_gauss_shift (by positivity) α) hg ?_
  filter_upwards [hev] with t ht n
  rw [norm_thetaCharTerm, Real.exp_le_exp]
  have := ht fun k => (n k : ℝ) + α k
  have hp := Real.pi_pos
  change -π * quad (P.Y t) _ ≤ _
  nlinarith

/-- **θ with characteristic, node A-component `0`**: `θ[α,β](0,Ω_t) → θ[α∘inl,β∘inl](0,Ω₀)`
for every real `β`, in particular for either value of the node B-component. -/
theorem thetaChar_tendsto {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad (imMat P.Ω0) x) (α β : ι ⊕ Unit → ℝ)
    (hα : α (.inr ()) = 0) :
    Tendsto (fun t => riemannThetaChar (P.Ω t) α β) P.F
      (𝓝 (riemannThetaChar P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i)))) := by
  let g : (ι ⊕ Unit → ℤ) → ℂ := fun n =>
    if n (.inr ()) = 0 then
      thetaCharTerm P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i)) (fun i => n (.inl i))
    else 0
  have hg : ∑' n, g n = riemannThetaChar P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i)) := by
    let j : (ι → ℤ) → (ι ⊕ Unit → ℤ) := fun n' => Sum.elim n' (fun _ => 0)
    have hj : Function.Injective j := fun a b h => by
      funext i; simpa [j] using congrFun h (.inl i)
    have hsupp : Function.support g ⊆ Set.range j := by
      intro n hn
      by_cases h0 : n (.inr ()) = 0
      · refine ⟨fun i => n (.inl i), funext fun k => ?_⟩
        rcases k with k | ⟨⟩
        · rfl
        · simp [j, h0]
      · exact absurd (by simp [g, h0]) hn
    rw [← hj.tsum_eq hsupp]
    refine tsum_congr fun n' => ?_
    simp [g, j]
  rw [← hg]
  refine thetaChar_tendsto_of_terms hlam hY0 α β g fun n => ?_
  by_cases h0 : n (.inr ()) = 0
  · simp only [g, h0, if_true]
    have : (fun t => thetaCharTerm (P.Ω t) α β n) = fun t =>
        thetaCharTerm (fun i j => P.Ω t (.inl i) (.inl j)) (fun i => α (.inl i))
          (fun i => β (.inl i)) (fun i => n (.inl i)) := by
      funext t
      simp [thetaCharTerm, Fintype.sum_sum_type, h0, hα]
    rw [this]
    unfold thetaCharTerm
    refine ((Tendsto.const_mul _ (tendsto_finset_sum _ fun i _ =>
      tendsto_finset_sum _ fun j _ => ?_)).add tendsto_const_nhds).cexp
    exact ((tendsto_const_nhds.mul (P.topLim i j)).mul tendsto_const_nhds)
  · simp only [g, h0, if_false]
    refine P.thetaCharTerm_tendsto_zero α β n ?_
    rw [hα, add_zero]
    exact_mod_cast h0

/-- **Node A-component not in `ℤ` (e.g. `½`)**: every term has nonzero shifted node coordinate,
so `θ[α,β](0,Ω_t) → 0`. -/
theorem thetaChar_tendsto_zero {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad (imMat P.Ω0) x) (α β : ι ⊕ Unit → ℝ)
    (hα : ∀ k : ℤ, (k : ℝ) + α (.inr ()) ≠ 0) :
    Tendsto (fun t => riemannThetaChar (P.Ω t) α β) P.F (𝓝 0) := by
  have h := thetaChar_tendsto_of_terms hlam hY0 α β (fun _ => 0)
    fun n => P.thetaCharTerm_tendsto_zero α β n (hα _)
  simpa using h

theorem half_add_int_ne_zero (k : ℤ) : (k : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h3 : (2 * k : ℤ) = -1 := by exact_mod_cast h2
  omega

theorem zmod2_eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

/-- **Half-integral version, node A-component `0`**: for `ε : HalfChar (ι ⊕ Unit)` with
`ε.1 (.inr ()) = 0` (and `ε.2 (.inr ())` arbitrary), `θ[ε](0,Ω_t) → θ[restrictChar ε](0,Ω₀)`. -/
theorem halfChar_theta_tendsto {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad (imMat P.Ω0) x)
    (ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit)) (hε : ε.1 (.inr ()) = 0) :
    Tendsto (fun t => ε.theta (P.Ω t) 0) P.F (𝓝 ((restrictChar ε).theta P.Ω0 0)) := by
  simp only [halfChar_theta_eq_riemannThetaChar]
  exact thetaChar_tendsto hlam hY0 _ _ (by simp [hε])

/-- **Half-integral version, node A-component `½`** (`ε.1 (.inr ()) ≠ 0`): `θ[ε](0,Ω_t) → 0`.
This is the case that must be excluded: no characteristic of this shape can have
`θ[ε](0,Ω_t)` bounded away from `0`. -/
theorem halfChar_theta_tendsto_zero {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad (imMat P.Ω0) x)
    (ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit)) (hε : ε.1 (.inr ()) ≠ 0) :
    Tendsto (fun t => ε.theta (P.Ω t) 0) P.F (𝓝 0) := by
  simp only [halfChar_theta_eq_riemannThetaChar]
  refine thetaChar_tendsto_zero hlam hY0 _ _ fun k => ?_
  have h1 : (((ε.1 (.inr ())).val : ℕ) : ℝ) / 2 = 1 / 2 := by
    rw [zmod2_eq_one_of_ne_zero _ hε]
    have : (1 : ZMod 2).val = 1 := rfl
    rw [this]; norm_num
  show (k : ℝ) + (((ε.1 (.inr ())).val : ℕ) : ℝ) / 2 ≠ 0
  rw [h1]
  exact half_add_int_ne_zero k

/-- **Uniformly over the node B-component**: if `θ[ε₀](0,Ω₀) ≠ 0` (and `Im Ω₀ > 0`), then
eventually `θ[ε](0,Ω_t) ≠ 0` for *all* `ε` with node A-component `0` restricting to `ε₀`. -/
theorem eventually_halfChar_theta_ne_zero
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < quad (imMat P.Ω0) x)
    (ε₀ : ArithCoh.Theta.HalfChar ι) (hθ : ε₀.theta P.Ω0 0 ≠ 0) :
    ∀ᶠ t in P.F, ∀ ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit), ε.1 (.inr ()) = 0 →
      restrictChar ε = ε₀ → ε.theta (P.Ω t) 0 ≠ 0 := by
  obtain ⟨lam, hlam, hY0⟩ := exists_uniform_of_pos _ hpos
  rw [eventually_all]
  intro ε
  by_cases h : ε.1 (.inr ()) = 0 ∧ restrictChar ε = ε₀
  · have := (halfChar_theta_tendsto hlam hY0 ε h.1).eventually_ne (h.2 ▸ hθ)
    filter_upwards [this] with t ht _ _ using ht
  · exact Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ h

/-- **Theorem 2.4 with characteristic** (node A-component `0`, any real `β`):
`-log‖θ[α,β]‖²(0,Ω_t) = ½ log(2π/(-log|τ|²)) + ½ log 2 - log‖θ[α₀,β₀]‖²(0,Ω₀) + o(1)`. -/
theorem theorem_2_4_char (hY0pos : ∀ x, x ≠ 0 → 0 < quad (imMat P.Ω0) x)
    (α β : ι ⊕ Unit → ℝ) (hα : α (.inr ()) = 0)
    (h0 : 0 < thetaCharNormSq P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i))) :
    Tendsto (fun t => -Real.log (thetaCharNormSq (P.Ω t) α β) -
      (Real.log (2 * π / -Real.log (‖P.τ t‖ ^ 2)) / 2 + Real.log 2 / 2 -
        Real.log (thetaCharNormSq P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i))))) P.F
      (𝓝 0) := by
  obtain ⟨lam, hlam, hY0⟩ := exists_uniform_of_pos _ hY0pos
  set θ0 := riemannThetaChar P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i)) with hθ0def
  have hsq : 0 < Real.sqrt (imMat P.Ω0).det := by
    by_contra h
    have : Real.sqrt (imMat P.Ω0).det = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
    simp [thetaCharNormSq, this] at h0
  have hd0 : 0 < (imMat P.Ω0).det := Real.sqrt_pos.mp hsq
  have hθ0 : 0 < ‖θ0‖ := by
    by_contra h
    have : ‖θ0‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    simp [thetaCharNormSq, ← hθ0def, this] at h0
  have hθ := (continuous_norm.tendsto _).comp (thetaChar_tendsto hlam hY0 α β hα)
  have hA := (Real.continuousAt_log hd0.ne').tendsto.comp det_ratio_tendsto
  have hB := (Real.continuousAt_log hθ0.ne').tendsto.comp hθ
  have hC := log_D_sub_log_L (P := P)
  have hlim := ((hA.sub_const (Real.log (imMat P.Ω0).det)).const_mul (-(1 / 2) : ℝ)).sub
    (hC.const_mul (1 / 2 : ℝ)) |>.sub
    ((hB.sub_const (Real.log ‖θ0‖)).const_mul 2)
  simp only [sub_self, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [P.D_tendsto.eventually_gt_atTop 0, P.L_tendsto.eventually_gt_atTop 0,
    det_ratio_tendsto.eventually (lt_mem_nhds hd0), hθ.eventually (lt_mem_nhds hθ0)]
    with t hD hL hr hn
  simp only [Function.comp_apply] at hr hn ⊢
  have hdet : (P.Y t).det = (P.Y t).det / P.D t * P.D t := by field_simp
  have hτ : -Real.log (‖P.τ t‖ ^ 2) = 2 * (2 * π) * P.L t := by
    rw [Real.log_pow]; simp only [L]; field_simp; ring
  have hx : 2 * π / (2 * (2 * π) * P.L t) = (2 * P.L t)⁻¹ := by field_simp
  have hlogt : Real.log (thetaCharNormSq (P.Ω t) α β) =
      (Real.log ((P.Y t).det / P.D t) + Real.log (P.D t)) / 2 +
        2 * Real.log ‖riemannThetaChar (P.Ω t) α β‖ := by
    unfold thetaCharNormSq
    rw [show imMat (P.Ω t) = P.Y t from rfl]
    conv_lhs => rw [hdet]
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity), Real.log_sqrt
      (by positivity), Real.log_mul hr.ne' hD.ne', Real.log_pow]
    push_cast; ring
  have hlog0 : Real.log (thetaCharNormSq P.Ω0 (fun i => α (.inl i)) (fun i => β (.inl i))) =
      Real.log (imMat P.Ω0).det / 2 + 2 * Real.log ‖θ0‖ := by
    unfold thetaCharNormSq
    rw [← hθ0def, Real.log_mul hsq.ne' (by positivity), Real.log_sqrt hd0.le, Real.log_pow]
    push_cast; ring
  rw [hlogt, hlog0, hτ, hx, Real.log_inv, Real.log_mul two_ne_zero hL.ne',
    Real.log_div hD.ne' hL.ne']
  ring

end OneNodePeriods

end ArithCoh.Jorgenson.Theta

/-! ### On Codex's actual plumbing period matrices -/

namespace ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal
open ArithCoh.Jorgenson

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
variable (P : FixedBPeriodData N r hr hr1)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

/-- **Thm 2.4 with characteristic on the actual fibres** (`actual_theta_norm_limit` for
`thetaCharNormSq`): fibre characteristic `[α, β]` with node A-component `α (.inr ()) = 0`, base
characteristic its restriction; the node B-component `β (.inr ())` is arbitrary. -/
theorem actual_thetaChar_norm_limit
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < Theta.quad (Theta.imMat P.oldPeriodMatrix) x)
    (α β : ι ⊕ Unit → ℝ) (hα : α (.inr ()) = 0)
    (htheta : 0 < Theta.thetaCharNormSq P.oldPeriodMatrix (fun i => α (.inl i))
      (fun i => β (.inl i))) :
    Tendsto (fun n => -Real.log (Theta.thetaCharNormSq
        (N.bPeriodMatrix P hcharts hfirst hsecond n) α β) -
      (Real.log (2 * Real.pi / -Real.log (‖(N.parameter n).value‖ ^ 2)) / 2 + Real.log 2 / 2 -
        Real.log (Theta.thetaCharNormSq P.oldPeriodMatrix (fun i => α (.inl i))
          (fun i => β (.inl i))))) atTop (𝓝 0) :=
  (N.oneNodePeriods P hcharts hfirst hsecond).theorem_2_4_char hpos α β hα htheta

/-- **θ[ε] on the actual fibres**, node A-component `0`. -/
theorem actual_halfChar_theta_tendsto
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < Theta.quad (Theta.imMat P.oldPeriodMatrix) x)
    (ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit)) (hε : ε.1 (.inr ()) = 0) :
    Tendsto (fun n => ε.theta (N.bPeriodMatrix P hcharts hfirst hsecond n) 0) atTop
      (𝓝 ((Theta.restrictChar ε).theta P.oldPeriodMatrix 0)) := by
  obtain ⟨lam, hlam, hY0⟩ := Theta.exists_uniform_of_pos _ hpos
  exact Theta.OneNodePeriods.halfChar_theta_tendsto (P := N.oneNodePeriods P hcharts hfirst hsecond)
    hlam hY0 ε hε

/-- **θ[ε] on the actual fibres**, node A-component `½`: `→ 0`. -/
theorem actual_halfChar_theta_tendsto_zero
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < Theta.quad (Theta.imMat P.oldPeriodMatrix) x)
    (ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit)) (hε : ε.1 (.inr ()) ≠ 0) :
    Tendsto (fun n => ε.theta (N.bPeriodMatrix P hcharts hfirst hsecond n) 0) atTop (𝓝 0) := by
  obtain ⟨lam, hlam, hY0⟩ := Theta.exists_uniform_of_pos _ hpos
  exact Theta.OneNodePeriods.halfChar_theta_tendsto_zero
    (P := N.oneNodePeriods P hcharts hfirst hsecond) hlam hY0 ε hε

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
