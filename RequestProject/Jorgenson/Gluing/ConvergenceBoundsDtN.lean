module

public import RequestProject.Jorgenson.Gluing.ConvergenceTrace
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtCriteria
public import RequestProject.Jorgenson.Gluing.CollarDtNGluing
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# T6 estimates, part 1: uniform `K` and `M` for a closed form with a spectral gap

For a closed form `F` (`c ‖u‖² ≤ q(u,u) + ‖ι u‖²`) with a **spectral gap**
`δ ‖ι u‖² ≤ q(u,u)` (`δ > 0`; the form-level meaning of `h⁰ = 0` for an operator with compact
resolvent: `δ = λ₁ > 0`):

* `ClosedForm.inner_R_mono`: `⟪R(s) φ, φ⟫ ≤ ⟪R(t) φ, φ⟫` for `0 < s ≤ t` (Dirichlet principle);
* `ClosedForm.inner_R_lower_of_gap`: `c δ / ((1 + δ)(‖γ‖² + 1)) ‖φ‖² ≤ ⟪R(λ) φ, φ⟫` for every
  `λ > 0`, and **`ClosedForm.norm_dtnInv_le_of_gap`**:
  `‖R(λ)⁻¹‖ ≤ (1 + δ)(‖γ‖² + 1) / (c δ)` **uniformly in `λ > 0`**
  (without the gap only `‖R(λ)⁻¹‖ ≤ (‖γ‖² + 1) / (min 1 λ · c)`,
  `ClosedForm.norm_dtnInv_le_of_closed`, which degenerates like `λ⁻¹` as `λ → 0`);
* `ClosedForm.norm_dirichletResolvent_le_of_gap`: `‖G_D(λ)‖ ≤ (λ + δ)⁻¹`;
* `ClosedForm.norm_P_apply_le_of_gap`: `‖P(t) φ‖ ≤ (1 + |s − t| / (t + δ)) ‖P(s) φ‖`
  (from `P(t) − P(s) = (s − t) G_D(t) P(s)`), hence
  `ClosedForm.hsNorm_P_le_of_gap`: `‖P(t)‖_HS ≤ (2 + s/δ) ‖P(s)‖_HS` for all `t > 0`;
* `ClosedForm.traceNorm_deriv_R_le`: `‖R′(λ)‖₁ ≤ ‖P(λ)‖_HS²` (`R′ = P*P`), and
  **`ClosedForm.traceNorm_deriv_R_le_of_gap`**: `‖R′(λ)‖₁ ≤ (2 + s/δ)² ‖P(s)‖_HS²`
  **uniformly in `λ > 0`** (`s > 0` any fixed reference point, e.g. `s = 1`).

So under a gap, `K` and `M` of `PairComparison` can be taken constant in `λ`; they are uniform in
`m` as soon as `c`, `δ`, `‖γ‖` and `‖P(1)‖_HS` are.

* `ClosedForm.deriv_R_sub_conjL_eq`: **the `b`-reduction**: if eventually near `λ`,
  `R_f(μ) − N_f(μ) = U (R_c(μ) − N_c(μ)) U⁻¹` (the outside pieces agree under the `X°` isometry)
  and `N_f`, `N_c` are differentiable at `λ`, then
  `R′_f(λ) − U R′_c(λ) U⁻¹ = N_f′(λ) − U N_c′(λ) U⁻¹`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Krein

open ArithCoh.Jorgenson.Gluing.Convergence

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Inverse bound from a lower bound -/

/-- `c ‖φ‖² ≤ ⟪R φ, φ⟫` gives `‖R⁻¹‖ ≤ c⁻¹`. -/
theorem FormData.norm_dtnInv_le_of_lower (S : FormData V B H) {c : ℝ} (hc : 0 < c)
    (h : ∀ φ, c * ‖φ‖ ^ 2 ≤ ⟪S.dtn φ, φ⟫_ℝ) : ‖S.dtnInv‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun g => ?_
  set x := S.dtnInv g
  have h1 := h x
  rw [S.dtn_dtnInv g] at h1
  have h2 : ⟪g, x⟫_ℝ ≤ ‖g‖ * ‖x‖ := real_inner_le_norm _ _
  have key : c * ‖x‖ ≤ ‖g‖ := by
    rcases (norm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have : c * ‖x‖ * ‖x‖ ≤ ‖g‖ * ‖x‖ := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by field_simp
    _ ≤ c⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hc.le)

namespace ClosedForm

variable (F : ClosedForm V B H)

/-! ### Monotonicity and lower bounds -/

/-- **Monotonicity of the DtN form in `λ`** (Dirichlet principle). -/
theorem inner_R_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (φ : B) :
    ⟪F.R s φ, φ⟫_ℝ ≤ ⟪F.R t φ, φ⟫_ℝ := by
  have ht : 0 < t := hs.trans_le hst
  have h1 : ⟪F.R s φ, φ⟫_ℝ ≤ F.qt s (F.E t φ) (F.E t φ) := by
    rw [F.R_of_pos hs]
    exact CollarDtN.inner_dtn_le (F.toFormData s hs) φ (F.γ_E ht φ)
  rw [F.inner_R ht]
  refine h1.trans ?_
  rw [F.qt_apply, F.qt_apply, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖F.ι (F.E t φ)‖]

/-- `‖φ‖² ≤ (‖γ‖² + 1) ‖E φ‖²`. -/
theorem norm_sq_le_E {t : ℝ} (ht : 0 < t) (φ : B) :
    ‖φ‖ ^ 2 ≤ (‖F.γ‖ ^ 2 + 1) * ‖F.E t φ‖ ^ 2 := by
  have h1 : ‖φ‖ ≤ ‖F.γ‖ * ‖F.E t φ‖ := by
    have := F.γ.le_opNorm (F.E t φ)
    rwa [F.γ_E ht] at this
  have := pow_le_pow_left₀ (norm_nonneg φ) h1 2
  nlinarith [sq_nonneg ‖F.E t φ‖]

/-- A form-coercivity constant `κ` (`κ ‖u‖² ≤ q_λ(u,u)`) gives
`κ / (‖γ‖² + 1) ‖φ‖² ≤ ⟪R(λ) φ, φ⟫`. -/
theorem inner_R_lower_of_coercive {t κ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ)
    (h : ∀ u, κ * ‖u‖ ^ 2 ≤ F.qt t u u) (φ : B) :
    κ / (‖F.γ‖ ^ 2 + 1) * ‖φ‖ ^ 2 ≤ ⟪F.R t φ, φ⟫_ℝ := by
  rw [F.inner_R ht]
  have hpos : 0 < ‖F.γ‖ ^ 2 + 1 := by positivity
  calc κ / (‖F.γ‖ ^ 2 + 1) * ‖φ‖ ^ 2
      ≤ κ / (‖F.γ‖ ^ 2 + 1) * ((‖F.γ‖ ^ 2 + 1) * ‖F.E t φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (F.norm_sq_le_E ht φ) (by positivity)
    _ = κ * ‖F.E t φ‖ ^ 2 := by field_simp
    _ ≤ _ := h _

/-- **The gap gives coercivity of `q` itself**: `c δ / (1 + δ) ‖u‖² ≤ q(u,u) ≤ q_λ(u,u)`. -/
theorem qt_lower_of_gap {c δ : ℝ} (hδ : 0 < δ)
    (hcl : ∀ u, c * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2) (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u)
    {t : ℝ} (ht : 0 ≤ t) (u : V) : c * δ / (1 + δ) * ‖u‖ ^ 2 ≤ F.qt t u u := by
  rw [F.qt_apply, real_inner_self_eq_norm_sq]
  have h1 := hcl u
  have h2 := hgap u
  have h3 : 0 ≤ t * ‖F.ι u‖ ^ 2 := by positivity
  have hpos : 0 < 1 + δ := by linarith
  have key : c * δ * ‖u‖ ^ 2 ≤ (1 + δ) * F.q u u := by nlinarith
  calc c * δ / (1 + δ) * ‖u‖ ^ 2 = (c * δ * ‖u‖ ^ 2) / (1 + δ) := by ring
    _ ≤ ((1 + δ) * F.q u u) / (1 + δ) := div_le_div_of_nonneg_right key hpos.le
    _ = F.q u u := by field_simp
    _ ≤ _ := by linarith

/-- **Uniform DtN lower bound under a spectral gap.** -/
theorem inner_R_lower_of_gap {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hcl : ∀ u, c * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2) (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u)
    {t : ℝ} (ht : 0 < t) (φ : B) :
    c * δ / ((1 + δ) * (‖F.γ‖ ^ 2 + 1)) * ‖φ‖ ^ 2 ≤ ⟪F.R t φ, φ⟫_ℝ := by
  have h := F.inner_R_lower_of_coercive ht (by positivity)
    (F.qt_lower_of_gap hδ hcl hgap ht.le) φ
  rwa [div_div] at h

/-- **Uniform invertibility `‖R(λ)⁻¹‖ ≤ K` under a spectral gap**, `K = (1+δ)(‖γ‖²+1)/(cδ)`,
for every `λ > 0`. -/
theorem norm_dtnInv_le_of_gap {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hcl : ∀ u, c * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2) (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u)
    {t : ℝ} (ht : 0 < t) :
    ‖(F.toFormData t ht).dtnInv‖ ≤ (1 + δ) * (‖F.γ‖ ^ 2 + 1) / (c * δ) := by
  have hK : 0 < c * δ / ((1 + δ) * (‖F.γ‖ ^ 2 + 1)) := by positivity
  have h := (F.toFormData t ht).norm_dtnInv_le_of_lower hK fun φ => by
    have := F.inner_R_lower_of_gap hc hδ hcl hgap ht φ
    rwa [F.R_of_pos ht] at this
  rwa [inv_div] at h

/-- Without a gap: `‖R(λ)⁻¹‖ ≤ (‖γ‖² + 1) / (min 1 λ · c)` (degenerates like `λ⁻¹`). -/
theorem norm_dtnInv_le_of_closed {c : ℝ} (hc : 0 < c)
    (hcl : ∀ u, c * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2) {t : ℝ} (ht : 0 < t) :
    ‖(F.toFormData t ht).dtnInv‖ ≤ (‖F.γ‖ ^ 2 + 1) / (min 1 t * c) := by
  have hm0 : 0 < min 1 t := lt_min one_pos ht
  have hcoer : ∀ u, min 1 t * c * ‖u‖ ^ 2 ≤ F.qt t u u := fun u => by
    rw [F.qt_apply, real_inner_self_eq_norm_sq]
    have hm1 : min 1 t ≤ 1 := min_le_left _ _
    have hmt : min 1 t ≤ t := min_le_right _ _
    have hq := F.nonneg u
    have hb := hcl u
    have hι := sq_nonneg ‖F.ι u‖
    calc min 1 t * c * ‖u‖ ^ 2 = min 1 t * (c * ‖u‖ ^ 2) := by ring
      _ ≤ min 1 t * (F.q u u + ‖F.ι u‖ ^ 2) := mul_le_mul_of_nonneg_left hb hm0.le
      _ ≤ F.q u u + t * ‖F.ι u‖ ^ 2 := by nlinarith
  have hK : 0 < min 1 t * c / (‖F.γ‖ ^ 2 + 1) := by positivity
  have h := (F.toFormData t ht).norm_dtnInv_le_of_lower hK fun φ => by
    have := F.inner_R_lower_of_coercive ht (by positivity) hcoer φ
    rwa [F.R_of_pos ht] at this
  rwa [inv_div] at h

/-! ### The Dirichlet resolvent and the Poisson operator -/

/-- `‖G_D(λ)‖ ≤ (λ + δ)⁻¹` under `δ ‖ι u‖² ≤ q(u,u)` (`δ ≥ 0`; `δ = 0` always holds). -/
theorem norm_dirichletResolvent_le_of_gap {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) {t : ℝ} (ht : 0 < t) :
    ‖(F.toFormData t ht).dirichletResolvent‖ ≤ (t + δ)⁻¹ := by
  set S := F.toFormData t ht
  have htd : 0 < t + δ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 htd.le) fun f => ?_
  set u : V := (S.solD f : V)
  have hG : S.dirichletResolvent f = S.ι u := S.dirichletResolvent_spec f (S.a_solD f)
  have ha : S.a u u = ⟪f, S.ι u⟫_ℝ := S.a_solD f (S.solD f)
  have hι : S.ι = F.ι := rfl
  have haq : S.a u u = F.qt t u u := rfl
  rw [hG, hι]
  rw [haq, hι, F.qt_apply, real_inner_self_eq_norm_sq] at ha
  have h1 := hgap u
  have h2 : ⟪f, F.ι u⟫_ℝ ≤ ‖f‖ * ‖F.ι u‖ := real_inner_le_norm _ _
  have key : (t + δ) * ‖F.ι u‖ ≤ ‖f‖ := by
    rcases (norm_nonneg (F.ι u)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg _
    · have : (t + δ) * ‖F.ι u‖ * ‖F.ι u‖ ≤ ‖f‖ * ‖F.ι u‖ := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  calc ‖F.ι u‖ = (t + δ)⁻¹ * ((t + δ) * ‖F.ι u‖) := by field_simp
    _ ≤ (t + δ)⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left key (inv_nonneg.2 htd.le)

/-- `‖P(t) φ‖ ≤ (1 + |s − t| / (t + δ)) ‖P(s) φ‖`. -/
theorem norm_P_apply_le_of_gap {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (φ : B) :
    ‖F.P t φ‖ ≤ (1 + |s - t| / (t + δ)) * ‖F.P s φ‖ := by
  have e : F.P t φ = F.P s φ +
      (s - t) • (F.toFormData t ht).dirichletResolvent (F.P s φ) := by
    have h := congrArg (fun T => T φ) (F.P_sub_eq hs ht)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply] at h
    rw [← h]; abel
  have hG := F.norm_dirichletResolvent_le_of_gap hδ hgap ht
  have htd : 0 < t + δ := by linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖(F.toFormData t ht).dirichletResolvent (F.P s φ)‖ ≤ (t + δ)⁻¹ * ‖F.P s φ‖ :=
    ((F.toFormData t ht).dirichletResolvent.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  calc ‖F.P s φ‖ + |s - t| * ‖(F.toFormData t ht).dirichletResolvent (F.P s φ)‖
      ≤ ‖F.P s φ‖ + |s - t| * ((t + δ)⁻¹ * ‖F.P s φ‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (1 + |s - t| / (t + δ)) * ‖F.P s φ‖ := by rw [div_eq_mul_inv]; ring

/-- `1 + |s − t| / (t + δ) ≤ 2 + s / δ` for `s, t > 0`, `δ > 0`. -/
theorem factor_le {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t) :
    1 + |s - t| / (t + δ) ≤ 2 + s / δ := by
  have htd : 0 < t + δ := by linarith
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (by linarith)]
    have : 0 ≤ s / δ := by positivity
    have h1 : -(s - t) / (t + δ) ≤ 1 := by rw [div_le_one htd]; linarith
    linarith
  · rw [abs_of_nonneg (by linarith)]
    have h1 : (s - t) / (t + δ) ≤ s / δ := by
      rw [div_le_div_iff₀ htd hδ]; nlinarith
    linarith

/-- **Uniform Hilbert–Schmidt bound for the Poisson family under a gap**:
`‖P(t)‖_HS ≤ (2 + s/δ) ‖P(s)‖_HS` for all `t > 0`. -/
theorem hsNorm_P_le_of_gap {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : IsHilbertSchmidt (F.P s)) : hsNorm (F.P t) ≤ (2 + s / δ) * hsNorm (F.P s) := by
  have hPt := F.isHilbertSchmidt_P_of_P hs ht hP
  set b := stdBasis B
  set k := 2 + s / δ
  have hk : 0 ≤ k := by positivity
  rw [hsNorm_eq_sqrt_tsum hPt b, hsNorm_eq_sqrt_tsum hP b]
  have hpt : ∀ j, ‖F.P t (b j)‖ ^ 2 ≤ k ^ 2 * ‖F.P s (b j)‖ ^ 2 := fun j => by
    have h1 := (F.norm_P_apply_le_of_gap hδ.le hgap hs ht (b j)).trans
      (mul_le_mul_of_nonneg_right (factor_le hδ hs ht) (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsum := (hP.summable_sq b).mul_left (k ^ 2)
  have hle : ∑' j, ‖F.P t (b j)‖ ^ 2 ≤ k ^ 2 * ∑' j, ‖F.P s (b j)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (hPt.summable_sq b).tsum_le_tsum hpt hsum
  calc Real.sqrt (∑' j, ‖F.P t (b j)‖ ^ 2) ≤ Real.sqrt (k ^ 2 * ∑' j, ‖F.P s (b j)‖ ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = k * Real.sqrt (∑' j, ‖F.P s (b j)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]

/-! ### The spectral gap from a resolvent eigenbasis -/

/-- `⟪f, G(s) f⟫ ≤ (s + δ)⁻¹ ‖f‖²` for a resolvent with eigenbasis and eigenvalues `ℓ ≥ δ`. -/
theorem inner_resolvent_le_of_eigenbasis {s : ℝ} (hs : 0 < s) {κ : Type*}
    (b : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hℓ : ∀ j, δ ≤ ℓ j)
    (hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j) (f : H) :
    ⟪f, (F.toFormData s hs).resolvent f⟫_ℝ ≤ (s + δ)⁻¹ * ‖f‖ ^ 2 := by
  set G := (F.toFormData s hs).resolvent
  have h1 : HasSum (fun i => ⟪f, G (b.repr f i • b i)⟫_ℝ) ⟪f, G f⟫_ℝ :=
    ((b.hasSum_repr f).mapL G).mapL (innerSL ℝ f)
  have h2 : HasSum (fun i => (s + δ)⁻¹ * (⟪f, b i⟫_ℝ * ⟪b i, f⟫_ℝ)) ((s + δ)⁻¹ * ⟪f, f⟫_ℝ) :=
    (b.hasSum_inner_mul_inner f f).mul_left _
  rw [real_inner_self_eq_norm_sq] at h2
  refine hasSum_le (fun i => ?_) h1 h2
  rw [map_smul, hG i, smul_smul, inner_smul_right, b.repr_apply_apply, real_inner_comm (b i) f]
  have hsd : 0 < s + δ := by linarith
  have hle : (s + ℓ i)⁻¹ ≤ (s + δ)⁻¹ := inv_anti₀ hsd (by linarith [hℓ i])
  have hsq : 0 ≤ ⟪b i, f⟫_ℝ * ⟪b i, f⟫_ℝ := mul_self_nonneg _
  calc ⟪b i, f⟫_ℝ * (s + ℓ i)⁻¹ * ⟪b i, f⟫_ℝ = (s + ℓ i)⁻¹ * (⟪b i, f⟫_ℝ * ⟪b i, f⟫_ℝ) := by ring
    _ ≤ (s + δ)⁻¹ * (⟪b i, f⟫_ℝ * ⟪b i, f⟫_ℝ) := mul_le_mul_of_nonneg_right hle hsq

/-- **The spectral gap of the form from a resolvent eigenbasis**: if `G(s) bⱼ = (s + ℓⱼ)⁻¹ bⱼ`
for a Hilbert basis `b` of `H` with all `ℓⱼ ≥ δ ≥ 0`, then `δ ‖ι u‖² ≤ q(u,u)`. (With the
monotone eigenvalues of `KreinSpectralInputs`, `δ = ℓ₀`, which is `> 0` iff `h⁰ = 0`.) -/
theorem gap_of_eigenbasis {s : ℝ} (hs : 0 < s) {κ : Type*} (b : HilbertBasis κ ℝ H)
    (ℓ : κ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hℓ : ∀ j, δ ≤ ℓ j)
    (hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j) (u : V) :
    δ * ‖F.ι u‖ ^ 2 ≤ F.q u u := by
  set S := F.toFormData s hs
  set f := F.ι u
  set w := S.sol f
  have hGw : S.resolvent f = S.ι w := S.resolvent_spec f (S.a_sol f)
  have hι : S.ι = F.ι := rfl
  have hwu : S.a w u = ‖f‖ ^ 2 := by rw [S.a_sol, hι, real_inner_self_eq_norm_sq]
  have hww : S.a w w ≤ (s + δ)⁻¹ * ‖f‖ ^ 2 := by
    rw [S.a_sol, ← hGw]
    exact F.inner_resolvent_le_of_eigenbasis hs b ℓ hδ hℓ hG f
  have hsd : 0 < s + δ := by linarith
  set t := s + δ
  -- `0 ≤ a(u − t w, u − t w)`
  have hnn : 0 ≤ S.a (u - t • w) (u - t • w) := by
    show 0 ≤ F.qt s (u - t • w) (u - t • w)
    rw [F.qt_apply]
    have := F.nonneg (u - t • w)
    have : 0 ≤ s * ⟪F.ι (u - t • w), F.ι (u - t • w)⟫_ℝ :=
      mul_nonneg hs.le real_inner_self_nonneg
    linarith
  have hexp : S.a (u - t • w) (u - t • w) =
      S.a u u - 2 * t * S.a w u + t ^ 2 * S.a w w := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [S.symm u w]; ring
  have hkey : t * ‖f‖ ^ 2 ≤ S.a u u := by
    have h3 : t ^ 2 * S.a w w ≤ t * ‖f‖ ^ 2 := by
      calc t ^ 2 * S.a w w ≤ t ^ 2 * (t⁻¹ * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hww (sq_nonneg _)
        _ = t * ‖f‖ ^ 2 := by field_simp
    nlinarith
  have hauu : S.a u u = F.q u u + s * ‖f‖ ^ 2 := by
    show F.qt s u u = _
    rw [F.qt_apply, real_inner_self_eq_norm_sq]
  rw [hauu] at hkey
  simp only [t] at hkey
  linarith

/-! ### The trace norm of `R′` -/

/-- `‖R′(λ)‖₁ ≤ ‖P(λ)‖_HS²` (`R′ = P* P`). -/
theorem traceNorm_deriv_R_le {t : ℝ} (ht : 0 < t) (hP : IsHilbertSchmidt (F.P t)) :
    traceNorm (deriv F.R t) ≤ hsNorm (F.P t) ^ 2 := by
  rw [F.deriv_R ht, sq]
  exact hP.traceNorm_adjoint_comp_le hP

/-- **`‖R′(λ)‖₁ ≤ M` uniformly in `λ > 0` under a gap**, `M = (2 + s/δ)² ‖P(s)‖_HS²`. -/
theorem traceNorm_deriv_R_le_of_gap {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : IsHilbertSchmidt (F.P s)) :
    traceNorm (deriv F.R t) ≤ (2 + s / δ) ^ 2 * hsNorm (F.P s) ^ 2 := by
  refine (F.traceNorm_deriv_R_le ht (F.isHilbertSchmidt_P_of_P hs ht hP)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hsNorm_nonneg _) (F.hsNorm_P_le_of_gap hδ hgap hs ht hP) 2

end ClosedForm

end ArithCoh.Jorgenson.Gluing.Krein

namespace ArithCoh.Jorgenson.Gluing.Convergence

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### The `b`-reduction: outside pieces cancel in the derivative -/

section BReduction

variable {V' H' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

theorem hasDerivAt_conjL (U : B ≃ₗᵢ[ℝ] B) {f : ℝ → B →L[ℝ] B} {f' : B →L[ℝ] B} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y => conjL U (f y)) (conjL U f') x := by
  have h1 : HasDerivAt (fun y => (f y).comp (uLinv U)) (f'.comp (uLinv U)) x := by
    have := HasDerivAt.clm_comp hf (hasDerivAt_const x (uLinv U))
    simpa using this
  have h2 := HasDerivAt.clm_comp (hasDerivAt_const x (uL U)) h1
  simpa [conjL] using h2

/-- **The `b`-reduction.** If near `λ` the fibre and capped DtN operators differ from inner
pieces `N_f`, `N_c` by `U`-conjugate outside pieces, and `N_f`, `N_c` are differentiable at `λ`,
then `R′_f(λ) − U R′_c(λ) U⁻¹ = N_f′(λ) − U N_c′(λ) U⁻¹`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.deriv_R_sub_conjL_eq (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    (U : B ≃ₗᵢ[ℝ] B) {Nf Nc : ℝ → B →L[ℝ] B} {lam : ℝ} (hlam : 0 < lam)
    (hX : ∀ᶠ μ in 𝓝 lam, Ff.R μ - Nf μ = conjL U (Fc.R μ - Nc μ))
    (hNf : DifferentiableAt ℝ Nf lam) (hNc : DifferentiableAt ℝ Nc lam) :
    deriv Ff.R lam - conjL U (deriv Fc.R lam) = deriv Nf lam - conjL U (deriv Nc lam) := by
  have hRf := Ff.hasDerivAt_R hlam
  have hRc := Fc.hasDerivAt_R hlam
  have h1 : HasDerivAt (fun μ => Ff.R μ - Nf μ) (deriv Ff.R lam - deriv Nf lam) lam := by
    exact hRf.differentiableAt.hasDerivAt.sub hNf.hasDerivAt
  have h2 : HasDerivAt (fun μ => conjL U (Fc.R μ - Nc μ))
      (conjL U (deriv Fc.R lam - deriv Nc lam)) lam := by
    refine hasDerivAt_conjL U ?_
    exact hRc.differentiableAt.hasDerivAt.sub hNc.hasDerivAt
  have h3 := h1.congr_of_eventuallyEq (hX.mono fun μ hμ => hμ.symm)
  have e := h3.unique h2
  rw [conjL_sub] at e
  rw [show deriv Ff.R lam = conjL U (deriv Fc.R lam) - conjL U (deriv Nc lam) + deriv Nf lam by
    rw [← e]; abel]
  abel

end BReduction

/-! ### The pointwise limit `hlim` -/

/-- **`hlim` from bounded `K`, `M` and `a, b → 0`.** -/
theorem tendsto_comparison_of_bounded {K M a b : ℕ → ℝ} {K₀ M₀ : ℝ}
    (hK : ∀ᶠ m in atTop, |K m| ≤ K₀) (hM : ∀ᶠ m in atTop, |M m| ≤ M₀)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun m => K m ^ 2 * a m * M m + K m * b m) atTop (𝓝 0) := by
  have ha' : Tendsto (fun m => K₀ ^ 2 * M₀ * |a m| + K₀ * |b m|) atTop (𝓝 0) := by
    have h1 := (ha.abs.const_mul (K₀ ^ 2 * M₀)).add (hb.abs.const_mul K₀)
    simpa using h1
  refine squeeze_zero_norm' ?_ ha'
  filter_upwards [hK, hM] with m hKm hMm
  have hK0 : 0 ≤ K₀ := (abs_nonneg _).trans hKm
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans hMm
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  have e1 : |K m| ^ 2 * |a m| * |M m| ≤ K₀ ^ 2 * M₀ * |a m| := by
    have := pow_le_pow_left₀ (abs_nonneg _) hKm 2
    have h2 : |K m| ^ 2 * |M m| ≤ K₀ ^ 2 * M₀ :=
      mul_le_mul this hMm (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (a m)]
  have e2 : |K m| * |b m| ≤ K₀ * |b m| := mul_le_mul_of_nonneg_right hKm (abs_nonneg _)
  linarith

end ArithCoh.Jorgenson.Gluing.Convergence
