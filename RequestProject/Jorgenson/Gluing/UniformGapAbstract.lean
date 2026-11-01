module

public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsGate
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtCriteria

/-!
# Uniform constants for the DtN comparison: the abstract layer (T6, uniformity in `m`)

`pairComparison_of_gap` produces, for one fibre/capped pair, the constants
`K = (1+δ)(‖γ‖²+1)/(cδ)` and `M = (2+1/δ)² ‖P(1)‖²_HS`. Here:

* `UniformFormBounds F δ₀ c₀ Γ`: the three `m`-uniform inputs (i)–(iii) for **one** member of a
  family (gap `δ₀`, closedness `c₀`, trace bound `Γ`);
* **`pairComparison_of_uniform`**: `PairComparison` with the **`m`-independent** constants
  `uniformK δ₀ c₀ Γ`, `uniformM δ₀ Pi₀` from (i)–(iii) on both forms and (iv) `‖P_f(1)‖_HS ≤ Pi₀`;
* **IMS localization (abstract)**: `ims_pointwise` — for real cutoffs `Σχᵢ² = 1` and complex
  `dᵢ` with `Σ χᵢ dᵢ = 0` (`dᵢ = ∂̄χᵢ`, `Σ χᵢ ∂̄χᵢ = ½ ∂̄ Σχᵢ² = 0`),
  `Σ |χᵢ a + dᵢ b|² = |a|² + |b|² Σ |dᵢ|²` (`a = ∂̄u`, `b = u`); and `gap_of_localization` —
  if `m(u) = Σ mᵢ(u)`, `Σ Qᵢ(u) ≤ Q(u) + ε m(u)` and `δ mᵢ ≤ Qᵢ`, then `(δ − ε) m ≤ Q`;
* **quantitative HS** `hsNorm_P_sq_le_of_diag`: `‖P(t)‖²_HS ≤ D / (t − s)` whenever
  `Σ_k ⟪(R(t) − R(s)) b_k, b_k⟫ ≤ D` (from the variational mass bound `norm_P_sq_le`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.HilbertSchmidt

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-! ### The uniform constants -/

/-- The uniform invertibility constant `K₀ = (1+δ₀)(Γ²+1)/(c₀δ₀)`. -/
def uniformK (δ₀ c₀ Γ : ℝ) : ℝ := (1 + δ₀) * (Γ ^ 2 + 1) / (c₀ * δ₀)

/-- The uniform trace-norm constant `M₀ = (2+1/δ₀)² Pi₀²`. -/
def uniformM (δ₀ Pi₀ : ℝ) : ℝ := (2 + 1 / δ₀) ^ 2 * Pi₀ ^ 2

/-- **The `m`-uniform inputs (i)–(iii)** for one closed form: spectral gap `δ₀`, closedness
constant `c₀`, trace bound `‖γ‖ ≤ Γ`. -/
structure UniformFormBounds (F : ClosedForm V B W) (δ₀ c₀ Γ : ℝ) : Prop where
  gap : ∀ u, δ₀ * ‖F.ι u‖ ^ 2 ≤ F.q u u
  closed : ∀ u, c₀ * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2
  trace : ‖F.γ‖ ≤ Γ

/-- A gap `δ ≥ δ₀` is a gap `δ₀`. -/
theorem gap_mono (F : ClosedForm V B W) {δ δ₀ : ℝ} (h : δ₀ ≤ δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) (u : V) : δ₀ * ‖F.ι u‖ ^ 2 ≤ F.q u u :=
  (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (hgap u)

/-- A closedness constant `c ≥ c₀` is a closedness constant `c₀`. -/
theorem closed_mono (F : ClosedForm V B W) {c c₀ : ℝ} (h : c₀ ≤ c)
    (hcl : ∀ u, c * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2) (u : V) :
    c₀ * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2 :=
  (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (hcl u)

theorem K_le_uniformK {δ₀ c₀ Γ g : ℝ} (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) (hg : 0 ≤ g) (hgΓ : g ≤ Γ) :
    (1 + δ₀) * (g ^ 2 + 1) / (c₀ * δ₀) ≤ uniformK δ₀ c₀ Γ := by
  unfold uniformK
  have h2 : g ^ 2 ≤ Γ ^ 2 := pow_le_pow_left₀ hg hgΓ 2
  gcongr

/-- `PairComparison` is monotone in `K` and `M`. -/
theorem PairComparison.mono {Ff : ClosedForm V B W} {Fc : ClosedForm V' B W'} {lam : ℝ}
    {hlam : 0 < lam} {K M K' M' a b : ℝ} (h : PairComparison Ff Fc lam hlam K M a b)
    (hK : K ≤ K') (hM : M ≤ M') : PairComparison Ff Fc lam hlam K' M' a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.trans hK, h2.trans hK, h3.trans hM, h4⟩

/-- **`PairComparison` with `m`-independent constants** `K₀ = uniformK δ₀ c₀ Γ`,
`M₀ = uniformM δ₀ Pi₀`, from the uniform inputs (i)–(iii) on both forms and (iv)
`‖P_f(1)‖_HS ≤ Pi₀`. -/
theorem pairComparison_of_uniform (Ff : ClosedForm V B W) (Fc : ClosedForm V' B W')
    {δ₀ c₀ Γ Pi₀ : ℝ} (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀)
    (hf : UniformFormBounds Ff δ₀ c₀ Γ) (hc : UniformFormBounds Fc δ₀ c₀ Γ)
    (hP : IsHilbertSchmidt (Ff.P 1)) (hPi₀ : hsNorm (Ff.P 1) ≤ Pi₀)
    {lam : ℝ} (hlam : 0 < lam) {a b : ℝ} (U : B ≃ₗᵢ[ℝ] B)
    (ha : ‖Ff.R lam - conjL U (Fc.R lam)‖ ≤ a)
    (hb : traceNorm (deriv Ff.R lam - conjL U (deriv Fc.R lam)) ≤ b) :
    PairComparison Ff Fc lam hlam (uniformK δ₀ c₀ Γ) (uniformM δ₀ Pi₀) a b := by
  refine PairComparison.mono (pairComparison_of_gap Ff Fc hc₀ hδ₀ hc₀ hδ₀ hf.closed hf.gap hc.closed hc.gap
    (K_le_uniformK hδ₀ hc₀ (norm_nonneg _) hf.trace)
    (K_le_uniformK hδ₀ hc₀ (norm_nonneg _) hc.trace) hP hlam U ha hb) le_rfl ?_
  unfold uniformM
  gcongr
  exact hsNorm_nonneg _

/-! ### IMS localization (abstract) -/

/-- **The pointwise IMS identity.** For real `χᵢ` with `Σ χᵢ² = 1` and complex `dᵢ` with
`Σ χᵢ dᵢ = 0`: `Σ |χᵢ a + dᵢ b|² = |a|² + |b|² Σ |dᵢ|²`. With `a = ∂̄u`, `b = u`, `dᵢ = ∂̄χᵢ`
(`Σ χᵢ ∂̄χᵢ = ½ ∂̄ (Σ χᵢ²) = 0`) this is `Σ |∂̄(χᵢ u)|² = |∂̄u|² + |u|² Σ |∂̄χᵢ|²`. -/
theorem ims_pointwise {κ : Type*} (s : Finset κ) (χ : κ → ℝ) (d : κ → ℂ) (a b : ℂ)
    (hχ : ∑ i ∈ s, χ i ^ 2 = 1) (hd : ∑ i ∈ s, (χ i : ℂ) * d i = 0) :
    ∑ i ∈ s, ‖(χ i : ℂ) * a + d i * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 * ∑ i ∈ s, ‖d i‖ ^ 2 := by
  have e : ∀ i, ‖(χ i : ℂ) * a + d i * b‖ ^ 2 =
      χ i ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 * ‖d i‖ ^ 2 +
        2 * (((χ i : ℂ) * d i) * (b * (starRingEnd ℂ) a)).re := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have : ((χ i : ℂ) * a * (starRingEnd ℂ) (d i * b)).re =
        (((χ i : ℂ) * d i) * (b * (starRingEnd ℂ) a)).re := by
      rw [← Complex.conj_re]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      ring_nf
    rw [this]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hχ, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h0 : ∑ i ∈ s, (((χ i : ℂ) * d i) * (b * (starRingEnd ℂ) a)).re = 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, hd, zero_mul, Complex.zero_re]
  rw [h0]; ring

/-- **Abstract IMS gap bound.** If the mass splits, `m(u) = Σᵢ mᵢ(u)`, the localized energies
satisfy `Σᵢ Qᵢ(u) ≤ Q(u) + ε m(u)` (IMS: `ε = sup Σ |∇χᵢ|²`), and each piece has a gap
`δ mᵢ(u) ≤ Qᵢ(u)`, then `(δ − ε) m(u) ≤ Q(u)`. -/
theorem gap_of_localization {κ : Type*} (s : Finset κ) {X : Type*} (m Q : X → ℝ)
    (mi Qi : κ → X → ℝ) {δ ε : ℝ}
    (hmass : ∀ u, m u = ∑ i ∈ s, mi i u)
    (hims : ∀ u, ∑ i ∈ s, Qi i u ≤ Q u + ε * m u)
    (hloc : ∀ i ∈ s, ∀ u, δ * mi i u ≤ Qi i u) (u : X) :
    (δ - ε) * m u ≤ Q u := by
  have h1 : δ * m u ≤ ∑ i ∈ s, Qi i u := by
    rw [hmass u, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hloc i hi u
  have h2 := hims u
  linarith

/-- **The IMS gap for a closed form**: with `m = ‖ι ·‖²`, `Q = q`. -/
theorem ClosedForm_gap_of_localization (F : ClosedForm V B W) {κ : Type*} (s : Finset κ)
    (mi Qi : κ → V → ℝ) {δ ε : ℝ}
    (hmass : ∀ u, ‖F.ι u‖ ^ 2 = ∑ i ∈ s, mi i u)
    (hims : ∀ u, ∑ i ∈ s, Qi i u ≤ F.q u u + ε * ‖F.ι u‖ ^ 2)
    (hloc : ∀ i ∈ s, ∀ u, δ * mi i u ≤ Qi i u) (u : V) :
    (δ - ε) * ‖F.ι u‖ ^ 2 ≤ F.q u u :=
  gap_of_localization s (fun u => ‖F.ι u‖ ^ 2) (fun u => F.q u u) mi Qi hmass hims hloc u

/-! ### Quantitative Hilbert–Schmidt bound from a diagonal sum -/

/-- **`‖P(t)‖²_HS ≤ D / (t − s)`** if `Σ_k ⟪(R(t) − R(s)) b_k, b_k⟫ ≤ D` (`0 < s < t`). -/
theorem hsNorm_P_sq_le_of_diag (F : ClosedForm V B W) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {κ : Type*} (b : HilbertBasis κ ℝ B) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∑' k, ENNReal.ofReal ⟪(F.R t - F.R s) (b k), b k⟫_ℝ ≤ ENNReal.ofReal D) :
    hsNorm (F.P t) ^ 2 ≤ D / (t - s) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hle : hsNormSq (F.P t) b ≤ ENNReal.ofReal ((t - s)⁻¹ * D) := by
    unfold hsNormSq
    calc ∑' k, ENNReal.ofReal (‖F.P t (b k)‖ ^ 2)
        ≤ ∑' k, ENNReal.ofReal (t - s)⁻¹ * ENNReal.ofReal ⟪(F.R t - F.R s) (b k), b k⟫_ℝ := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hts.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_inv_mul_iff₀ hts]
          exact F.norm_P_sq_le hs (hs.trans hst) _
      _ = ENNReal.ofReal (t - s)⁻¹ * ∑' k, ENNReal.ofReal ⟪(F.R t - F.R s) (b k), b k⟫_ℝ :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (t - s)⁻¹ * ENNReal.ofReal D := by gcongr
      _ ≤ ENNReal.ofReal ((t - s)⁻¹ * D) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hts.le)]
  rw [hsNorm, Real.sq_sqrt ENNReal.toReal_nonneg, hsNormSq_congr _ (stdBasis B) b]
  calc (hsNormSq (F.P t) b).toReal ≤ (ENNReal.ofReal ((t - s)⁻¹ * D)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = D / (t - s) := by rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hts.le) hD0),
        div_eq_inv_mul]
