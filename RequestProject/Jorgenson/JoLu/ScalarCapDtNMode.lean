module

public import RequestProject.Jorgenson.JoLu.ScalarCapModeExist
public import RequestProject.Jorgenson.Gluing.CappedInputsDtN

/-!
# The scalar cap-pair DtN identification, part 1: one-dimensional mode analysis

For the scalar cap (energy weight `1`, mass weight `capProfile' δ`) the `n`-th Fourier mode `f`
of a chart function in the cylinder variable `s = log|z|` has the density
`scDens n μ (capE δ) f f' = ¼ (f' − n f)² + μ e^{2φ} f²`, and the decaying scalar mode solutions
`u = scU hδ hμ n` (`u'' = (n² + 4μ e^{2φ}) u`, `ScalarCapModeExist`) satisfy:

* tip asymptotics: `u > 0`, `u' ≥ 0`, **`u' → 0`** and (`n ≠ 0`) `u → 0` at the tip
  (`tipSol_pos`, `tipSol_deriv_tendsto`, `tipSol_tendsto_zero`);
* the energy identity `scB' = scDens(u)` with `scB = ¼ u (u' − n u)` (`hasDerivAt_scB`), and
  `scB → 0` at the tip;
* **`sc_mode_lower`** (one-dimensional Dirichlet principle against `u`) and its tip-limit form
  **`sc_mode_lower_tip`**: `¼ (β − n) f(S)² + err(a) ≤ ∫_a^S scDens(f)`, `β = u'(S)/u(S)`,
  `err → 0`;
* **`sc_exists_tipCutoff_family`**: cut-off mode solutions `χ uₙ` (`n ∈ F`) with energy on
  `[a, S]` at most `scB(S) + ε`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCapDtN

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.CapRobinDeriv ArithCoh.Jorgenson.Gluing.CappedInputs
open ArithCoh.Jorgenson.JoLu.ScalarCapMode

/-! ### Tip asymptotics of tip solutions -/

section Tip

variable {a : ℝ} {V v v' : ℝ → ℝ}

theorem tipSol_pos (h : IsTipSol a V v v') (s : ℝ) : 0 < v s := by
  obtain ⟨t, ht⟩ := (h.hnorm.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hvt : 0 < v t := pos_of_mul_pos_right ht (Real.exp_pos _).le
  exact pos_of_mul_pos_right (h.mul_pos t s) hvt.le

theorem tipSol_deriv_nonneg (h : IsTipSol a V v v') (hV : ∀ s, 0 ≤ V s) (s : ℝ) : 0 ≤ v' s := by
  have h1 := tipSol_mul_deriv_nonneg h hV s
  have h2 := tipSol_pos h s
  by_contra hneg
  push_neg at hneg
  nlinarith

theorem tipSol_deriv_monotone (h : IsTipSol a V v v') (hV : ∀ s, 0 ≤ V s) : Monotone v' :=
  monotone_of_deriv_nonneg (fun s => (h.hv' s).differentiableAt) fun s => by
    rw [(h.hv' s).deriv]; exact mul_nonneg (hV s) (tipSol_pos h s).le

/-- **`v' → 0` at the tip.** -/
theorem tipSol_deriv_tendsto (h : IsTipSol a V v v') (hV : ∀ s, 0 ≤ V s) :
    Tendsto v' atBot (𝓝 0) := by
  have hpos := tipSol_pos h
  have hnn := tipSol_deriv_nonneg h hV
  have hmono := tipSol_deriv_monotone h hV
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv0 := hpos 0
  rw [eventually_atBot]
  refine ⟨-(v 0 / ε) - 1, fun s hs => ?_⟩
  have hq : 0 ≤ v 0 / ε := div_nonneg hv0.le hε.le
  have hs0 : s < 0 := by linarith
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope v v' hs0 h.continuous.continuousOn
    (fun x _ => h.hv x)
  have h1 : v' s ≤ v' ξ := hmono hξ.1.le
  have h2 : v' ξ * (0 - s) = v 0 - v s := by
    rw [hξe]; exact div_mul_cancel₀ _ (show (0 : ℝ) - s ≠ 0 by linarith)
  have hvs := hpos s
  have h3 : v' s * (-s) ≤ v 0 := by nlinarith
  have hms : v 0 / ε + 1 ≤ -s := by linarith
  have h4 : v 0 + ε ≤ ε * (-s) := by
    have := mul_le_mul_of_nonneg_left hms hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at this
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn s)]
  by_contra hge
  push_neg at hge
  nlinarith

/-- For `a > 0` a tip solution tends to `0` at the tip. -/
theorem tipSol_tendsto_zero (h : IsTipSol a V v v') (ha : 0 < a) : Tendsto v atBot (𝓝 0) := by
  have he : Tendsto (fun s => Real.exp (a * s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)
  have := he.mul h.hnorm
  rw [zero_mul] at this
  refine this.congr fun s => ?_
  rw [← mul_assoc, ← Real.exp_add]; simp

theorem tendsto_mul_of_bounded {f g : ℝ → ℝ} (hf : Tendsto f atBot (𝓝 0)) {M : ℝ}
    (hg : ∀ᶠ s in atBot, |g s| ≤ M) : Tendsto (fun s => f s * g s) atBot (𝓝 0) := by
  have hb : IsBoundedUnder (· ≤ ·) atBot (norm ∘ g) :=
    isBoundedUnder_of_eventually_le (a := M) (hg.mono fun s hs => by simpa using hs)
  exact hf.zero_mul_isBoundedUnder_le hb

end Tip

/-! ### The scalar mode density and the energy identity -/

section Density

/-- The scalar cap mode density `¼ (f' − n f)² + μ E f²`. -/
def scDens (n : ℤ) (μ : ℝ) (E f f' : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / 4 * (f' s - (n : ℝ) * f s) ^ 2 + μ * E s * f s ^ 2

theorem scDens_nonneg {n : ℤ} {μ : ℝ} (hμ : 0 ≤ μ) {E : ℝ → ℝ} (hE : ∀ s, 0 ≤ E s)
    (f f' : ℝ → ℝ) (s : ℝ) : 0 ≤ scDens n μ E f f' s := by
  unfold scDens
  have := hE s
  positivity

theorem continuous_scDens {n : ℤ} {μ : ℝ} {E f f' : ℝ → ℝ} (hE : Continuous E)
    (hf : Continuous f) (hf' : Continuous f') : Continuous (scDens n μ E f f') := by
  unfold scDens
  fun_prop

/-- The boundary term `¼ u (u' − n u)`. -/
def scB (n : ℤ) (u u' : ℝ → ℝ) (s : ℝ) : ℝ := 1 / 4 * u s * (u' s - (n : ℝ) * u s)

variable {δ μ : ℝ} {n : ℤ}

theorem hasDerivAt_scB {u u' : ℝ → ℝ} {s : ℝ} (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (scV δ μ n s * u s) s) :
    HasDerivAt (scB n u u') (scDens n μ (capE δ) u u' s) s := by
  have h := (hu.const_mul (1 / 4 : ℝ)).mul (hu'.sub (hu.const_mul (n : ℝ)))
  unfold scB
  convert h using 1
  unfold scDens scV
  simp only [Pi.sub_apply]
  ring

theorem integral_scDens_eq (hδ : 0 < δ) {u u' : ℝ → ℝ} (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : ∀ s, HasDerivAt u' (scV δ μ n s * u s) s) (a b : ℝ) :
    ∫ s in a..b, scDens n μ (capE δ) u u' s = scB n u u' b - scB n u u' a := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hcu' : Continuous u' := continuous_iff_continuousAt.2 fun s => (hu' s).continuousAt
  exact integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_scB (hu s) (hu' s))
    ((continuous_scDens (capE_continuous hδ) hcu hcu').intervalIntegrable _ _)

/-- **The one-dimensional Dirichlet principle against `u`** on `[a, S]`. -/
theorem sc_mode_lower (hδ : 0 < δ) (hμ : 0 ≤ μ) {a S : ℝ} (haS : a ≤ S) (c : ℝ)
    {u u' f f' : ℝ → ℝ} (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : ∀ s, HasDerivAt u' (scV δ μ n s * u s) s) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') :
    1 / 4 * ((c ^ 2 * (u S * u' S) + 2 * c * (u' S * (f S - c * u S)) - (n : ℝ) * f S ^ 2) -
        (c ^ 2 * (u a * u' a) + 2 * c * (u' a * (f a - c * u a)) - (n : ℝ) * f a ^ 2)) ≤
      ∫ s in a..S, scDens n μ (capE δ) f f' s := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hcu' : Continuous u' := continuous_iff_continuousAt.2 fun s => (hu' s).continuousAt
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hE := capE_continuous hδ
  have hV : Continuous (scV δ μ n) := by unfold scV; fun_prop
  set G : ℝ → ℝ := fun s =>
    1 / 4 * (c ^ 2 * (u s * u' s) + 2 * c * (u' s * (f s - c * u s)) - (n : ℝ) * f s ^ 2)
  set G' : ℝ → ℝ := fun s => 1 / 4 * (c ^ 2 * (u' s * u' s + u s * (scV δ μ n s * u s)) +
    2 * c * (scV δ μ n s * u s * (f s - c * u s) + u' s * (f' s - c * u' s)) -
    (n : ℝ) * (2 * f s * f' s))
  have hG : ∀ s, HasDerivAt G (G' s) s := by
    intro s
    have h1 := (hu s).mul (hu' s)
    have h2 := (hu' s).mul ((hf s).sub ((hu s).const_mul c))
    have h3 := (hf s).pow 2
    have h := (((h1.const_mul (c ^ 2)).add (h2.const_mul (2 * c))).sub
      (h3.const_mul (n : ℝ))).const_mul (1 / 4 : ℝ)
    convert h using 1
    simp only [G', Pi.sub_apply]
    push_cast
    ring
  have hG'c : Continuous G' := by simp only [G']; fun_prop
  have hint : ∫ s in a..S, G' s = G S - G a :=
    integral_eq_sub_of_hasDerivAt (fun s _ => hG s) (hG'c.intervalIntegrable _ _)
  have hle : ∫ s in a..S, G' s ≤ ∫ s in a..S, scDens n μ (capE δ) f f' s := by
    refine integral_mono_on haS (hG'c.intervalIntegrable _ _)
      ((continuous_scDens hE hcf hf').intervalIntegrable _ _) fun s _ => ?_
    have hVs : 0 ≤ scV δ μ n s := scV_nonneg hμ n s
    have e : scDens n μ (capE δ) f f' s - G' s =
        1 / 4 * ((f' s - c * u' s) ^ 2 + scV δ μ n s * (f s - c * u s) ^ 2) := by
      simp only [scDens, G', scV]; ring
    have : 0 ≤ 1 / 4 * ((f' s - c * u' s) ^ 2 + scV δ μ n s * (f s - c * u s) ^ 2) := by
      positivity
    linarith
  rw [hint] at hle
  simp only [G] at hle
  linarith

end Density

/-! ### The scalar mode solutions -/

section Sol

variable {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ)

theorem scU_hu : ∀ s, HasDerivAt (scU hδ hμ n) (scU' hδ hμ n s) s := (scU_isTipSol hδ hμ n).hv

theorem scU_hu' : ∀ s, HasDerivAt (scU' hδ hμ n) (scV δ μ n s * scU hδ hμ n s) s :=
  (scU_isTipSol hδ hμ n).hv'

theorem scU_continuous : Continuous (scU hδ hμ n) := (scU_isTipSol hδ hμ n).continuous

theorem scU'_continuous : Continuous (scU' hδ hμ n) :=
  continuous_iff_continuousAt.2 fun s => (scU_hu' hδ hμ n s).continuousAt

theorem scU_pos (s : ℝ) : 0 < scU hδ hμ n s := tipSol_pos (scU_isTipSol hδ hμ n) s

theorem scU'_tendsto : Tendsto (scU' hδ hμ n) atBot (𝓝 0) :=
  tipSol_deriv_tendsto (scU_isTipSol hδ hμ n) (scV_nonneg hμ n)

theorem scU_abs_le {t S : ℝ} (h : t ≤ S) : |scU hδ hμ n t| ≤ |scU hδ hμ n S| :=
  (scU_isTipSol hδ hμ n).abs_le_abs (scV_nonneg hμ n) h

theorem n_mul_scU_sq_tendsto :
    Tendsto (fun s => (n : ℝ) * scU hδ hμ n s ^ 2) atBot (𝓝 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have h := (tipSol_tendsto_zero (scU_isTipSol hδ hμ n) hpos).pow 2
    have := h.const_mul (n : ℝ)
    simpa using this

theorem scB_tendsto : Tendsto (scB n (scU hδ hμ n) (scU' hδ hμ n)) atBot (𝓝 0) := by
  have h1 := (scU_isTipSol hδ hμ n).htip
  have h2 := n_mul_scU_sq_tendsto hδ hμ n
  have h := (h1.sub h2).const_mul (1 / 4 : ℝ)
  simp only [sub_zero, mul_zero] at h
  refine h.congr fun s => ?_
  unfold scB; ring

include hδ in
theorem scV_contDiff : ContDiff ℝ ∞ (scV δ μ n) := by
  have h : ContDiff ℝ ∞ (capE δ) := by
    unfold capE
    exact Real.contDiff_exp.comp (contDiff_const.mul (capPhi_contDiff hδ))
  unfold scV
  exact contDiff_const.add (contDiff_const.mul h)

theorem scU_contDiff : ContDiff ℝ ∞ (scU hδ hμ n) :=
  contDiff_of_second_order (scV_contDiff hδ n) (scU_hu hδ hμ n) (scU_hu' hδ hμ n)

/-- **The tip-limit form of the Dirichlet principle** for one real mode `f` (bounded on `(−∞, S]`
and, off the constants, `→ 0` at the tip). -/
theorem sc_mode_lower_tip (S : ℝ) {f f' : ℝ → ℝ} {M : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') (hM : ∀ s ≤ S, |f s| ≤ M)
    (hf0 : n ≠ 0 → Tendsto f atBot (𝓝 0)) :
    ∃ err : ℝ → ℝ, Tendsto err atBot (𝓝 0) ∧ ∀ a ≤ S,
      1 / 4 * (scU' hδ hμ n S / scU hδ hμ n S - (n : ℝ)) * f S ^ 2 + err a ≤
        ∫ s in a..S, scDens n μ (capE δ) f f' s := by
  set u := scU hδ hμ n
  set u' := scU' hδ hμ n
  set c := f S / u S
  have huS : u S ≠ 0 := (scU_pos hδ hμ n S).ne'
  refine ⟨fun a => -(1 / 4 * (c ^ 2 * (u a * u' a) + 2 * c * (u' a * (f a - c * u a)) -
    (n : ℝ) * f a ^ 2)), ?_, fun a ha => ?_⟩
  · have h1 := (scU_isTipSol hδ hμ n).htip
    have hFev : ∀ᶠ s in atBot, |f s - c * u s| ≤ M + |c| * |u S| := by
      filter_upwards [eventually_le_atBot S] with s hs
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      exact add_le_add (hM s hs) (mul_le_mul_of_nonneg_left (scU_abs_le hδ hμ n hs)
        (abs_nonneg _))
    have h2 := tendsto_mul_of_bounded (scU'_tendsto hδ hμ n) hFev
    have h3 : Tendsto (fun s => (n : ℝ) * f s ^ 2) atBot (𝓝 0) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have := ((hf0 hn).pow 2).const_mul (n : ℝ)
        simpa using this
    have h := (((h1.const_mul (c ^ 2)).add (h2.const_mul (2 * c))).sub h3).const_mul
      (1 / 4 : ℝ) |>.neg
    simp only [mul_zero, add_zero, sub_zero, neg_zero] at h
    exact h
  · have h := sc_mode_lower hδ hμ ha c (scU_hu hδ hμ n) (scU_hu' hδ hμ n) hf hf'
    have hfS : f S - c * u S = 0 := by simp only [c]; field_simp; ring
    have hBS : c ^ 2 * (u S * u' S) = (u' S / u S) * f S ^ 2 := by
      simp only [c]; field_simp
    rw [hfS, hBS] at h
    linarith

end Sol

/-! ### Cut-off mode solutions -/

section Cutoff

variable {δ μ : ℝ}

/-- Pointwise: `scDens(χu) ≤ ½K² u² + 2 scDens(u)` for `0 ≤ χ ≤ 1`, `|χ'| ≤ K`. -/
theorem scDens_cutoff_le {n : ℤ} {K : ℝ} (hμ : 0 ≤ μ) {u u' χ χ' : ℝ → ℝ} {s : ℝ}
    (h0 : 0 ≤ χ s) (h1 : χ s ≤ 1) (hK : |χ' s| ≤ K) :
    scDens n μ (capE δ) (fun s => χ s * u s) (fun s => χ' s * u s + χ s * u' s) s ≤
      1 / 2 * K ^ 2 * u s ^ 2 + 2 * scDens n μ (capE δ) u u' s := by
  unfold scDens
  have hE := capE_pos δ s
  have hx : (χ' s * u s) ^ 2 ≤ K ^ 2 * u s ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hK 2)
      (sq_nonneg _)
  have hy : (χ s * (u' s - (n : ℝ) * u s)) ^ 2 ≤ (u' s - (n : ℝ) * u s) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hm : χ s ^ 2 * u s ^ 2 ≤ u s ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hsq : (χ' s * u s + χ s * u' s - (n : ℝ) * (χ s * u s)) ^ 2 ≤
      2 * (χ' s * u s) ^ 2 + 2 * (χ s * (u' s - (n : ℝ) * u s)) ^ 2 := by
    nlinarith [sq_nonneg (χ' s * u s - χ s * (u' s - (n : ℝ) * u s))]
  have e2 : μ * capE δ s * (χ s * u s) ^ 2 ≤ 2 * (μ * capE δ s * u s ^ 2) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ μ * capE δ s)
    nlinarith [mul_nonneg (mul_nonneg hμ hE.le) (sq_nonneg (u s))]
  nlinarith

/-- **The energy of a cut-off mode solution** on `[a, S]`, `χ = 1` on `[b, S]`. -/
theorem sc_cutoff_energy_le (hδ : 0 < δ) {n : ℤ} {a b S K : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b)
    (hbS : b ≤ S) {u u' χ χ' : ℝ → ℝ} (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : ∀ s, HasDerivAt u' (scV δ μ n s * u s) s)
    (hχ : Continuous χ) (hχ' : Continuous χ')
    (hχ1 : ∀ s ∈ Icc b S, χ s = 1 ∧ χ' s = 0)
    (hχb : ∀ s ∈ Icc a b, 0 ≤ χ s ∧ χ s ≤ 1 ∧ |χ' s| ≤ K) :
    ∫ s in a..S, scDens n μ (capE δ) (fun s => χ s * u s) (fun s => χ' s * u s + χ s * u' s) s ≤
      (scB n u u' S - scB n u u' b) + 2 * (scB n u u' b - scB n u u' a) +
        1 / 2 * K ^ 2 * ∫ s in a..b, u s ^ 2 := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.2 fun s => (hu' s).continuousAt
  have hE := capE_continuous hδ
  have cD : Continuous (scDens n μ (capE δ) (fun s => χ s * u s)
      (fun s => χ' s * u s + χ s * u' s)) :=
    continuous_scDens hE (hχ.mul cu) ((hχ'.mul cu).add (hχ.mul cu'))
  have cDu : Continuous (scDens n μ (capE δ) u u') := continuous_scDens hE cu cu'
  rw [← integral_add_adjacent_intervals (cD.intervalIntegrable a b) (cD.intervalIntegrable b S)]
  have hR : ∫ s in b..S, scDens n μ (capE δ) (fun s => χ s * u s)
      (fun s => χ' s * u s + χ s * u' s) s = scB n u u' S - scB n u u' b := by
    rw [← integral_scDens_eq hδ hu hu' b S]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hbS] at hs
    obtain ⟨e1, e2⟩ := hχ1 s hs
    simp only [scDens, e1, e2]
    ring
  have hL : ∫ s in a..b, scDens n μ (capE δ) (fun s => χ s * u s)
      (fun s => χ' s * u s + χ s * u' s) s ≤
      ∫ s in a..b, (1 / 2 * K ^ 2 * u s ^ 2 + 2 * scDens n μ (capE δ) u u' s) := by
    refine integral_mono_on hab (cD.intervalIntegrable _ _)
      (((continuous_const.mul (cu.pow 2)).add (continuous_const.mul cDu)).intervalIntegrable _ _)
      fun s hs => ?_
    obtain ⟨h0, h1, hK⟩ := hχb s hs
    exact scDens_cutoff_le hμ h0 h1 hK
  have hL' : ∫ s in a..b, (1 / 2 * K ^ 2 * u s ^ 2 + 2 * scDens n μ (capE δ) u u' s) =
      1 / 2 * K ^ 2 * (∫ s in a..b, u s ^ 2) + 2 * (scB n u u' b - scB n u u' a) := by
    rw [intervalIntegral.integral_add (f := fun s => 1 / 2 * K ^ 2 * u s ^ 2)
      (g := fun s => 2 * scDens n μ (capE δ) u u' s)
      ((continuous_const.mul (cu.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul cDu).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_scDens_eq hδ hu hu' a b]
  rw [hR]
  linarith

/-- **Cut-off scalar mode solutions of finitely many modes with energy close to `scB(S)`.** -/
theorem sc_exists_tipCutoff_family (hδ : 0 < δ) (hμ : 0 ≤ μ) (S : ℝ) (F : Finset ℤ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a L : ℝ, 0 < L ∧ a + L ≤ S ∧ ∀ n ∈ F,
      ∫ s in a..S, scDens n μ (capE δ)
          (fun s => tipCutoff a L s * scU hδ hμ n s)
          (fun s => deriv Real.smoothTransition ((s - a) / L) / L * scU hδ hμ n s +
            tipCutoff a L s * scU' hδ hμ n s) s ≤
        scB n (scU hδ hμ n) (scU' hδ hμ n) S + ε := by
  classical
  obtain ⟨K₀, hK₀, hK⟩ := exists_deriv_smoothTransition_le
  set Mt : ℝ := ∑ n ∈ F, |scU hδ hμ n S|
  have hMt : ∀ n ∈ F, |scU hδ hμ n S| ≤ Mt := fun n hn =>
    Finset.single_le_sum (f := fun n => |scU hδ hμ n S|) (fun i _ => abs_nonneg _) hn
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => abs_nonneg _
  set L : ℝ := 1 + K₀ ^ 2 * Mt ^ 2 / ε
  have hL1 : 1 ≤ L := by
    have : 0 ≤ K₀ ^ 2 * Mt ^ 2 / ε := by positivity
    simp only [L]; linarith
  have hL : 0 < L := by linarith
  set B := fun n : ℤ => scB n (scU hδ hμ n) (scU' hδ hμ n)
  have hB : ∀ n, Tendsto (B n) atBot (𝓝 0) := fun n => scB_tendsto hδ hμ n
  have hB' : ∀ n, Tendsto (fun a => B n (a + L)) atBot (𝓝 0) := fun n =>
    (hB n).comp (tendsto_atBot_add_const_right _ L tendsto_id)
  have hev : ∀ᶠ a in atBot, a + L ≤ S ∧ ∀ n ∈ F, |B n a| ≤ ε / 8 ∧ |B n (a + L)| ≤ ε / 8 := by
    refine ((eventually_le_atBot (S - L)).mono fun a h => (by linarith : a + L ≤ S)).and ?_
    rw [eventually_all_finset]
    intro n _
    have h1 := (hB n).eventually (Icc_mem_nhds (by linarith : -(ε / 8) < 0)
      (by linarith : (0 : ℝ) < ε / 8))
    have h2 := (hB' n).eventually (Icc_mem_nhds (by linarith : -(ε / 8) < 0)
      (by linarith : (0 : ℝ) < ε / 8))
    filter_upwards [h1, h2] with a ha1 ha2
    exact ⟨abs_le.2 ⟨ha1.1, ha1.2⟩, abs_le.2 ⟨ha2.1, ha2.2⟩⟩
  obtain ⟨a, haS, haB⟩ := hev.exists
  refine ⟨a, L, hL, haS, fun n hn => ?_⟩
  obtain ⟨hBa, hBb⟩ := haB n hn
  set u := scU hδ hμ n
  set u' := scU' hδ hμ n
  have hcut := sc_cutoff_energy_le (n := n) (K := K₀ / L)
    (χ := tipCutoff a L) (χ' := fun s => deriv Real.smoothTransition ((s - a) / L) / L) hδ hμ
    (by linarith : a ≤ a + L) haS (scU_hu hδ hμ n) (scU_hu' hδ hμ n)
    (tipCutoff_contDiff a L).continuous
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      ((continuous_id.sub continuous_const).div_const L) |>.div_const L)
    (fun s hs => ⟨tipCutoff_one hL hs.1, tipCutoff_deriv_zero hL hs.1⟩)
    (fun s _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, by
      rw [abs_div, abs_of_pos hL]; exact div_le_div_of_nonneg_right (hK _) hL.le⟩)
  have hv2 : ∫ s in a..a + L, u s ^ 2 ≤ Mt ^ 2 * L := by
    have hb : ∀ s ∈ Icc a (a + L), u s ^ 2 ≤ Mt ^ 2 := by
      intro s hs
      have h1 := scU_abs_le hδ hμ n (show s ≤ S by linarith [hs.2])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (hMt n hn)) 2
    have := integral_mono_on (by linarith : a ≤ a + L)
      (((scU_continuous hδ hμ n).pow 2).intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_const (μ := volume)) hb
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
    rw [mul_comm]; exact this
  have hterm : 1 / 2 * (K₀ / L) ^ 2 * ∫ s in a..a + L, u s ^ 2 ≤ ε / 2 := by
    have h0 : 0 ≤ 1 / 2 * (K₀ / L) ^ 2 := by positivity
    calc 1 / 2 * (K₀ / L) ^ 2 * ∫ s in a..a + L, u s ^ 2
        ≤ 1 / 2 * (K₀ / L) ^ 2 * (Mt ^ 2 * L) := mul_le_mul_of_nonneg_left hv2 h0
      _ = 1 / 2 * (K₀ ^ 2 * Mt ^ 2) / L := by field_simp
      _ ≤ ε / 2 := by
        rw [div_le_iff₀ hL]
        have : K₀ ^ 2 * Mt ^ 2 ≤ ε * L := by
          simp only [L]
          rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
          linarith
        nlinarith
  rw [abs_le] at hBa hBb
  linarith [hcut]

end Cutoff

end ArithCoh.Jorgenson.JoLu.ScalarCapDtN
