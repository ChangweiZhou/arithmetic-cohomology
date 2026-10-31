module

public import RequestProject.Jorgenson.Gluing.CapLichnerowiczMode

/-!
# The cap mode potential minus its tip value is `O(e^{2s})`

For the NS mode `ν = n + ½` of `S + μ` on the convex cap `capProfile' δ`, the conjugated mode
equation is `v'' = V_ν v` with `V_ν = (ν - φ'/2)² - φ''/2 + 4μ e^{2φ}`
(`capConjD_hasDerivAt`). At the tip `s → -∞`, `φ' → 1`, `φ'' → 0`, `e^{2φ} → 0`, so
`V_ν → (ν - ½)² = n²`. Here: `capModeQ δ μ n = V_ν - n²` is continuous and
**`|capModeQ δ μ n s| ≤ C e^{2s}` on all of `ℝ`** (`capModeQ_bound`):

* round cap `τ < 1` (`s < log δ`): `φ' = 1/(τ+1)`, `φ'' = -2τ/(τ+1)²`, `e^{2φ} = τ e^{g(τ)}`,
  `V_ν - n² = n p + p²/4 + τ/(τ+1)² + 4μ e^{2φ}`, `p = τ/(τ+1)`, all `O(τ)`;
* flat cylinder `τ > 2`: `φ = φ' = φ'' = 0`, `V_ν - n² = n + ¼ + 4μ` (bounded, `τ ≥ 1`);
* the compact transition `log δ ≤ s ≤ log δ + 1`: continuity.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Gluing.CapModeExist

open ArithCoh.Jorgenson.Gluing ArithCoh.Archimedean

/-- The cap mode potential minus its tip value: `V_ν - n²`, `ν = n + ½`. -/
def capModeQ (δ μ : ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  capModePotential ((n : ℝ) + 1 / 2) μ (capPhi δ) (capPhiD δ) (capPhiDD δ) s - |(n : ℝ)| ^ 2

theorem capTau_eq_exp {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    capTau δ t = Real.exp (2 * (t - Real.log δ)) := by
  rw [capTau, show 2 * (t - Real.log δ) = 2 * t - 2 * Real.log δ by ring, Real.exp_sub,
    show 2 * Real.log δ = Real.log (δ ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (pow_pos hδ 2)]

theorem capIntegrandDeriv_eq_deriv : capIntegrandDeriv = deriv capIntegrand := by
  funext t; exact (capIntegrand_hasDerivAt t).deriv.symm

theorem capIntegrandDeriv_continuous : Continuous capIntegrandDeriv := by
  rw [capIntegrandDeriv_eq_deriv]
  exact capIntegrand_contDiff.continuous_deriv (by simp)

theorem capTau_continuous (δ : ℝ) : Continuous (capTau δ) := by
  unfold capTau; fun_prop

theorem capPhi_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capPhi δ) :=
  continuous_iff_continuousAt.2 fun s => (capPhi_hasDerivAt hδ s).continuousAt

theorem capPhiD_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capPhiD δ) :=
  continuous_iff_continuousAt.2 fun s => (capPhiD_hasDerivAt hδ s).continuousAt

theorem capPhiDD_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (capPhiDD δ) := by
  have hτ := capTau_continuous δ
  have hne : ∀ s, capTau δ s + 1 ≠ 0 := fun s => by linarith [capTau_pos hδ s]
  have h1 : Continuous fun s => 1 / (capTau δ s + 1) :=
    continuous_const.div (hτ.add continuous_const) hne
  have h2 : Continuous fun s => 1 / (capTau δ s + 1) ^ 2 :=
    continuous_const.div ((hτ.add continuous_const).pow 2) fun s => pow_ne_zero 2 (hne s)
  have h3 := capIntegrandDeriv_continuous.comp hτ
  have h4 := capIntegrand_continuous.comp hτ
  unfold capPhiDD capLogDD capLogD
  exact (continuous_const.mul hτ).mul ((hτ.mul (h2.sub h3)).add (h1.neg.sub h4))

theorem capModeQ_continuous {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) :
    Continuous (capModeQ δ μ n) := by
  have := capPhi_continuous hδ
  have := capPhiD_continuous hδ
  have := capPhiDD_continuous hδ
  unfold capModeQ capModePotential
  fun_prop

/-- On the round cap `τ < 1`: `φ'' = -2τ/(τ+1)²`. -/
theorem capPhiDD_cap {δ s : ℝ} (hδ : 0 < δ) (h : capTau δ s < 1) :
    capPhiDD δ s = -2 * capTau δ s / (capTau δ s + 1) ^ 2 := by
  have h1 : capTau δ s + 1 ≠ 0 := by linarith [capTau_pos hδ s]
  have hD : capIntegrandDeriv (capTau δ s) = 0 := by
    simp [capIntegrandDeriv, capCut_zero h.le, deriv_capCut_zero h]
  rw [capPhiDD, capLogDD, capLogD, hD, capIntegrand_zero h.le]
  field_simp
  ring

theorem capLog_radial_flat {τ : ℝ} (h : 2 < τ) : τ * capLogDD τ + capLogD τ = 0 := by
  have h0 : 0 < τ := by linarith
  have h1 : τ + 1 ≠ 0 := by linarith
  have hd : deriv capCut τ = 0 := by
    have hev : capCut =ᶠ[𝓝 τ] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with x hx using capCut_one hx.le
    rw [hev.deriv_eq]; simp
  have hc := capCut_one h.le
  rw [capLogDD, capLogD, capIntegrandDeriv, capIntegrand, hd, hc]
  field_simp
  ring

/-- On the flat cylinder `τ > 2`: `φ'' = 0`. -/
theorem capPhiDD_cyl {δ s : ℝ} (h : 2 < capTau δ s) : capPhiDD δ s = 0 := by
  rw [capPhiDD, capLog_radial_flat h, mul_zero]

/-- `e^{2φ} = τ e^{g(τ)}`. -/
theorem exp_two_capPhi_eq {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Real.exp (2 * capPhi δ s) = capTau δ s * Real.exp (capLog (capTau δ s)) := by
  rw [capPhi, show 2 * (s + capLog (capTau δ s) / 2 - Real.log δ) =
      capLog (capTau δ s) + 2 * (s - Real.log δ) by ring, Real.exp_add, ← capTau_eq_exp hδ]
  ring

/-- **`|V_ν - n²| ≤ C' τ`** on all of `ℝ`. -/
theorem capModeQ_bound_tau {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℤ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s, |capModeQ δ μ n s| ≤ C' * capTau δ s := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := Real.log δ) (b := Real.log δ + 1)).exists_bound_of_continuousOn
    (capModeQ_continuous hδ μ n).continuousOn
  set A := |(n : ℝ)| + 2 + 4 * μ * Real.exp capConst
  set B := |(n : ℝ)| + 1 / 4 + 4 * μ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨max A (max B (max M 0)), by positivity, fun s => ?_⟩
  have hτ0 := capTau_pos hδ s
  rcases lt_or_ge s (Real.log δ) with hs | hs
  · -- round cap
    have hτ1 : capTau δ s < 1 := by
      rw [capTau_eq_exp hδ, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    set τ := capTau δ s with hτdef
    have hD := capPhiD_cap hδ hτ1.le
    have hDD := capPhiDD_cap hδ hτ1
    have hE := exp_two_capPhi_eq hδ s
    rw [← hτdef] at hD hDD hE
    have hg : capLog τ ≤ capConst := by
      rw [capLog_cap hτ1.le]
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ τ + 1)
      linarith
    have hE0 : 0 ≤ Real.exp (2 * capPhi δ s) := (Real.exp_pos _).le
    have hE1 : Real.exp (2 * capPhi δ s) ≤ τ * Real.exp capConst := by
      rw [hE]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) hτ0.le
    set p := τ / (τ + 1) with hpdef
    have hp0 : 0 ≤ p := by positivity
    have hpτ : p ≤ τ := by
      rw [hpdef, div_le_iff₀ (by linarith)]; nlinarith
    have hp1 : p ≤ 1 := by
      rw [hpdef, div_le_one (by linarith)]; linarith
    set r := τ / (τ + 1) ^ 2 with hrdef
    have hr0 : 0 ≤ r := by positivity
    have hrτ : r ≤ τ := by
      rw [hrdef, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hτ0.le (by nlinarith : (0 : ℝ) ≤ (τ + 1) ^ 2 - 1)]
    have hid : capModeQ δ μ n s = (n : ℝ) * p + p ^ 2 / 4 + r +
        4 * μ * Real.exp (2 * capPhi δ s) := by
      rw [capModeQ, capModePotential, hD, hDD, sq_abs, hpdef, hrdef]
      field_simp
      ring
    have hn1 : (n : ℝ) * p ≤ |(n : ℝ)| * τ :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hp0).trans
        (mul_le_mul_of_nonneg_left hpτ (abs_nonneg _))
    have hn2 : -(|(n : ℝ)| * τ) ≤ (n : ℝ) * p := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le (n : ℝ)) hp0
      have := mul_le_mul_of_nonneg_left hpτ (abs_nonneg (n : ℝ))
      nlinarith
    have hp2 : p ^ 2 ≤ τ := by nlinarith
    have hμE : 4 * μ * Real.exp (2 * capPhi δ s) ≤ 4 * μ * Real.exp capConst * τ := by
      have := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ 4 * μ)
      linarith
    have hμE0 : 0 ≤ 4 * μ * Real.exp (2 * capPhi δ s) := by positivity
    have hle : |capModeQ δ μ n s| ≤ A * τ := by
      rw [hid, abs_le]
      constructor <;> nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0.le)
  rcases le_or_gt s (Real.log δ + 1) with hs' | hs'
  · -- transition
    have hτ1 : 1 ≤ capTau δ s := by
      rw [capTau_eq_exp hδ]; exact Real.one_le_exp (by linarith)
    have h := hM s ⟨hs, hs'⟩
    rw [Real.norm_eq_abs] at h
    calc |capModeQ δ μ n s| ≤ max M 0 := h.trans (le_max_left _ _)
      _ ≤ max A (max B (max M 0)) := (le_max_right _ _).trans' (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hτ1
  · -- flat cylinder
    have hτ2 : 2 < capTau δ s := by
      rw [capTau_eq_exp hδ]
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      have := Real.exp_lt_exp.mpr (by linarith : (2 : ℝ) < 2 * (s - Real.log δ))
      linarith
    have hid : capModeQ δ μ n s = (n : ℝ) + 1 / 4 + 4 * μ := by
      rw [capModeQ, capModePotential, capPhiD_cyl hτ2.le, capPhiDD_cyl hτ2, capPhi_cyl hδ hτ2.le,
        sq_abs]
      simp
      ring
    have hle : |capModeQ δ μ n s| ≤ B := by
      rw [hid, abs_le]
      constructor <;> linarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ), show B = |(n : ℝ)| + 1 / 4 + 4 * μ from rfl]
    calc |capModeQ δ μ n s| ≤ max A (max B (max M 0)) :=
          hle.trans ((le_max_left _ _).trans (le_max_right _ _))
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

/-- **`|V_ν - n²| ≤ C e^{2s}`** on all of `ℝ`. -/
theorem capModeQ_bound {δ : ℝ} (hδ : 0 < δ) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |capModeQ δ μ n s| ≤ C * Real.exp (2 * s) := by
  obtain ⟨C', hC', h⟩ := capModeQ_bound_tau hδ hμ n
  refine ⟨C' / δ ^ 2, by positivity, fun s => (h s).trans (le_of_eq ?_)⟩
  rw [capTau]; ring

end ArithCoh.Jorgenson.Gluing.CapModeExist
