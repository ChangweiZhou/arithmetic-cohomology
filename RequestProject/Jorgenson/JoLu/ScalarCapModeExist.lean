module

public import RequestProject.Jorgenson.JoLu.ScalarCapModeOp
public import RequestProject.Jorgenson.Gluing.CapRobinDeriv
public import RequestProject.Jorgenson.Gluing.GluingAssemblyRobin

/-!
# R3e cap side, part 2: the scalar cap mode solutions and their Robin data

The twist-`0` port of `CapModeExist` and `CapRobinDeriv`. For the scalar cap (energy weight
`1`, mass weight `capProfile' δ`) the mode `g = u(s) e^{inθ}` (`s = log|z|`) has energy density
`¼ (u' − n u)²` and mass density `e^{2φ} u²` (`e^{2φ(s)} = |z|² capProfile' δ z = capE δ s`), so
the mode equation is **`u'' = V u`, `V = n² + 4μ e^{2φ}`** — no conjugation is needed (the
spin cap has the extra `φ'` terms of the frame `(dζ)^{1/2}`). Hence:

* `scV δ μ n = n² + 4μ capE δ ≥ 0`; **`scMode_exists`**: the decaying tip solution
  (`decaying_solution_exists` with `q = 4μ capE δ`, nonvanishing by
  `ne_zero_of_potential_nonneg`), an `IsTipSol |n| (scV δ μ n)`;
* `scRobin hδ μ n = u'(S₀)/u(S₀)` (`S₀ = log(√2 δ)`), **`scRobin_nonneg`**;
* the cut-circle DtN on the flat cylinder: **`scCut_dtN_eq`**:
  `u'(S)/u(S) = capDtN κₙ (S − S₀) (scRobin …)` (`κₙ = √(n² + 4μ)`, `S ≥ S₀`);
* **`scRobin_hasDerivAt`**, with `scRobinDeriv hδ μ n = 4 ∫_{-∞}^{S₀} e^{2φ} r_μ² ∈ [0, 4M_δ]`
  (Wronskian difference formula `scRobin_sub`, dominated convergence);
* **`scRobin_hyps`**: `ScRobinHyps (scRobin hδ) (scRobinDeriv hδ) (capRobinConst 1)`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCapMode

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CapRobinDeriv

/-! ### The scalar mode potential and the decaying solutions -/

/-- The scalar cap mode potential `n² + 4μ e^{2φ}`. -/
def scV (δ μ : ℝ) (n : ℤ) (s : ℝ) : ℝ := (n : ℝ) ^ 2 + 4 * μ * capE δ s

theorem scV_nonneg {δ μ : ℝ} (hμ : 0 ≤ μ) (n : ℤ) (s : ℝ) : 0 ≤ scV δ μ n s := by
  unfold scV; have := capE_pos δ s; positivity

theorem scV_add (δ μ μ' : ℝ) (n : ℤ) (s : ℝ) :
    scV δ μ' n s = scV δ μ n s + 4 * (μ' - μ) * capE δ s := by
  unfold scV; ring

theorem capE_bound' {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |capE δ t| ≤ C * Real.exp (2 * t) := by
  obtain ⟨C, hC⟩ := capE_bound hδ
  refine ⟨max C 0, le_max_right _ _, fun t => (hC t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **The decaying scalar cap mode solution** of mode `n`. -/
theorem scMode_exists {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    ∃ v v' : ℝ → ℝ, IsTipSol |(n : ℝ)| (scV δ μ n) v v' := by
  obtain ⟨C, hC0, hC⟩ := capE_bound' hδ
  have hq : Continuous fun t => 4 * μ * capE δ t := continuous_const.mul (capE_continuous hδ)
  have hqC : ∀ t, |4 * μ * capE δ t| ≤ 4 * μ * C * Real.exp (2 * t) := fun t => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * μ), mul_assoc (4 * μ) C]
    exact mul_le_mul_of_nonneg_left (hC t) (by positivity)
  obtain ⟨v, v', hv, hv', htip, hnorm⟩ :=
    decaying_solution_exists (abs_nonneg (n : ℝ)) hq (by positivity) hqC
  have hV : ∀ s, (|(n : ℝ)| ^ 2 + 4 * μ * capE δ s) = scV δ μ n s := fun s => by
    rw [scV, sq_abs]
  simp_rw [hV] at hv'
  exact ⟨v, v', ⟨hv, hv', htip, hnorm,
    ne_zero_of_potential_nonneg hv hv' (scV_nonneg hμ n) htip hnorm⟩⟩

/-- The chosen scalar mode solution. -/
def scU {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) : ℝ → ℝ :=
  Classical.choose (scMode_exists hδ hμ n)

/-- Its derivative. -/
def scU' {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (scMode_exists hδ hμ n))

theorem scU_isTipSol {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    IsTipSol |(n : ℝ)| (scV δ μ n) (scU hδ hμ n) (scU' hδ hμ n) :=
  Classical.choose_spec (Classical.choose_spec (scMode_exists hδ hμ n))

theorem scU_isTipSol' {δ μ' : ℝ} (hδ : 0 < δ) (hμ' : 0 ≤ μ') (μ : ℝ) (n : ℤ) :
    IsTipSol |(n : ℝ)| (fun s => scV δ μ n s + 4 * (μ' - μ) * capE δ s)
      (scU hδ hμ' n) (scU' hδ hμ' n) := by
  have e : (fun s => scV δ μ n s + 4 * (μ' - μ) * capE δ s) = scV δ μ' n :=
    funext fun s => (scV_add δ μ μ' n s).symm
  rw [e]; exact scU_isTipSol hδ hμ' n

/-- A tip solution with `V ≥ 0` has `v v' ≥ 0` everywhere. -/
theorem tipSol_mul_deriv_nonneg {a : ℝ} {V v v' : ℝ → ℝ} (h : IsTipSol a V v v')
    (hV : ∀ s, 0 ≤ V s) (s : ℝ) : 0 ≤ v s * v' s := by
  have hP : ∀ s, HasDerivAt (fun s => v s * v' s) (v' s ^ 2 + V s * v s ^ 2) s := fun s => by
    convert (h.hv s).mul (h.hv' s) using 1; ring
  have hPmono : Monotone (fun s => v s * v' s) :=
    monotone_of_deriv_nonneg (fun s => (hP s).differentiableAt) fun s => by
      rw [(hP s).deriv]; nlinarith [hV s, sq_nonneg (v' s), sq_nonneg (v s)]
  by_contra hneg
  push_neg at hneg
  obtain ⟨t, ht1, ht2⟩ :=
    ((h.htip.eventually (lt_mem_nhds hneg)).and (eventually_le_atBot s)).exists
  exact absurd (hPmono ht2) (not_le.mpr ht1)

/-! ### The Robin datum -/

/-- **The Robin datum of the scalar cap mode solutions** at `S₀ = log(√2 δ)` (`0` for `μ < 0`). -/
def scRobin {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : ℝ :=
  if h : 0 ≤ μ then scU' hδ h n (capS₀ δ) / scU hδ h n (capS₀ δ) else 0

theorem scRobin_eq {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    scRobin hδ μ n = scU' hδ hμ n (capS₀ δ) / scU hδ hμ n (capS₀ δ) := by
  rw [scRobin, dif_pos hμ]

theorem scRobin_nonneg {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : 0 ≤ scRobin hδ μ n := by
  by_cases hμ : 0 ≤ μ
  · rw [scRobin_eq hδ hμ]
    have h := scU_isTipSol hδ hμ n
    have h1 := tipSol_mul_deriv_nonneg h (scV_nonneg hμ n) (capS₀ δ)
    have hne := h.hne (capS₀ δ)
    have e : scU' hδ hμ n (capS₀ δ) / scU hδ hμ n (capS₀ δ) =
        (scU hδ hμ n (capS₀ δ) * scU' hδ hμ n (capS₀ δ)) / scU hδ hμ n (capS₀ δ) ^ 2 := by
      field_simp
    rw [e]; positivity
  · rw [scRobin, dif_neg hμ]

/-- On the flat cylinder (`capTau δ s ≥ 2`) the scalar mode equation is `u'' = κₙ² u`. -/
theorem scV_flat {δ : ℝ} (hδ : 0 < δ) {μ s : ℝ} (hμ : 0 ≤ μ) (h : 2 ≤ capTau δ s) (n : ℤ) :
    scV δ μ n s = collarKappa (n : ℝ) μ ^ 2 := by
  rw [scV, capE, capPhi_cyl hδ h, collarKappa_sq _ hμ]; simp

/-- **The cut-circle DtN of the scalar cap disk** (cut `S ≥ S₀` on the flat cylinder, `μ > 0`):
`u'(S)/u(S) = capDtN κₙ (S − S₀) (scRobin hδ μ n)`. -/
theorem scCut_dtN_eq {δ μ S : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hS : capS₀ δ ≤ S) (n : ℤ) :
    scU' hδ hμ.le n S / scU hδ hμ.le n S =
      capDtN (collarKappa (n : ℝ) μ) (S - capS₀ δ) (scRobin hδ μ n) := by
  have h := scU_isTipSol hδ hμ.le n
  set u := scU hδ hμ.le n
  set u' := scU' hδ hμ.le n
  set S₀ := capS₀ δ
  have hκ := collarKappa_pos (n : ℝ) hμ
  have hcyl : 2 ≤ capTau δ S₀ := (capTau_log_sqrt_two_mul hδ).ge
  have hmem : ∀ t ∈ Icc (0 : ℝ) (S - S₀), S₀ ≤ S - t := fun t ht => by linarith [ht.2]
  have hU : ∀ t ∈ Icc (0 : ℝ) (S - S₀), HasDerivAt (fun t => u (S - t)) (-u' (S - t)) t := by
    intro t _
    have h1 := (h.hv (S - t)).comp t ((hasDerivAt_id t).const_sub S)
    simpa using h1
  have hU' : ∀ t ∈ Icc (0 : ℝ) (S - S₀), HasDerivAt (fun t => -u' (S - t))
      (collarKappa (n : ℝ) μ ^ 2 * u (S - t)) t := by
    intro t ht
    have h1 := ((h.hv' (S - t)).comp t ((hasDerivAt_id t).const_sub S)).neg
    rw [scV_flat hδ hμ.le (hcyl.trans (capTau_mono (hmem t ht))) n] at h1
    simpa using h1
  have hrob : 0 ≤ scRobin hδ μ n := scRobin_nonneg hδ μ n
  have hb : scRobin hδ μ n = u' S₀ / u S₀ := scRobin_eq hδ hμ.le n
  have hne₀ := h.hne S₀
  have hneS := h.hne S
  have hc := capDtN_mul_of_ode hκ (by linarith) hrob hU hU'
    (by simp only [sub_sub_cancel, neg_mul]; rw [hb]; field_simp)
  simp only [sub_zero, neg_neg] at hc
  rw [← hc]
  field_simp

/-! ### The `μ`-derivative of the Robin datum -/

/-- The normalized scalar mode solution `r_μ(t) = u_μ(t)/u_μ(S₀)` (`0` for `μ < 0`). -/
def scR {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  if h : 0 ≤ μ then scU hδ h n t / scU hδ h n (capS₀ δ) else 0

/-- **The `μ`-derivative of the scalar Robin datum**: `4 ∫_{-∞}^{S₀} e^{2φ} r_μ²`. -/
def scRobinDeriv {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : ℝ :=
  4 * ∫ t in Iic (capS₀ δ), capE δ t * scR hδ μ n t ^ 2

theorem scR_eq {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) (t : ℝ) :
    scR hδ μ n t = scU hδ hμ n t / scU hδ hμ n (capS₀ δ) := by
  rw [scR, dif_pos hμ]

theorem scR_nonneg {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) (t : ℝ) : 0 ≤ scR hδ μ n t := by
  by_cases hμ : 0 ≤ μ
  · rw [scR_eq hδ hμ]; exact ((scU_isTipSol hδ hμ n).div_pos _ _).le
  · rw [scR, dif_neg hμ]

theorem scR_pos {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) (t : ℝ) : 0 < scR hδ μ n t := by
  rw [scR_eq hδ hμ]; exact (scU_isTipSol hδ hμ n).div_pos _ _

theorem scR_le_one {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) {t : ℝ} (ht : t ≤ capS₀ δ) :
    scR hδ μ n t ≤ 1 := by
  by_cases hμ : 0 ≤ μ
  · rw [scR_eq hδ hμ]; exact (scU_isTipSol hδ hμ n).div_le_one (scV_nonneg hμ n) ht
  · rw [scR, dif_neg hμ]; norm_num

theorem scR_continuous {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) : Continuous (scR hδ μ n) := by
  by_cases hμ : 0 ≤ μ
  · have e : scR hδ μ n = fun t => scU hδ hμ n t / scU hδ hμ n (capS₀ δ) :=
      funext (scR_eq hδ hμ n)
    rw [e]; exact (scU_isTipSol hδ hμ n).continuous.div_const _
  · have e : scR hδ μ n = fun _ => 0 := funext fun t => by rw [scR, dif_neg hμ]
    rw [e]; exact continuous_const

/-- **The difference formula**: `b(μ') − b(μ) = 4(μ' − μ) ∫_{-∞}^{S₀} e^{2φ} r_μ r_{μ'}`. -/
theorem scRobin_sub {δ μ μ' : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') (n : ℤ) :
    scRobin hδ μ' n - scRobin hδ μ n =
      4 * (μ' - μ) * ∫ t in Iic (capS₀ δ), capE δ t * (scR hδ μ n t * scR hδ μ' n t) := by
  obtain ⟨C, hC⟩ := capE_bound hδ
  have hv := scU_isTipSol hδ hμ n
  have hw := scU_isTipSol' hδ hμ' μ n
  have hW := wronskian_eq_integral (capE_continuous hδ) hC (scV_nonneg hμ n)
    (fun s => by rw [← scV_add]; exact scV_nonneg hμ' n s) hv hw (capS₀ δ)
  have hvS := hv.hne (capS₀ δ)
  have hwS := hw.hne (capS₀ δ)
  have e : ∀ t, capE δ t * (scR hδ μ n t * scR hδ μ' n t) =
      capE δ t * (scU hδ hμ n t * scU hδ hμ' n t) /
        (scU hδ hμ n (capS₀ δ) * scU hδ hμ' n (capS₀ δ)) := fun t => by
    rw [scR_eq hδ hμ, scR_eq hδ hμ']; field_simp
  simp_rw [e]
  rw [integral_div, scRobin_eq hδ hμ, scRobin_eq hδ hμ', ← mul_div_assoc, ← hW]
  field_simp

/-- The ratio `r_{μ'}(t) → r_μ(t)` as `μ' → μ` (`μ > 0`, `t ≤ S₀`). -/
theorem tendsto_scR {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (n : ℤ) {t : ℝ} (ht : t ≤ capS₀ δ) :
    Tendsto (fun y => scR hδ y n t) (𝓝 μ) (𝓝 (scR hδ μ n t)) := by
  obtain ⟨C, hC⟩ := capE_bound hδ
  set M := ∫ x in Iic (capS₀ δ), capE δ x
  have hpos : ∀ᶠ y in 𝓝 μ, 0 ≤ y := (lt_mem_nhds hμ).mono fun y hy => hy.le
  have hlog : ∀ y, 0 ≤ y →
      |Real.log (scR hδ y n t) - Real.log (scR hδ μ n t)| ≤
        |4 * (y - μ)| * M * (capS₀ δ - t) := by
    intro y hy
    have hv := scU_isTipSol hδ hμ.le n
    have hw := scU_isTipSol' hδ hy μ n
    have h := abs_log_ratio_le (capE_continuous hδ) hC (fun t => (capE_pos δ t).le)
      (scV_nonneg hμ.le n) (fun s => by rw [← scV_add]; exact scV_nonneg hy n s)
      hv hw ht
    rw [← Real.log_div (scR_pos hδ hy n t).ne' (scR_pos hδ hμ.le n t).ne',
      scR_eq hδ hy, scR_eq hδ hμ.le]
    convert h using 3
    have := hv.hne t; have := hv.hne (capS₀ δ); have := hw.hne t; have := hw.hne (capS₀ δ)
    field_simp
  have hlim : Tendsto (fun y => Real.log (scR hδ y n t)) (𝓝 μ)
      (𝓝 (Real.log (scR hδ μ n t))) := by
    have hb : Tendsto (fun y => |4 * (y - μ)| * M * (capS₀ δ - t)) (𝓝 μ) (𝓝 0) := by
      have : Continuous fun y : ℝ => |4 * (y - μ)| * M * (capS₀ δ - t) := by fun_prop
      simpa using this.tendsto μ
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ hb)
    filter_upwards [hpos] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact hlog y hy
  have h := (Real.continuous_exp.tendsto _).comp hlim
  rw [Function.comp_def, Real.exp_log (scR_pos hδ hμ.le n t)] at h
  refine h.congr' ?_
  filter_upwards [hpos] with y hy
  exact Real.exp_log (scR_pos hδ hy n t)

/-- **`∂μ scRobin = scRobinDeriv`** for `μ > 0`. -/
theorem scRobin_hasDerivAt {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (n : ℤ) :
    HasDerivAt (fun m => scRobin hδ m n) (scRobinDeriv hδ μ n) μ := by
  rw [hasDerivAt_iff_tendsto_slope]
  let S := capS₀ δ
  set F : ℝ → ℝ → ℝ := fun y t => 4 * (capE δ t * (scR hδ μ n t * scR hδ y n t))
  have hpos : ∀ᶠ y in 𝓝[≠] μ, 0 ≤ y :=
    nhdsWithin_le_nhds ((lt_mem_nhds hμ).mono fun y hy => hy.le)
  have hslope : ∀ᶠ y in 𝓝[≠] μ, slope (fun m => scRobin hδ m n) μ y =
      ∫ t in Iic S, F y t := by
    filter_upwards [hpos, self_mem_nhdsWithin] with y hy hne
    rw [slope_def_field, scRobin_sub hδ hμ.le hy, integral_const_mul]
    show _ = 4 * ∫ t in Iic (capS₀ δ), _
    have : y - μ ≠ 0 := sub_ne_zero.mpr hne
    field_simp
  have hlim : Tendsto (fun y => ∫ t in Iic S, F y t) (𝓝[≠] μ)
      (𝓝 (∫ t in Iic S, 4 * (capE δ t * (scR hδ μ n t * scR hδ μ n t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 4 * capE δ t)
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      ((capE_integrableOn hδ S).const_mul 4) ?_
    · exact (continuous_const.mul ((capE_continuous hδ).mul
        ((scR_continuous hδ μ n).mul (scR_continuous hδ y n)))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      have ht' : t ≤ S := ht
      have h1 := scR_nonneg hδ μ n t
      have h2 := scR_nonneg hδ y n t
      have h3 := scR_le_one hδ μ n ht'
      have h4 := scR_le_one hδ y n ht'
      have hE := capE_pos δ t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : scR hδ μ n t * scR hδ y n t ≤ 1 := by nlinarith
      nlinarith
    · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
      exact (((tendsto_scR hδ hμ n ht).const_mul (scR hδ μ n t)).const_mul
        (capE δ t)).const_mul 4 |>.mono_left nhdsWithin_le_nhds
  have hval : (∫ t in Iic S, 4 * (capE δ t * (scR hδ μ n t * scR hδ μ n t))) =
      scRobinDeriv hδ μ n := by
    rw [scRobinDeriv, integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; ring
  rw [hval] at hlim
  exact hlim.congr' (hslope.mono fun y hy => hy.symm)

theorem scRobinDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) :
    0 ≤ scRobinDeriv hδ μ n :=
  mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Iic fun t _ =>
    mul_nonneg (capE_pos δ t).le (sq_nonneg _))

theorem scRobinDeriv_le {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) (n : ℤ) :
    scRobinDeriv hδ μ n ≤ 4 * ∫ t in Iic (capS₀ δ), capE δ t := by
  rw [scRobinDeriv]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ (capE_integrableOn hδ _)
    measurableSet_Iic fun t ht => ?_) (by norm_num)
  · refine Integrable.mono' (capE_integrableOn hδ _)
      ((capE_continuous hδ).mul ((scR_continuous hδ μ n).pow 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := scR_nonneg hδ μ n t
    have h3 := scR_le_one hδ μ n (t := t) ht
    have hE := capE_pos δ t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : scR hδ μ n t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have h1 := scR_nonneg hδ μ n t
    have h3 := scR_le_one hδ μ n (t := t) ht
    have hE := capE_pos δ t
    have : scR hδ μ n t ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- **`|∂μ b| ≤ D κₙ(μ)`** off the constants, with the `δ`-uniform `D = capRobinConst 1`. -/
theorem scRobin_deriv_le {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) {n : ℤ} (hn : n ≠ 0) :
    |scRobinDeriv hδ μ n| ≤ capRobinConst 1 * collarKappa (n : ℝ) μ := by
  rw [abs_of_nonneg (scRobinDeriv_nonneg hδ μ n), ← capRobinConst_eq_one hδ]
  have h1 := scRobinDeriv_le hδ μ n
  have hκ := one_le_collarKappa_of_ne hn hμ
  have hM : 0 ≤ ∫ t in Iic (capS₀ δ), capE δ t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => (capE_pos δ t).le
  rw [capRobinConst]
  nlinarith

/-- **The Robin hypotheses of `ScalarCapModeOp` for the scalar cap Robin data.** -/
theorem scRobin_hyps {δ : ℝ} (hδ : 0 < δ) :
    ScRobinHyps (fun μ => scRobin hδ μ) (fun μ => scRobinDeriv hδ μ) (capRobinConst 1) where
  deriv _ hy n := scRobin_hasDerivAt hδ hy n
  nonneg y _ n := scRobin_nonneg hδ y n
  bound _ hy _ hn := scRobin_deriv_le hδ hy.le hn

theorem capRobinConst_one_nonneg : 0 ≤ capRobinConst 1 := capRobinConst_nonneg 1

end ArithCoh.Jorgenson.JoLu.ScalarCapMode
