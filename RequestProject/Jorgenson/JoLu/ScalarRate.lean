module

public import RequestProject.Jorgenson.JoLu.ScalarCapModeOp

/-!
# R-inf: the full large-`λ` rate of the twist-`0` annulus against the cap inner DtN

For `μ ≥ 1` every mode, including the constants `n = 0`, has `κₙ = √(n² + 4μ) ≥ √(4μ) ≥ 2`, so
the annulus blocks (`κ coth κL`, `−κ csch κL`) and the cap blocks (`capDtN κ T b`) are
exponentially close to the half-cylinder block `κ` **on every mode**, uniformly in `n`:

* `abs_annulus_sub_halfCyl_entry_le`: `|annulusOpEntry 0 μ L i j n − halfCylEntry 0 μ i j n| ≤
  2 √(4μ) e^{−√(4μ)}` (`L ≥ 1`, `μ ≥ 1`);
* `abs_scErrEntry_le_full`: `|scErrEntry T μ b₁ b₂ i j n| ≤ √(4μ) e^{−√(4μ)}` (`T ≥ 1`, `b ≥ 0`;
  the off-diagonal entries vanish since both operators are mode-diagonal, and the half-cylinder
  is conjugation-invariant since `scFibreIso` only relabels modes `n ↦ ±n`);
* **`norm_annulus_sub_conj_scInnerDtN_le`**: for `μ ≥ 1`,
  `‖2π annulusDtNOp 0 μ L − U N_cap(μ) U⁻¹‖ ≤ 24 π √(4μ) e^{−√(4μ)}` (full operator norm);
* **`tendsto_rate_of_scInnerDtN`**: hence `λ² ‖2π annulusDtNOp 0 λ L − U N(λ) U⁻¹‖ → 0` for any
  family `N` identified with the cap inner DtN on `(0, ∞)`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarCapMode

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarRate

/-- `√(4μ) ≤ κₙ(μ)` for every mode. -/
theorem sqrt_le_collarKappa (ν μ : ℝ) : Real.sqrt (4 * μ) ≤ collarKappa ν μ :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν])

theorem two_le_sqrt_four_mul {μ : ℝ} (hμ : 1 ≤ μ) : 2 ≤ Real.sqrt (4 * μ) := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `κ e^{−κ L} ≤ s e^{−s}` for `κ ≥ s = √(4μ) ≥ 2`, `L ≥ 1`. -/
theorem mul_exp_le_profile {μ κ L : ℝ} (hμ : 1 ≤ μ) (hL : 1 ≤ L)
    (hκ : Real.sqrt (4 * μ) ≤ κ) :
    κ * Real.exp (-κ * L) ≤ Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ)) := by
  have hs := two_le_sqrt_four_mul hμ
  have h1 := mul_exp_neg_le_of_le (L := L) (by linarith : 0 < Real.sqrt (4 * μ))
    (by nlinarith) hκ
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (by linarith))

/-! ### The annulus entries -/

theorem abs_annulus_sub_halfCyl_entry_le {μ L : ℝ} (hμ : 1 ≤ μ) (hL : 1 ≤ L) (i j : Fin 2)
    (n : ℤ) :
    |annulusOpEntry 0 μ L i j n - halfCylEntry 0 μ i j n| ≤
      2 * (Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ))) := by
  rw [annulusOpEntry_sub_halfCylEntry, add_zero]
  set κ := collarKappa (n : ℝ) μ
  have hκs : Real.sqrt (4 * μ) ≤ κ := sqrt_le_collarKappa _ _
  have hs := two_le_sqrt_four_mul hμ
  have hκ : 0 < κ := by linarith
  have hκL : 1 ≤ κ * L := by nlinarith
  have hN := norm_annulusDtN_sub_le hκ hκL
  have hw : 1 ≤ traceWeight (n : ℝ) := le_max_left _ _
  set X := annulusDtN κ L - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hij : |X i j| ≤ ∑ i, ∑ j, |X i j| := by
    have h1 : |X i j| ≤ ∑ j', |X i j'| :=
      Finset.single_le_sum (f := fun j' => |X i j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |X i j'| ≤ ∑ i', ∑ j', |X i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |X i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < traceWeight (n : ℝ)), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h3 := div_le_self (by positivity : (0 : ℝ) ≤ 1 / 4 * |X i j|) hw
  have h4 := mul_exp_le_profile hμ hL hκs
  linarith

/-! ### The cap entries -/

theorem abs_quarter_err_le_full {μ T : ℝ} (hμ : 1 ≤ μ) (hT : 1 ≤ T) (n : ℤ) {b : ℝ}
    (hb : 0 ≤ b) :
    |1 / 4 * (collarKappa (n : ℝ) μ - capDtN (collarKappa (n : ℝ) μ) T b) / traceWeight (n : ℝ)| ≤
      Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ)) := by
  set κ := collarKappa (n : ℝ) μ
  have hκs : Real.sqrt (4 * μ) ≤ κ := sqrt_le_collarKappa _ _
  have hs := two_le_sqrt_four_mul hμ
  have hκ : 0 < κ := by linarith
  have hC := abs_capDtN_sub_le (T := T) hκ (by nlinarith) hb
  have hw1 : 1 ≤ traceWeight (n : ℝ) := le_max_left _ _
  rw [abs_div, abs_of_pos (traceWeight_pos _), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_sub_comm]
  have h1 := div_le_self (by positivity : (0 : ℝ) ≤ 1 / 4 * |capDtN κ T b - κ|) hw1
  have h2 := mul_exp_le_profile (L := 2 * T) hμ (by linarith) hκs
  rw [show -κ * (2 * T) = -2 * κ * T by ring] at h2
  linarith

theorem abs_scErrEntry_le_full {μ T : ℝ} (hμ : 1 ≤ μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) (i j : Fin 2) (n : ℤ) :
    |scErrEntry T μ b₁ b₂ i j n| ≤ Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ)) := by
  have h0 : 0 ≤ Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta]; rw [scErrEntry_00]; exact abs_quarter_err_le_full hμ hT n (hb₂ _)
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [scErrEntry_01, abs_zero]; exact h0
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [scErrEntry_10, abs_zero]; exact h0
  · simp only [Fin.mk_one]; rw [scErrEntry_11]; exact abs_quarter_err_le_full hμ hT n (hb₁ _)

/-! ### The full operator-norm bound -/

section Abstract

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

theorem norm_smul_sub_le {c : ℝ} (hc : 0 ≤ c) (A H W : B →L[ℝ] B) :
    ‖c • A - W‖ ≤ c * ‖A - H‖ + ‖c • H - W‖ := by
  have e : c • A - W = c • (A - H) + (c • H - W) := by rw [smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

theorem norm_smul_clm {c : ℝ} (hc : 0 ≤ c) (X : B →L[ℝ] B) : ‖c • X‖ = c * ‖X‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

theorem norm_nonneg_clm (X : B →L[ℝ] B) : 0 ≤ ‖X‖ := norm_nonneg _

end Abstract

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The full (all modes) exponential bound** for `μ ≥ 1`, `L, T ≥ 1`, Robin data `b ≥ 0`:
`‖2π annulusDtNOp 0 μ L − U N_cap(μ) U⁻¹‖ ≤ 24 π √(4μ) e^{−√(4μ)}`. -/
theorem norm_annulus_sub_conj_scInnerDtN_le {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ L T : ℝ} (hμ : 1 ≤ μ) (hL : 1 ≤ L) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    ‖(2 * π) • annulusDtNOp 0 μ L - conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂)‖ ≤
      24 * π * (Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ))) := by
  have hμ0 : 0 < μ := by linarith
  have hL0 : 0 < L := by linarith
  set E := Real.sqrt (4 * μ) * Real.exp (-Real.sqrt (4 * μ))
  have hA := fun i j n => abs_annulusOpEntry_le 0 hμ0 hL0 i j n
  have hH := fun i j n => abs_halfCylEntry_le' 0 hμ0.le i j n
  have hsplit := norm_smul_sub_le (B := TwoCircleTraceSpace) Real.two_pi_pos.le
    (annulusDtNOp 0 μ L) (modeBlockOp (halfCylEntry 0 μ))
    (conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂))
  rw [halfCyl_sub_conj_scInnerDtN_eq hp hq hμ0 hT hb₁ hb₂, annulusDtNOp_eq_modeBlockOp,
    ← modeBlockOp_sub' hA hH, norm_smul_clm (B := TwoCircleTraceSpace) Real.two_pi_pos.le] at hsplit
  rw [annulusDtNOp_eq_modeBlockOp]
  have h1 : ‖modeBlockOp (annulusOpEntry 0 μ L - halfCylEntry 0 μ)‖ ≤ 4 * (2 * E) :=
    norm_modeBlockOp_le fun i j n => by
      simpa only [Pi.sub_apply] using abs_annulus_sub_halfCyl_entry_le hμ hL i j n
  have h2 : ‖modeBlockOp (scErrEntry T μ b₁ b₂)‖ ≤ 4 * E :=
    norm_modeBlockOp_le (abs_scErrEntry_le_full hμ hT hb₁ hb₂)
  have hπ := Real.pi_pos
  nlinarith

/-! ### The rate -/

/-- `λ² √(4λ) e^{−√(4λ)} → 0`. -/
theorem tendsto_sq_mul_profile :
    Tendsto (fun t : ℝ => t ^ 2 * (Real.sqrt (4 * t) * Real.exp (-Real.sqrt (4 * t)))) atTop
      (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => Real.sqrt (4 * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hs).const_mul (1 / 16)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e : Real.sqrt (4 * t) ^ 2 = 4 * t := Real.sq_sqrt (by linarith)
  simp only [Function.comp_apply]
  have : t ^ 2 = (Real.sqrt (4 * t) ^ 2) ^ 2 / 16 := by rw [e]; ring
  rw [this]
  ring

set_option synthInstance.maxHeartbeats 400000 in
/-- **R-inf for a family identified with the cap inner DtN**: for `L, T ≥ 1`, Robin data
`b ≥ 0` and `N μ = scInnerDtN T μ (b₁ μ) (b₂ μ)` on `(0, ∞)`,
`λ² ‖2π annulusDtNOp 0 λ L − U N(λ) U⁻¹‖ → 0`, `U = scFibreIso p q`. -/
theorem tendsto_rate_of_scInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    {L T : ℝ} (hL : 1 ≤ L) (hT : 1 ≤ T) {N : ℝ → TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace}
    {b₁ b₂ : ℝ → ℤ → ℝ} (hb₁ : ∀ y, 0 < y → ∀ n, 0 ≤ b₁ y n)
    (hb₂ : ∀ y, 0 < y → ∀ n, 0 ≤ b₂ y n)
    (hId : ∀ μ, 0 < μ → N μ = scInnerDtN T μ (b₁ μ) (b₂ μ)) :
    Tendsto (fun t => t ^ 2 * ‖(2 * π) • annulusDtNOp 0 t L - conjL (scFibreIso hp hq) (N t)‖)
      atTop (𝓝 0) := by
  have h := tendsto_sq_mul_profile.const_mul (24 * π)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun t => mul_nonneg (sq_nonneg t)
      (norm_nonneg_clm (B := TwoCircleTraceSpace) _)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    rw [hId t ht0]
    have hb := norm_annulus_sub_conj_scInnerDtN_le hp hq ht hL hT (hb₁ t ht0) (hb₂ t ht0)
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
    linarith

end ArithCoh.Jorgenson.JoLu.ScalarRate
