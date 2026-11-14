module

public import RequestProject.Jorgenson.JoLu.ScalarCoerc
public import RequestProject.Jorgenson.JoLu.ScalarCapModeExist
public import RequestProject.Jorgenson.JoLu.ScalarCapDtNMode

/-!
# R3e, 4-mode constant block: the mode-wise neck defect

Mode-level estimates for the neck defect `⟪A ψ, ψ⟫ − ⟪F ψ, ψ⟫` between the twist-`0` annulus
block `A = annulusOpEntry 0 μ ℓ` and the twist-`0` cap pair in fibre coordinates
`F = scFibreEntry T μ b b`, and for the comparison of two cap pairs:

* `scalarModeTerm_le_exp`: `κₙ e^{−κₙ L} ≤ e^{−L}` off the constants (`L ≥ 1`);
* `abs_modeBF_le`: `|modeBF c n a b| ≤ (Σ |cᵢⱼ(n)|)(|a|² + |b|²)`;
* `hasSum_norm_sq_perp`: `‖Qφ‖² = Σ_{n ≠ 0} (|aₙ|² + |bₙ|²)`;
* the constant block of the annulus: `annulus_zero_modeBF_le` (`≤ μℓ(|a|²+|b|²) + |a−b|²/(4ℓ)`),
  `annulus_zero_modeBF_nonneg`;
* **`neck_mode_upper`**, **`neck_mode_lower`**: the defect is within
  `(2e^{−ℓ} + 4e^{−2T}) ‖Qψ‖²` of its constant block;
* `capDtN_nonneg`, `capDtN_le_kappa`, **`eventually_capDtN_zero_le`**: the cap mode-`0` entry
  `capDtN √(4λ) T (scRobin λ 0)` lies in `[0, √(4λ)]` for small `λ > 0`
  (`scRobin λ 0 ≤ 4λ ∫ capE`, `scRobin 0 0 = 0`);
* **`perp_coercive_all`**: `R = R_o + scInnerDtN`, `R_o ≥ 0`, conjugation-invariant `R` give
  `(π/4) ‖Qφ‖² ≤ ⟪Rφ, φ⟫` for **every** `φ` (not only on `C⊥`);
* **`scInnerDtN_sub_le`**: two cap pairs differ by at most
  `2π((e^{−2T} + e^{−2T'}) ‖Qφ‖² + ¼ capDtN(√(4λ), T', b'₀) (|a₀|² + |b₀|²))`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ComplexConjugate
open Set Filter Topology MeasureTheory
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.CapRobinDeriv
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarCapMode
open ArithCoh.Jorgenson.JoLu.ScalarCoerc

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarNeckDefect

/-! ### Elementary bounds -/

theorem mul_exp_neg_le_exp {x L : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L) :
    x * Real.exp (-x * L) ≤ Real.exp (-L) := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h2 : x * Real.exp (-x * L) ≤ Real.exp (x - 1) * Real.exp (-x * L) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  refine h2.trans (Real.exp_le_exp.2 ?_)
  nlinarith

theorem scalarModeTerm_le_exp {L μ : ℝ} (hL : 1 ≤ L) (hμ : 0 ≤ μ) (n : ℤ) :
    scalarModeTerm L μ n ≤ Real.exp (-L) := by
  unfold scalarModeTerm
  split_ifs with hn
  · exact (Real.exp_pos _).le
  · exact mul_exp_neg_le_exp (one_le_collarKappa_of_ne hn hμ) hL

theorem abs_modeBF_le (c : Fin 2 → Fin 2 → ℤ → ℝ) (n : ℤ) (a b : ℂ) :
    |modeBF c n a b| ≤ (|c 0 0 n| + |c 0 1 n| + |c 1 0 n| + |c 1 1 n|) *
      (Complex.normSq a + Complex.normSq b) := by
  have ha := Complex.normSq_eq_norm_sq a
  have hb := Complex.normSq_eq_norm_sq b
  have h1 : |(conj b * a).re| ≤ ‖a‖ * ‖b‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj, mul_comm]
  have h2 : |(conj a * b).re| ≤ ‖a‖ * ‖b‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_conj]
  have hna := norm_nonneg a
  have hnb := norm_nonneg b
  have hab : ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  unfold modeBF
  rw [ha, hb]
  have t1 : |c 0 0 n * ‖a‖ ^ 2| ≤ |c 0 0 n| * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖a‖)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  have t2 : |c 0 1 n * (conj b * a).re| ≤ |c 0 1 n| * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.trans hab) (abs_nonneg _)
  have t3 : |c 1 0 n * (conj a * b).re| ≤ |c 1 0 n| * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2.trans hab) (abs_nonneg _)
  have t4 : |c 1 1 n * ‖b‖ ^ 2| ≤ |c 1 1 n| * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b‖)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  have s1 := abs_add_le (c 0 0 n * ‖a‖ ^ 2 + c 0 1 n * (conj b * a).re +
    c 1 0 n * (conj a * b).re) (c 1 1 n * ‖b‖ ^ 2)
  have s2 := abs_add_le (c 0 0 n * ‖a‖ ^ 2 + c 0 1 n * (conj b * a).re)
    (c 1 0 n * (conj a * b).re)
  have s3 := abs_add_le (c 0 0 n * ‖a‖ ^ 2) (c 0 1 n * (conj b * a).re)
  nlinarith

theorem modeBF_sub (c d : Fin 2 → Fin 2 → ℤ → ℝ) (n : ℤ) (a b : ℂ) :
    modeBF c n a b - modeBF d n a b = modeBF (fun i j => c i j - d i j) n a b := by
  simp only [modeBF, Pi.sub_apply]; ring

theorem hasSum_norm_sq_perp (φ : TwoCircleTraceSpace) :
    HasSum (fun n => if n = 0 then (0 : ℝ) else
      Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n))
      (‖(1 - proj constFrame) φ‖ ^ 2) := by
  have h := hasSum_norm_sq ((1 - proj constFrame) φ)
  convert h using 1
  funext n
  rw [coeff_compl_proj_fst, coeff_compl_proj_snd]
  split_ifs <;> simp

theorem hasSum_ite_zero {f : ℤ → ℝ} {s : ℝ} (hf : HasSum f s) :
    HasSum (fun n => if n = 0 then 0 else f n) (s - f 0) := by
  have h := hf.update 0 0
  convert h using 1
  · funext k; simp only [Function.update_apply]
  · ring

theorem normSq_zero_le (φ : TwoCircleTraceSpace) :
    Complex.normSq (down φ.fst 0) + Complex.normSq (down φ.snd 0) ≤ ‖φ‖ ^ 2 :=
  le_hasSum (hasSum_norm_sq φ) 0 fun _ _ =>
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-! ### The constant block of the twist-`0` annulus -/

theorem annulusOpEntry_zero_mode (μ L : ℝ) (i j : Fin 2) :
    annulusOpEntry 0 μ L i j 0 = 1 / 4 * annulusDtN (collarKappa 0 μ) L i j := by
  rw [annulusOpEntry, spinAnnulusBlock_apply]; simp [traceWeight]

/-- The two entries of `annulusDtN κ L` in terms of `E = e^{−κL}`. -/
theorem annulus_quad_bounds {κ L X Z : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    0 ≤ (annulusDtN κ L 0 0 + annulusDtN κ L 0 1) * X - annulusDtN κ L 0 1 * Z ∧
      (annulusDtN κ L 0 0 + annulusDtN κ L 0 1) * X - annulusDtN κ L 0 1 * Z ≤
        κ ^ 2 * L * X + Z / L := by
  set E := Real.exp (-κ * L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 : Real.exp (-2 * κ * L) = E ^ 2 := exp_neg_two_mul κ L
  have h2' : Real.exp (-(2 * κ * L)) = E ^ 2 := by rw [← h2]; ring_nf
  have h1' : Real.exp (-(κ * L)) = E := by rw [hE]; ring_nf
  have hd : annulusDtN κ L 0 0 = κ * (1 + E ^ 2) / (1 - E ^ 2) := by
    simp [annulusDtN, h2']
  have ho : annulusDtN κ L 0 1 = -(2 * κ * E) / (1 - E ^ 2) := by
    simp [annulusDtN, h2', h1']
  have hden : 0 < 1 - E ^ 2 := by nlinarith
  have hsum : annulusDtN κ L 0 0 + annulusDtN κ L 0 1 = κ * (1 - E) / (1 + E) := by
    rw [hd, ho]
    have h1E : (1 + E) ≠ 0 := by linarith
    field_simp
    ring
  -- `0 ≤ d + o ≤ κ² L`
  have hs0 : 0 ≤ κ * (1 - E) / (1 + E) := div_nonneg (by nlinarith) (by linarith)
  have h1E : 1 - E ≤ κ * L := by
    have := Real.add_one_le_exp (-κ * L); rw [← hE] at this; linarith
  have hs1 : κ * (1 - E) / (1 + E) ≤ κ ^ 2 * L := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ κ ^ 2 * L * E := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1E hκ.le]
  -- `0 ≤ −o ≤ 1/L`
  have hx : 0 ≤ κ * L := by positivity
  have hsinh := Real.self_le_sinh_iff.2 hx
  rw [Real.sinh_eq] at hsinh
  have hEe : Real.exp (κ * L) * E = 1 := by rw [hE, ← Real.exp_add]; simp
  have hEm : Real.exp (-(κ * L)) = E := by rw [hE]; ring_nf
  rw [hEm] at hsinh
  have hkey : 2 * (κ * L) * E ≤ 1 - E ^ 2 := by nlinarith
  have ho0 : 0 ≤ (2 * κ * E) / (1 - E ^ 2) := by positivity
  have ho1 : (2 * κ * E) / (1 - E ^ 2) ≤ 1 / L := by
    rw [div_le_div_iff₀ hden hL]; nlinarith
  have hoe : -annulusDtN κ L 0 1 = (2 * κ * E) / (1 - E ^ 2) := by rw [ho, neg_div, neg_neg]
  rw [hsum]
  constructor
  · nlinarith [mul_nonneg hs0 hX, mul_nonneg ho0 hZ]
  · have e1 : κ * (1 - E) / (1 + E) * X ≤ κ ^ 2 * L * X := mul_le_mul_of_nonneg_right hs1 hX
    have e2 : (2 * κ * E) / (1 - E ^ 2) * Z ≤ Z / L := by
      rw [div_eq_mul_one_div Z L, mul_comm Z]; exact mul_le_mul_of_nonneg_right ho1 hZ
    nlinarith

theorem normSq_sub_eq (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq a + Complex.normSq b -
      ((conj b * a).re + (conj a * b).re) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

theorem annulus_zero_modeBF_eq {μ L : ℝ} (a b : ℂ) :
    modeBF (annulusOpEntry 0 μ L) 0 a b = 1 / 4 *
      ((annulusDtN (collarKappa 0 μ) L 0 0 + annulusDtN (collarKappa 0 μ) L 0 1) *
        (Complex.normSq a + Complex.normSq b) -
        annulusDtN (collarKappa 0 μ) L 0 1 * Complex.normSq (a - b)) := by
  rw [normSq_sub_eq]
  simp only [modeBF, annulusOpEntry_zero_mode]
  have h10 : annulusDtN (collarKappa 0 μ) L 1 0 = annulusDtN (collarKappa 0 μ) L 0 1 := by
    simp [annulusDtN]
  have h11 : annulusDtN (collarKappa 0 μ) L 1 1 = annulusDtN (collarKappa 0 μ) L 0 0 := by
    simp [annulusDtN]
  rw [h10, h11]
  ring

theorem collarKappa_zero_sq {μ : ℝ} (hμ : 0 ≤ μ) : collarKappa 0 μ ^ 2 = 4 * μ := by
  have := collarKappa_sq 0 hμ; simpa using this

theorem collarKappa_zero_pos {μ : ℝ} (hμ : 0 < μ) : 0 < collarKappa 0 μ := collarKappa_pos 0 hμ

theorem collarKappa_zero_eq (μ : ℝ) : collarKappa 0 μ = Real.sqrt (4 * μ) := by
  simp [collarKappa]

/-- **The constant block of the annulus**, upper bound. -/
theorem annulus_zero_modeBF_le {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (a b : ℂ) :
    modeBF (annulusOpEntry 0 μ L) 0 a b ≤
      μ * L * (Complex.normSq a + Complex.normSq b) + Complex.normSq (a - b) / (4 * L) := by
  rw [annulus_zero_modeBF_eq]
  have h := (annulus_quad_bounds (collarKappa_zero_pos hμ) hL
    (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b))
    (Complex.normSq_nonneg (a - b))).2
  rw [collarKappa_zero_sq hμ.le] at h
  have e : Complex.normSq (a - b) / (4 * L) = 1 / 4 * (Complex.normSq (a - b) / L) := by
    field_simp
  rw [e]
  nlinarith

theorem annulus_zero_modeBF_nonneg {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (a b : ℂ) :
    0 ≤ modeBF (annulusOpEntry 0 μ L) 0 a b := by
  rw [annulus_zero_modeBF_eq]
  have h := (annulus_quad_bounds (collarKappa_zero_pos hμ) hL
    (add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b))
    (Complex.normSq_nonneg (a - b))).1
  positivity

/-! ### Cap entries -/

theorem capDtN_nonneg {κ T b : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hb : 0 ≤ b) : 0 ≤ capDtN κ T b := by
  have hr := abs_capReflection_le (T := T) hκ hb
  have h1 : Real.exp (-2 * κ * T) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 := abs_le.1 (hr.trans h1.le)
  have h3 : |capReflection κ T b| < 1 := hr.trans_lt h1
  have h4 := abs_lt.1 h3
  unfold capDtN
  exact div_nonneg (mul_nonneg hκ.le (by linarith)) (by linarith)

theorem capDtN_le_kappa {κ T b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hbκ : b ≤ κ) :
    capDtN κ T b ≤ κ := by
  have hr0 : 0 ≤ capReflection κ T b := by
    unfold capReflection
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by linarith)
  unfold capDtN
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem scDiskEntry_zero (T μ : ℝ) (b : ℤ → ℝ) :
    scDiskEntry (scCutDtN T μ b) 0 = 1 / 4 * capDtN (collarKappa 0 μ) T (b 0) := by
  simp [scDiskEntry, scCutDtN, traceWeight]

theorem scDiskEntry_zero_nonneg {T μ : ℝ} (hμ : 0 < μ) (hT : 0 < T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) : 0 ≤ scDiskEntry (scCutDtN T μ b) 0 := by
  rw [scDiskEntry_zero]
  exact mul_nonneg (by norm_num) (capDtN_nonneg (collarKappa_zero_pos hμ) hT (hb 0))

theorem scFibreEntry_zero_modeBF (T μ : ℝ) (b : ℤ → ℝ) (a c : ℂ) :
    modeBF (scFibreEntry T μ b b) 0 a c =
      scDiskEntry (scCutDtN T μ b) 0 * (Complex.normSq a + Complex.normSq c) := by
  unfold scFibreEntry
  rw [modeBF_diagBlock]
  simp only [Function.comp_apply, Equiv.neg_apply, neg_zero]
  ring

/-- `|d_{T'}(n) − d_T(n)| ≤ e^{−2T} + e^{−2T'}` off the constants. -/
theorem abs_scDiskEntry_sub_le {μ T T' : ℝ} (hμ : 0 ≤ μ) (hT : 1 ≤ T) (hT' : 1 ≤ T')
    {b b' : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb' : ∀ n, 0 ≤ b' n) {n : ℤ} (hn : n ≠ 0) :
    |scDiskEntry (scCutDtN T' μ b') n - scDiskEntry (scCutDtN T μ b) n| ≤
      Real.exp (-(2 * T)) + Real.exp (-(2 * T')) := by
  have h1 := (abs_quarter_err_le hμ hT hn (hb n)).trans
    (scalarModeTerm_le_exp (by linarith) hμ n)
  have h2 := (abs_quarter_err_le hμ hT' hn (hb' n)).trans
    (scalarModeTerm_le_exp (by linarith) hμ n)
  have e : scDiskEntry (scCutDtN T' μ b') n - scDiskEntry (scCutDtN T μ b) n =
      1 / 4 * (collarKappa (n : ℝ) μ - capDtN (collarKappa (n : ℝ) μ) T (b n)) /
        traceWeight (n : ℝ) -
      1 / 4 * (collarKappa (n : ℝ) μ - capDtN (collarKappa (n : ℝ) μ) T' (b' n)) /
        traceWeight (n : ℝ) := by
    simp only [scDiskEntry, scCutDtN]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-! ### The neck defect, mode by mode -/

/-- **The (normalized) neck defect** `⟪A ψ, ψ⟫ − ⟪F ψ, ψ⟫` of the twist-`0` annulus of length
`ℓ` against the cap pair (cut length `T`, Robin data `b`) in fibre coordinates. -/
def neckModeDefect (μ ℓ T : ℝ) (b : ℤ → ℝ) (ψ : TwoCircleTraceSpace) : ℝ :=
  ⟪modeBlockOp (annulusOpEntry 0 μ ℓ) ψ, ψ⟫_ℝ - ⟪modeBlockOp (scFibreEntry T μ b b) ψ, ψ⟫_ℝ

/-- The relative error `ε(ℓ, T) = 2 e^{−ℓ} + 4 e^{−2T}` off the constants. -/
def neckEpsPerp (ℓ T : ℝ) : ℝ := 2 * Real.exp (-ℓ) + 4 * Real.exp (-(2 * T))

theorem neckEpsPerp_nonneg (ℓ T : ℝ) : 0 ≤ neckEpsPerp ℓ T := by
  unfold neckEpsPerp; positivity

theorem entry_sum_le {μ ℓ T : ℝ} (hμ : 0 ≤ μ) (hℓ : 1 ≤ ℓ) (hT : 1 ≤ T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) {n : ℤ} (hn : n ≠ 0) :
    |annulusOpEntry 0 μ ℓ 0 0 n - scFibreEntry T μ b b 0 0 n| +
      |annulusOpEntry 0 μ ℓ 0 1 n - scFibreEntry T μ b b 0 1 n| +
      |annulusOpEntry 0 μ ℓ 1 0 n - scFibreEntry T μ b b 1 0 n| +
      |annulusOpEntry 0 μ ℓ 1 1 n - scFibreEntry T μ b b 1 1 n| ≤ neckEpsPerp ℓ T := by
  have hA := sum_abs_perp_annulus_sub_halfCyl_le hμ hℓ n
  simp only [Fin.sum_univ_two, perpEntry, if_neg hn, Pi.sub_apply] at hA
  have hA' := (scalarModeTerm_le_exp hℓ hμ n)
  have hE : ∀ i j, |scErrEntry T μ b b i j n| ≤ Real.exp (-(2 * T)) := fun i j => by
    have h := abs_perp_scErrEntry_le hμ hT hb hb i j n
    rw [perpEntry, if_neg hn] at h
    exact h.trans (scalarModeTerm_le_exp (by linarith) hμ n)
  have hs : ∀ i j, |annulusOpEntry 0 μ ℓ i j n - scFibreEntry T μ b b i j n| ≤
      |annulusOpEntry 0 μ ℓ i j n - halfCylEntry 0 μ i j n| + |scErrEntry T μ b b i j n| :=
    fun i j => by
      have e : annulusOpEntry 0 μ ℓ i j n - scFibreEntry T μ b b i j n =
          (annulusOpEntry 0 μ ℓ i j n - halfCylEntry 0 μ i j n) + scErrEntry T μ b b i j n := by
        simp only [scErrEntry]; ring
      rw [e]; exact abs_add_le _ _
  have := hs 0 0; have := hs 0 1; have := hs 1 0; have := hs 1 1
  have := hE 0 0; have := hE 0 1; have := hE 1 0; have := hE 1 1
  unfold neckEpsPerp
  linarith

theorem hasSum_neckModeDefect {μ ℓ T : ℝ} (hμ : 0 < μ) (hℓ : 0 < ℓ) (hT : 1 ≤ T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (ψ : TwoCircleTraceSpace) :
    HasSum (fun n => modeBF (annulusOpEntry 0 μ ℓ) n (down ψ.fst n) (down ψ.snd n) -
      modeBF (scFibreEntry T μ b b) n (down ψ.fst n) (down ψ.snd n)) (neckModeDefect μ ℓ T b ψ) := by
  obtain ⟨K, hK⟩ := exists_abs_scFibreEntry_le hμ hT hb hb
  exact (hasSum_inner_modeBlockOp (abs_annulusOpEntry_zero_le hμ hℓ) ψ).sub
    (hasSum_inner_modeBlockOp hK ψ)

/-- The off-constant part of the defect is bounded by `ε ‖Qψ‖²`. -/
theorem abs_neckModeDefect_sub_zero_le {μ ℓ T : ℝ} (hμ : 0 < μ) (hℓ : 1 ≤ ℓ) (hT : 1 ≤ T)
    {b : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n) (ψ : TwoCircleTraceSpace) :
    |neckModeDefect μ ℓ T b ψ -
      (modeBF (annulusOpEntry 0 μ ℓ) 0 (down ψ.fst 0) (down ψ.snd 0) -
        modeBF (scFibreEntry T μ b b) 0 (down ψ.fst 0) (down ψ.snd 0))| ≤
      neckEpsPerp ℓ T * ‖(1 - proj constFrame) ψ‖ ^ 2 := by
  have hS := hasSum_ite_zero (hasSum_neckModeDefect (ℓ := ℓ) hμ (by linarith) hT hb ψ)
  have hN := (hasSum_norm_sq_perp ψ).mul_left (neckEpsPerp ℓ T)
  have hpt : ∀ n : ℤ, n ≠ 0 →
      |modeBF (annulusOpEntry 0 μ ℓ) n (down ψ.fst n) (down ψ.snd n) -
        modeBF (scFibreEntry T μ b b) n (down ψ.fst n) (down ψ.snd n)| ≤
      neckEpsPerp ℓ T * (Complex.normSq (down ψ.fst n) + Complex.normSq (down ψ.snd n)) := by
    intro n hn
    rw [modeBF_sub]
    refine (abs_modeBF_le _ n _ _).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
    exact entry_sum_le hμ.le hℓ hT hb hn
  rw [abs_le]
  constructor
  · have h := hasSum_le (f := fun n => -(neckEpsPerp ℓ T * (if n = 0 then (0 : ℝ) else
        Complex.normSq (down ψ.fst n) + Complex.normSq (down ψ.snd n))))
      (g := fun n => if n = 0 then 0 else
        (modeBF (annulusOpEntry 0 μ ℓ) n (down ψ.fst n) (down ψ.snd n) -
          modeBF (scFibreEntry T μ b b) n (down ψ.fst n) (down ψ.snd n)))
      (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [if_neg hn]; linarith [(abs_le.1 (hpt n hn)).1]) hN.neg hS
    linarith
  · have h := hasSum_le (g := fun n => neckEpsPerp ℓ T * (if n = 0 then (0 : ℝ) else
        Complex.normSq (down ψ.fst n) + Complex.normSq (down ψ.snd n)))
      (f := fun n => if n = 0 then 0 else
        (modeBF (annulusOpEntry 0 μ ℓ) n (down ψ.fst n) (down ψ.snd n) -
          modeBF (scFibreEntry T μ b b) n (down ψ.fst n) (down ψ.snd n)))
      (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [if_neg hn]; linarith [(abs_le.1 (hpt n hn)).2]) hS hN
    linarith

/-- **Upper bound of the neck defect.** -/
theorem neck_mode_upper {μ ℓ T : ℝ} (hμ : 0 < μ) (hℓ : 1 ≤ ℓ) (hT : 1 ≤ T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (ψ : TwoCircleTraceSpace) :
    neckModeDefect μ ℓ T b ψ ≤ neckEpsPerp ℓ T * ‖(1 - proj constFrame) ψ‖ ^ 2 +
      μ * ℓ * ‖ψ‖ ^ 2 + Complex.normSq (down ψ.fst 0 - down ψ.snd 0) / (4 * ℓ) := by
  have h1 := (abs_le.1 (abs_neckModeDefect_sub_zero_le hμ hℓ hT hb ψ)).2
  have h2 := annulus_zero_modeBF_le hμ (by linarith : (0 : ℝ) < ℓ) (down ψ.fst 0) (down ψ.snd 0)
  have h3 := scFibreEntry_zero_modeBF T μ b (down ψ.fst 0) (down ψ.snd 0)
  have h4 := scDiskEntry_zero_nonneg hμ (by linarith : (0 : ℝ) < T) hb (μ := μ)
  have h5 := normSq_zero_le ψ
  have h6 : 0 ≤ Complex.normSq (down ψ.fst 0) + Complex.normSq (down ψ.snd 0) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have h7 : μ * ℓ * (Complex.normSq (down ψ.fst 0) + Complex.normSq (down ψ.snd 0)) ≤
      μ * ℓ * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_left h5 (by nlinarith)
  nlinarith

/-- **Lower bound of the neck defect.** -/
theorem neck_mode_lower {μ ℓ T : ℝ} (hμ : 0 < μ) (hℓ : 1 ≤ ℓ) (hT : 1 ≤ T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (ψ : TwoCircleTraceSpace) :
    -(neckEpsPerp ℓ T * ‖(1 - proj constFrame) ψ‖ ^ 2) -
        1 / 4 * capDtN (collarKappa 0 μ) T (b 0) * ‖ψ‖ ^ 2 ≤ neckModeDefect μ ℓ T b ψ := by
  have h1 := (abs_le.1 (abs_neckModeDefect_sub_zero_le hμ hℓ hT hb ψ)).1
  have h2 := annulus_zero_modeBF_nonneg hμ (by linarith : (0 : ℝ) < ℓ) (down ψ.fst 0)
    (down ψ.snd 0)
  have h3 := scFibreEntry_zero_modeBF T μ b (down ψ.fst 0) (down ψ.snd 0)
  have h4 := scDiskEntry_zero_nonneg hμ (by linarith : (0 : ℝ) < T) hb (μ := μ)
  rw [scDiskEntry_zero] at h3 h4
  have h5 := normSq_zero_le ψ
  have h7 : 1 / 4 * capDtN (collarKappa 0 μ) T (b 0) *
      (Complex.normSq (down ψ.fst 0) + Complex.normSq (down ψ.snd 0)) ≤
      1 / 4 * capDtN (collarKappa 0 μ) T (b 0) * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_left h5 h4
  nlinarith

/-! ### The cap mode `0` as `λ → 0` -/

theorem scU'_zero_zero {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : scU' hδ (le_refl (0 : ℝ)) 0 s = 0 := by
  have h := scU_isTipSol hδ (le_refl (0 : ℝ)) 0
  have hV : ∀ s, scV δ 0 0 s = 0 := fun s => by simp [scV]
  have hd : ∀ s, HasDerivAt (scU' hδ (le_refl (0 : ℝ)) 0) 0 s := fun s => by
    have := h.hv' s; rwa [hV, zero_mul] at this
  have hc : ∀ s, scU' hδ (le_refl (0 : ℝ)) 0 s = scU' hδ (le_refl (0 : ℝ)) 0 0 := fun s =>
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
  have ht := ScalarCapDtN.tipSol_deriv_tendsto h (fun s => (hV s).ge)
  have ht' : Tendsto (scU' hδ (le_refl (0 : ℝ)) 0) atBot
      (𝓝 (scU' hδ (le_refl (0 : ℝ)) 0 0)) := by
    have e : scU' hδ (le_refl (0 : ℝ)) 0 = fun _ => scU' hδ (le_refl (0 : ℝ)) 0 0 := funext hc
    rw [e]; exact tendsto_const_nhds
  rw [hc s]
  exact tendsto_nhds_unique ht' ht

theorem scRobin_zero_zero {δ : ℝ} (hδ : 0 < δ) : scRobin hδ 0 0 = 0 := by
  rw [scRobin_eq hδ (le_refl 0), scU'_zero_zero, zero_div]

theorem scRobin_zero_le {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) :
    scRobin hδ μ 0 ≤ 4 * μ * ∫ t in Iic (capS₀ δ), capE δ t := by
  have h := scRobin_sub hδ (le_refl 0) hμ 0
  rw [scRobin_zero_zero, sub_zero, sub_zero] at h
  rw [h]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on ?_ (capE_integrableOn hδ _) measurableSet_Iic fun t ht => ?_
  · refine Integrable.mono' (capE_integrableOn hδ _)
      ((capE_continuous hδ).mul ((scR_continuous hδ 0 0).mul
        (scR_continuous hδ μ 0))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := scR_nonneg hδ 0 0 t
    have h2 := scR_nonneg hδ μ 0 t
    have h3 := scR_le_one hδ 0 0 (t := t) ht
    have h4 := scR_le_one hδ μ 0 (t := t) ht
    have hE := capE_pos δ t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : scR hδ 0 0 t * scR hδ μ 0 t ≤ 1 := by nlinarith
    nlinarith
  · have h1 := scR_nonneg hδ 0 0 t
    have h2 := scR_nonneg hδ μ 0 t
    have h3 := scR_le_one hδ 0 0 (t := t) ht
    have h4 := scR_le_one hδ μ 0 (t := t) ht
    have hE := capE_pos δ t
    have : scR hδ 0 0 t * scR hδ μ 0 t ≤ 1 := by nlinarith
    nlinarith

/-- **The cap mode-`0` entry vanishes as `λ → 0⁺`**: eventually
`0 ≤ capDtN √(4λ) T (scRobin λ 0) ≤ √(4λ)`. -/
theorem eventually_capDtN_zero_le {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 ≤ capDtN (collarKappa 0 lam) T (scRobin hδ lam 0) ∧
      capDtN (collarKappa 0 lam) T (scRobin hδ lam 0) ≤ Real.sqrt (4 * lam) := by
  set M := ∫ t in Iic (capS₀ δ), capE δ t
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Iic fun t _ => (capE_pos δ t).le
  have hc : Tendsto (fun lam : ℝ => Real.sqrt (4 * lam) * M) (𝓝 0) (𝓝 0) := by
    have : Continuous fun lam : ℝ => Real.sqrt (4 * lam) * M := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Real.sqrt (4 * lam) * M < 1 :=
    (hc.eventually (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
  have hκ := collarKappa_zero_pos hlam
  have hb0 := scRobin_nonneg hδ lam 0
  rw [collarKappa_zero_eq] at hκ ⊢
  refine ⟨capDtN_nonneg hκ hT hb0, capDtN_le_kappa hκ hb0 ?_⟩
  have h1 := scRobin_zero_le hδ hlam.le
  have hsq : Real.sqrt (4 * lam) ^ 2 = 4 * lam := Real.sq_sqrt (by positivity)
  have : 4 * lam * M = Real.sqrt (4 * lam) * (Real.sqrt (4 * lam) * M) := by
    rw [← mul_assoc, ← sq, hsq]
  have h2 : Real.sqrt (4 * lam) * (Real.sqrt (4 * lam) * M) ≤ Real.sqrt (4 * lam) := by
    nlinarith [Real.sqrt_nonneg (4 * lam)]
  linarith

/-! ### Coercivity off the constants, for every trace -/

theorem modeBlockOp_conj_lower_all {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) {k : ℝ}
    (hk : ∀ n : ℤ, n ≠ 0 → ∀ a b : ℂ,
      k * (Complex.normSq a + Complex.normSq b) ≤ modeBF c n a b + modeBF c (-n) a b)
    (h0 : ∀ a b : ℂ, 0 ≤ modeBF c 0 a b) (φ : TwoCircleTraceSpace) :
    k * ‖(1 - proj constFrame) φ‖ ^ 2 ≤
      ⟪modeBlockOp c φ, φ⟫_ℝ + ⟪modeBlockOp c (traceConj φ), traceConj φ⟫_ℝ := by
  have hA := hasSum_inner_modeBlockOp hc φ
  have hB := hasSum_inner_modeBlockOp hc (traceConj φ)
  have hB' : HasSum (fun n => modeBF c (-n) (down φ.fst n) (down φ.snd n))
      ⟪modeBlockOp c (traceConj φ), traceConj φ⟫_ℝ := by
    have := (Equiv.neg ℤ).hasSum_iff.2 hB
    refine this.congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, traceConj_fst_coeff, traceConj_snd_coeff,
      neg_neg, modeBF_conj]
  have hN := (hasSum_norm_sq_perp φ).mul_left k
  refine hasSum_le (fun n => ?_) hN (hA.add hB')
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, mul_zero, neg_zero]
    linarith [h0 (down φ.fst 0) (down φ.snd 0)]
  · simp only [if_neg hn]; exact hk n hn _ _

/-- **`(π/4) ‖Qφ‖² ≤ ⟪Rφ, φ⟫` for every trace** `φ`, for `R = R_o + scInnerDtN T μ b b` with
`R_o ≥ 0` and `⟪R Cφ, Cφ⟫ ≤ ⟪Rφ, φ⟫` (`T ≥ 1`, `b ≥ 0`). -/
theorem perp_coercive_all {R Ro : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace} {μ T : ℝ}
    (hμ : 0 < μ) (hT : 1 ≤ T) {b : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hR : R = Ro + scInnerDtN T μ b b)
    (hRo : ∀ ψ, 0 ≤ ⟪Ro ψ, ψ⟫_ℝ) (hC : ∀ φ, ⟪R (traceConj φ), traceConj φ⟫_ℝ ≤ ⟪R φ, φ⟫_ℝ)
    (φ : TwoCircleTraceSpace) : π / 4 * ‖(1 - proj constFrame) φ‖ ^ 2 ≤ ⟪R φ, φ⟫_ℝ := by
  obtain ⟨K, hK⟩ := exists_abs_scDiskEntry_le hμ hT hb
  have hc : ∀ i j n, |diagBlock (scDiskEntry (scCutDtN T μ b)) (scDiskEntry (scCutDtN T μ b))
      i j n| ≤ K := by
    intro i j n
    fin_cases i <;> fin_cases j <;> simp [diagBlock]
    · exact hK n
    · exact (abs_nonneg _).trans (hK 0)
    · exact (abs_nonneg _).trans (hK 0)
    · exact hK n
  have h0 := scDiskEntry_zero_nonneg hμ (by linarith : (0 : ℝ) < T) hb (μ := μ)
  have h := modeBlockOp_conj_lower_all hc (k := 1 / 4) (fun n hn a c => by
    rw [modeBF_diagBlock, modeBF_diagBlock]
    have e1 := scDiskEntry_add_neg_lower hμ hT hb hn
    have := Complex.normSq_nonneg a
    have := Complex.normSq_nonneg c
    nlinarith) (fun a c => by
      rw [modeBF_diagBlock]
      have := Complex.normSq_nonneg a
      have := Complex.normSq_nonneg c
      positivity) φ
  have h1 := hC φ
  have h3 := hRo φ
  have h4 := hRo (traceConj φ)
  rw [hR] at h1 ⊢
  simp only [ContinuousLinearMap.add_apply, inner_add_left] at h1 ⊢
  unfold scInnerDtN at h1 ⊢
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left] at h1 ⊢
  have hpi := Real.two_pi_pos
  nlinarith

/-! ### Two cap pairs -/

/-- **Comparison of two cap pairs** (cut lengths `T, T' ≥ 1`, Robin data `b, b' ≥ 0`). -/
theorem scInnerDtN_sub_le {μ T T' : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) (hT' : 1 ≤ T')
    {b b' : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb' : ∀ n, 0 ≤ b' n) (φ : TwoCircleTraceSpace) :
    ⟪scInnerDtN T' μ b' b' φ, φ⟫_ℝ - ⟪scInnerDtN T μ b b φ, φ⟫_ℝ ≤
      2 * π * ((Real.exp (-(2 * T)) + Real.exp (-(2 * T'))) * ‖(1 - proj constFrame) φ‖ ^ 2 +
        1 / 4 * capDtN (collarKappa 0 μ) T' (b' 0) * ‖φ‖ ^ 2) := by
  have hbd : ∀ {T : ℝ} {b : ℤ → ℝ}, 1 ≤ T → (∀ n, 0 ≤ b n) →
      HasSum (fun n => scDiskEntry (scCutDtN T μ b) n *
        (Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n)))
        ⟪modeBlockOp (diagBlock (scDiskEntry (scCutDtN T μ b)) (scDiskEntry (scCutDtN T μ b)))
          φ, φ⟫_ℝ := by
    intro T b hT hb
    obtain ⟨K, hK⟩ := exists_abs_scDiskEntry_le hμ hT hb
    have hc : ∀ i j n, |diagBlock (scDiskEntry (scCutDtN T μ b)) (scDiskEntry (scCutDtN T μ b))
        i j n| ≤ K := by
      intro i j n
      fin_cases i <;> fin_cases j <;> simp [diagBlock]
      · exact hK n
      · exact (abs_nonneg _).trans (hK 0)
      · exact (abs_nonneg _).trans (hK 0)
      · exact hK n
    refine (hasSum_inner_modeBlockOp hc φ).congr_fun fun n => ?_
    rw [modeBF_diagBlock]; ring
  have h1 := hbd hT hb
  have h2 := hbd hT' hb'
  set e := Real.exp (-(2 * T)) + Real.exp (-(2 * T'))
  set β := 1 / 4 * capDtN (collarKappa 0 μ) T' (b' 0)
  set X0 := Complex.normSq (down φ.fst 0) + Complex.normSq (down φ.snd 0)
  have hQ := (hasSum_norm_sq_perp φ).mul_left e
  have hP : HasSum (fun n : ℤ => if n = 0 then β * X0 else 0) (β * X0) := hasSum_ite_eq 0 _
  have hsum := hasSum_le (f := fun n => scDiskEntry (scCutDtN T' μ b') n *
      (Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n)) -
      scDiskEntry (scCutDtN T μ b) n *
      (Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n)))
    (g := fun n => e * (if n = 0 then (0 : ℝ) else
      Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n)) +
      (if n = 0 then β * X0 else 0)) (fun n => by
      have hX : 0 ≤ Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n) :=
        add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte, mul_zero, zero_add]
        have h0 := scDiskEntry_zero_nonneg hμ (by linarith : (0 : ℝ) < T) hb (μ := μ)
        rw [scDiskEntry_zero] at h0 ⊢
        rw [scDiskEntry_zero]
        have hβX : β * X0 = 1 / 4 * capDtN (collarKappa 0 μ) T' (b' 0) *
            (Complex.normSq (down φ.fst 0) + Complex.normSq (down φ.snd 0)) := rfl
        nlinarith
      · simp only [if_neg hn, add_zero]
        have := (abs_le.1 (abs_scDiskEntry_sub_le hμ.le hT hT' hb hb' hn)).2
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right this hX) (h2.sub h1) (hQ.add hP)
  have hX0 := normSq_zero_le φ
  have hβ : 0 ≤ β := mul_nonneg (by norm_num)
    (capDtN_nonneg (collarKappa_zero_pos hμ) (by linarith) (hb' 0))
  unfold scInnerDtN
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  have hpi := Real.two_pi_pos
  have : β * X0 ≤ β * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hX0 hβ
  nlinarith

end ArithCoh.Jorgenson.JoLu.ScalarNeckDefect
