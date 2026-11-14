module

public import RequestProject.Jorgenson.JoLu.ScalarCmpGate

/-!
# R3e cap side, part 1: the twist-`0` cap inner DtN and its comparison with the half-cylinder

The twist-`0` port of `CapDtNOperator` (`capCutDtN`, `capDiskEntry`, `capInnerDtN`,
`capFibreIso`) and of the cap halves of `ConvergenceDerivOps`, on `C⊥` (`Q = 1 − proj constFrame`,
which removes the mode `n = 0`, where `κ₀ = √(4μ)` degenerates):

* `scCutDtN T μ b n = capDtN κₙ T (b n)`, `κₙ = √(n² + 4μ)`; `scDiskEntry β n = ¼ (β n − n)/wₙ`;
  **`scInnerDtN T μ b₁ b₂ = (2π) • modeBlockOp (diagBlock (scDiskEntry …b₁…) (scDiskEntry …b₂…))`**;
* `scFibreIso p q = swapRelabel (M_{id, q}) (M_{−, p})` (the twist-`0` `capFibreIso`; the
  scalar exterior identification `sU τ` is of this form), `conjL_swapRelabel_diag`;
* **`norm_compress_halfCyl_sub_conj_scInnerDtN_le`** (`T ≥ 2`, `b ≥ 0`):
  `‖Q (2π modeBlockOp (halfCylEntry 0 μ) − U N_cap U⁻¹) Q‖ ≤ capPartA T μ`;
* **`hasDerivAt_scInnerDtN`**: for Robin data `b(μ) ≥ 0` differentiable on `(0, ∞)`, with
  `|∂μ bₙ| ≤ D κₙ` for `n ≠ 0`, `μ ↦ scInnerDtN T μ (b₁ μ) (b₂ μ)` is differentiable in operator
  norm (the mode `0` through a finite-dimensional linear map, the modes `n ≠ 0` through
  `hasDerivAt_modeBlockOp`);
* **`traceNorm_compress_halfCylDeriv_sub_conj_le`** (`T ≥ 4`):
  `‖Q (2π modeBlockOp (perpEntry (twHalfCylDeriv 0 λ)) − U N_cap′(λ) U⁻¹) Q‖₁ ≤ capPartB T D λ`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCapMode

open ArithCoh.Jorgenson.JoLu.ScalarCmp

/-! ### The operator -/

/-- The twist-`0` cut-circle DtN of mode `n`: `capDtN κₙ T (b n)`. -/
def scCutDtN (T μ : ℝ) (b : ℤ → ℝ) (n : ℤ) : ℝ := capDtN (collarKappa (n : ℝ) μ) T (b n)

/-- The twist-`0` trace-normalized cap entry `¼ (β n − n)/wₙ`. -/
def scDiskEntry (β : ℤ → ℝ) (n : ℤ) : ℝ := 1 / 4 * (β n - (n : ℝ)) / traceWeight (n : ℝ)

/-- **The twist-`0` cap inner DtN** in the capped trace coordinates. -/
def scInnerDtN (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  (2 * π) • modeBlockOp (diagBlock (scDiskEntry (scCutDtN T μ b₁)) (scDiskEntry (scCutDtN T μ b₂)))

/-- **The twist-`0` capped → fibre identification** `(φ₁, φ₂) ↦ (M_{−, p} φ₂, M_{id, q} φ₁)`. -/
def scFibreIso {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1) :
    TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace :=
  swapRelabel (realifyIso (modeRelabel (Equiv.refl ℤ) hq))
    (realifyIso (modeRelabel (Equiv.neg ℤ) hp))

theorem scFibreIso_conjL_proj {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1) :
    conjL (scFibreIso hp hq) (proj constFrame) = proj constFrame :=
  conjL_proj_constFrame _ _ rfl (by simp) hq hp

/-- **Conjugation of a diagonal mode block by a swap-relabelling.** -/
theorem conjL_swapRelabel_diag (σ : ℤ ≃ ℤ) {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) (d₀ d₁ : ℤ → ℝ) :
    conjL (swapRelabel (realifyIso (modeRelabel (Equiv.refl ℤ) hq))
        (realifyIso (modeRelabel σ hp))) (modeBlockOp (diagBlock d₀ d₁)) =
      modeBlockOp (diagBlock (d₁ ∘ σ) d₀) := by
  set U := swapRelabel (realifyIso (modeRelabel (Equiv.refl ℤ) hq))
    (realifyIso (modeRelabel σ hp))
  have hcomm : ∀ φ, U (modeBlockOp (diagBlock d₀ d₁) φ) =
      modeBlockOp (diagBlock (d₁ ∘ σ) d₀) (U φ) := by
    intro φ
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · show (U (modeBlockOp (diagBlock d₀ d₁) φ)).fst =
        (modeBlockOp (diagBlock (d₁ ∘ σ) d₀) (U φ)).fst
      rw [modeBlockOp_diag_fst]
      show realifyIso (modeRelabel σ hp) (modeBlockOp (diagBlock d₀ d₁) φ).snd =
        Realify.map (lpMul (d₁ ∘ σ)) (realifyIso (modeRelabel σ hp) φ.snd)
      rw [modeBlockOp_diag_snd]
      exact realifyIso_map _ (fun x => modeRelabel_lpMul σ hp d₁ x) _
    · show (U (modeBlockOp (diagBlock d₀ d₁) φ)).snd =
        (modeBlockOp (diagBlock (d₁ ∘ σ) d₀) (U φ)).snd
      rw [modeBlockOp_diag_snd]
      show realifyIso (modeRelabel (Equiv.refl ℤ) hq) (modeBlockOp (diagBlock d₀ d₁) φ).fst =
        Realify.map (lpMul d₀) (realifyIso (modeRelabel (Equiv.refl ℤ) hq) φ.fst)
      rw [modeBlockOp_diag_fst]
      exact realifyIso_map _ (fun x => modeRelabel_lpMul (Equiv.refl ℤ) hq d₀ x) _
  ext ψ : 1
  simp only [conjL, ContinuousLinearMap.comp_apply]
  show U (modeBlockOp (diagBlock d₀ d₁) (U.symm ψ)) = _
  rw [hcomm]; simp

/-- The twist-`0` cap entries in fibre coordinates. -/
def scFibreEntry (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (scDiskEntry (scCutDtN T μ b₂) ∘ Equiv.neg ℤ) (scDiskEntry (scCutDtN T μ b₁))

theorem conjL_scInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) :
    conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂) =
      (2 * π) • modeBlockOp (scFibreEntry T μ b₁ b₂) := by
  rw [scInnerDtN, conjL_smul, scFibreIso, conjL_swapRelabel_diag]; rfl

/-! ### Entries -/

theorem halfCylEntry_zero_00 (μ : ℝ) (n : ℤ) :
    halfCylEntry 0 μ 0 0 n = (1 / 4 * collarKappa (n : ℝ) μ + (n : ℝ) / 4) / traceWeight (n : ℝ) := by
  simp [halfCylEntry]

theorem halfCylEntry_zero_11 (μ : ℝ) (n : ℤ) :
    halfCylEntry 0 μ 1 1 n = (1 / 4 * collarKappa (n : ℝ) μ - (n : ℝ) / 4) / traceWeight (n : ℝ) := by
  simp [halfCylEntry]; ring

theorem halfCylEntry_zero_01 (μ : ℝ) (n : ℤ) : halfCylEntry 0 μ 0 1 n = 0 := by
  simp [halfCylEntry]

theorem halfCylEntry_zero_10 (μ : ℝ) (n : ℤ) : halfCylEntry 0 μ 1 0 n = 0 := by
  simp [halfCylEntry]

theorem traceWeight_int_neg (n : ℤ) : traceWeight (((-n : ℤ) : ℝ)) = traceWeight (n : ℝ) := by
  push_cast; exact CapDtN.traceWeight_neg _

theorem collarKappa_int_neg (n : ℤ) (μ : ℝ) :
    collarKappa (((-n : ℤ) : ℝ)) μ = collarKappa (n : ℝ) μ := by
  push_cast; exact CapDtN.collarKappa_neg _ _

/-- `half-cylinder − cap` in fibre coordinates. -/
def scErrEntry (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  halfCylEntry 0 μ i j n - scFibreEntry T μ b₁ b₂ i j n

theorem scErrEntry_00 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) :
    scErrEntry T μ b₁ b₂ 0 0 n =
      1 / 4 * (collarKappa (n : ℝ) μ - capDtN (collarKappa (n : ℝ) μ) T (b₂ (-n))) /
        traceWeight (n : ℝ) := by
  simp only [scErrEntry, scFibreEntry, diagBlock, halfCylEntry_zero_00, Function.comp_apply,
    Matrix.cons_val_zero, scDiskEntry, scCutDtN, Equiv.neg_apply, traceWeight_int_neg,
    collarKappa_int_neg]
  push_cast
  ring

theorem scErrEntry_11 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) :
    scErrEntry T μ b₁ b₂ 1 1 n =
      1 / 4 * (collarKappa (n : ℝ) μ - capDtN (collarKappa (n : ℝ) μ) T (b₁ n)) /
        traceWeight (n : ℝ) := by
  simp only [scErrEntry, scFibreEntry, diagBlock, halfCylEntry_zero_11, Matrix.cons_val_one,
    Matrix.cons_val_zero, scDiskEntry, scCutDtN]
  ring

theorem scErrEntry_01 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) : scErrEntry T μ b₁ b₂ 0 1 n = 0 := by
  rw [scErrEntry, halfCylEntry_zero_01]; simp [scFibreEntry, diagBlock]

theorem scErrEntry_10 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) : scErrEntry T μ b₁ b₂ 1 0 n = 0 := by
  rw [scErrEntry, halfCylEntry_zero_10]; simp [scFibreEntry, diagBlock]

theorem one_le_collarKappa_of_ne {n : ℤ} (hn : n ≠ 0) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 ≤ collarKappa (n : ℝ) μ :=
  (one_le_abs_of_ne hn).trans (abs_le_collarKappa' _ hμ)

/-- Per-mode cap error, `n ≠ 0`: `|¼ (κ − capDtN κ T b)/w| ≤ κ e^{−κ·2T}`. -/
theorem abs_quarter_err_le {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 1 ≤ T) {n : ℤ} (hn : n ≠ 0) {b : ℝ}
    (hb : 0 ≤ b) :
    |1 / 4 * (collarKappa (n : ℝ) μ - capDtN (collarKappa (n : ℝ) μ) T b) / traceWeight (n : ℝ)| ≤
      scalarModeTerm (2 * T) μ n := by
  have hκ1 := one_le_collarKappa_of_ne hn hμ
  have hκ : 0 < collarKappa (n : ℝ) μ := by linarith
  have hC := abs_capDtN_sub_le (T := T) hκ (by nlinarith [mul_le_mul hκ1 hT zero_le_one hκ.le]) hb
  have hw1 : 1 ≤ traceWeight (n : ℝ) := le_max_left _ _
  rw [scalarModeTerm, if_neg hn, abs_div, abs_of_pos (traceWeight_pos _), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_sub_comm]
  have h1 := div_le_self (by positivity : (0 : ℝ) ≤ 1 / 4 *
    |capDtN (collarKappa (n : ℝ) μ) T b - collarKappa (n : ℝ) μ|) hw1
  refine h1.trans ?_
  rw [show -collarKappa (n : ℝ) μ * (2 * T) = -2 * collarKappa (n : ℝ) μ * T by ring]
  linarith

theorem abs_perp_scErrEntry_le {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) (i j : Fin 2) (n : ℤ) :
    |perpEntry (scErrEntry T μ b₁ b₂) i j n| ≤ scalarModeTerm (2 * T) μ n := by
  have h0 := scalarModeTerm_nonneg (2 * T) μ n
  by_cases hn : n = 0
  · rw [perpEntry, if_pos hn, abs_zero]; exact h0
  rw [perpEntry, if_neg hn]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta]; rw [scErrEntry_00]; exact abs_quarter_err_le hμ hT hn (hb₂ _)
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [scErrEntry_01, abs_zero]; exact h0
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [scErrEntry_10, abs_zero]; exact h0
  · simp only [Fin.mk_one]; rw [scErrEntry_11]; exact abs_quarter_err_le hμ hT hn (hb₁ _)

/-- The cap disk entries at `μ > 0` are bounded uniformly in `n`. -/
theorem exists_abs_scDiskEntry_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) : ∃ K, ∀ n, |scDiskEntry (scCutDtN T μ b) n| ≤ K := by
  refine ⟨max ((6 + 5 * Real.sqrt (4 * μ)) / 4) |scDiskEntry (scCutDtN T μ b) 0|, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; exact le_max_right _ _
  refine le_trans ?_ (le_max_left _ _)
  have hκ1 := one_le_collarKappa_of_ne hn hμ.le
  have hκ : 0 < collarKappa (n : ℝ) μ := by linarith
  have hC := abs_capDtN_sub_le (T := T) hκ (by nlinarith [mul_le_mul hκ1 hT zero_le_one hκ.le]) (hb n)
  have hE : Real.exp (-2 * collarKappa (n : ℝ) μ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hw := traceWeight_pos (n : ℝ)
  have hwn : |(n : ℝ)| ≤ traceWeight (n : ℝ) := le_max_right _ _
  have hw1 : 1 ≤ traceWeight (n : ℝ) := le_max_left _ _
  have hk := collarKappa_le_abs_add (n : ℝ) hμ.le
  have hs := Real.sqrt_nonneg (4 * μ)
  rw [scDiskEntry, scCutDtN, abs_div, abs_of_pos hw, div_le_iff₀ hw, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1 : |capDtN (collarKappa (n : ℝ) μ) T (b n) - (n : ℝ)| ≤
      5 * collarKappa (n : ℝ) μ + |(n : ℝ)| := by
    have := abs_sub (capDtN (collarKappa (n : ℝ) μ) T (b n) - collarKappa (n : ℝ) μ)
      ((n : ℝ) - collarKappa (n : ℝ) μ)
    have e : capDtN (collarKappa (n : ℝ) μ) T (b n) - collarKappa (n : ℝ) μ -
        ((n : ℝ) - collarKappa (n : ℝ) μ) = capDtN (collarKappa (n : ℝ) μ) T (b n) - (n : ℝ) := by
      ring
    rw [e] at this
    have h2 : |(n : ℝ) - collarKappa (n : ℝ) μ| ≤ |(n : ℝ)| + collarKappa (n : ℝ) μ := by
      refine (abs_sub _ _).trans ?_; rw [abs_of_pos hκ]
    have h3 : 4 * collarKappa (n : ℝ) μ * Real.exp (-2 * collarKappa (n : ℝ) μ * T) ≤
        4 * collarKappa (n : ℝ) μ := by nlinarith
    linarith
  nlinarith

theorem abs_halfCylEntry_zero_le {μ : ℝ} (hμ : 0 ≤ μ) (i j : Fin 2) (n : ℤ) :
    |halfCylEntry 0 μ i j n| ≤ (2 + Real.sqrt (4 * μ)) / 4 :=
  abs_halfCylEntry_le' 0 hμ i j n

theorem exists_abs_scFibreEntry_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    ∃ K, ∀ i j n, |scFibreEntry T μ b₁ b₂ i j n| ≤ K := by
  obtain ⟨K₁, hK₁⟩ := exists_abs_scDiskEntry_le hμ hT hb₁
  obtain ⟨K₂, hK₂⟩ := exists_abs_scDiskEntry_le hμ hT hb₂
  refine ⟨max (max K₁ K₂) 0, fun i j n => ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [scFibreEntry, diagBlock, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Pi.zero_apply, abs_zero]
  · exact (hK₂ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact (hK₁ _).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem exists_abs_scErrEntry_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    ∃ K, ∀ i j n, |scErrEntry T μ b₁ b₂ i j n| ≤ K := by
  obtain ⟨K, hK⟩ := exists_abs_scFibreEntry_le hμ hT hb₁ hb₂
  exact ⟨(2 + Real.sqrt (4 * μ)) / 4 + K, fun i j n =>
    (abs_sub _ _).trans (add_le_add (abs_halfCylEntry_zero_le hμ.le i j n) (hK i j n))⟩

/-- `2π · halfCyl − U N_cap U⁻¹ = 2π · modeBlockOp (scErrEntry …)`. -/
theorem halfCyl_sub_conj_scInnerDtN_eq {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    (2 * π) • modeBlockOp (halfCylEntry 0 μ) - conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂) =
      (2 * π) • modeBlockOp (scErrEntry T μ b₁ b₂) := by
  obtain ⟨K, hK⟩ := exists_abs_scFibreEntry_le hμ hT hb₁ hb₂
  rw [conjL_scInnerDtN]
  exact smul_sub_smul_of_eq _ (modeBlockOp_sub' (abs_halfCylEntry_zero_le hμ.le) hK).symm

theorem summable_perp_scErrEntry {μ T : ℝ} (hμ : 0 ≤ μ) (hT : 2 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) (i j : Fin 2) :
    Summable fun n => |perpEntry (scErrEntry T μ b₁ b₂) i j n| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (abs_perp_scErrEntry_le hμ (by linarith) hb₁ hb₂ i j)
    (scalarMode_sum_le_decay (by linarith : (4 : ℝ) ≤ 2 * T) hμ).1

theorem compress_smul {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (Q X : B →L[ℝ] B) (c : ℝ) : Q * (c • X) * Q = c • (Q * X * Q) := by
  rw [mul_smul_comm, smul_mul_assoc]

/-- **The `a`-bound of the cap half** (`T ≥ 2`, Robin data `b ≥ 0`, any phases):
`‖Q (2π modeBlockOp (halfCylEntry 0 μ) − U N_cap U⁻¹) Q‖ ≤ capPartA T μ`, and the compressed
difference is nuclear with the same trace-norm bound. -/
theorem traceNorm_compress_halfCyl_sub_conj_scInnerDtN_le {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ T : ℝ} (hμ : 0 < μ) (hT : 2 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (halfCylEntry 0 μ) -
        conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂)) * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) * ((2 * π) • modeBlockOp (halfCylEntry 0 μ) -
        conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂)) * (1 - proj constFrame)) ≤
        capPartA T μ := by
  have hT1 : 1 ≤ T := by linarith
  obtain ⟨K, hK⟩ := exists_abs_scErrEntry_le hμ hT1 hb₁ hb₂
  rw [halfCyl_sub_conj_scInnerDtN_eq hp hq hμ hT1 hb₁ hb₂, compress_smul,
    compress_modeBlockOp hK]
  have hs := summable_perp_scErrEntry hμ.le hT hb₁ hb₂
  obtain ⟨hN, hTr⟩ := traceNorm_modeBlockOp_le hs
  refine ⟨hN.smul _, ?_⟩
  rw [traceNorm_smul, abs_of_pos Real.two_pi_pos]
  obtain ⟨hS, hsum⟩ := scalarMode_sum_le_decay (by linarith : (4 : ℝ) ≤ 2 * T) hμ.le
  have hle : ∀ i j, ∑' n, |perpEntry (scErrEntry T μ b₁ b₂) i j n| ≤
      ∑' n, scalarModeTerm (2 * T) μ n := fun i j =>
    Summable.tsum_le_tsum (abs_perp_scErrEntry_le hμ.le hT1 hb₁ hb₂ i j) (hs i j) hS
  have h01 : ∑' n, |perpEntry (scErrEntry T μ b₁ b₂) 0 1 n| = 0 := by
    simp [perpEntry, scErrEntry_01]
  have h10 : ∑' n, |perpEntry (scErrEntry T μ b₁ b₂) 1 0 n| = 0 := by
    simp [perpEntry, scErrEntry_10]
  simp only [Fin.sum_univ_two, h01, h10] at hTr
  rw [show 2 * T / 4 = T / 2 by ring, show Real.sqrt (4 * μ) * (2 * T) / 2 =
    Real.sqrt (4 * μ) * T by ring] at hsum
  have h00 := hle 0 0
  have h11 := hle 1 1
  have hfin : traceNorm (modeBlockOp (perpEntry (scErrEntry T μ b₁ b₂))) ≤
      16 * ((1 + Real.sqrt (4 * μ)) * (Real.exp (-(T / 2)) *
        Real.exp (-(Real.sqrt (4 * μ) * T)))) := by
    have e : (1 + Real.sqrt (4 * μ)) * Real.exp (-(T / 2)) * Real.exp (-(Real.sqrt (4 * μ) * T)) =
        (1 + Real.sqrt (4 * μ)) * (Real.exp (-(T / 2)) * Real.exp (-(Real.sqrt (4 * μ) * T))) := by
      ring
    rw [e] at hsum
    linarith
  unfold capPartA
  exact mul_le_mul_of_nonneg_left hfin Real.two_pi_pos.le

/-- **The `a`-bound in operator norm** (the shape of `ScalarCmpData.ha`). -/
theorem norm_compress_halfCyl_sub_conj_scInnerDtN_le {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ T : ℝ} (hμ : 0 < μ) (hT : 2 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    ‖(1 - proj constFrame) * ((2 * π) • modeBlockOp (halfCylEntry 0 μ) -
        conjL (scFibreIso hp hq) (scInnerDtN T μ b₁ b₂)) * (1 - proj constFrame)‖ ≤
      capPartA T μ := by
  obtain ⟨hN, hT'⟩ := traceNorm_compress_halfCyl_sub_conj_scInnerDtN_le hp hq hμ hT hb₁ hb₂
  exact hN.opNorm_le_traceNorm.trans hT'

/-! ### The `μ`-derivative -/

/-- `∂μ scDiskEntry (scCutDtN T μ (b μ)) n`, for Robin data with `∂μ b = b′`. -/
def scEntryDeriv (T μ : ℝ) (b b' : ℤ → ℝ) (n : ℤ) : ℝ :=
  1 / 4 * capDtNDeriv (collarKappa (n : ℝ) μ) (2 / collarKappa (n : ℝ) μ) (b n) (b' n) T /
    traceWeight (n : ℝ)

theorem hasDerivAt_scDiskEntry {T μ : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) {b b' : ℝ → ℤ → ℝ} (n : ℤ)
    (hb : HasDerivAt (fun m => b m n) (b' μ n) μ) (hb0 : 0 ≤ b μ n) :
    HasDerivAt (fun m => scDiskEntry (scCutDtN T m (b m)) n)
      (scEntryDeriv T μ (b μ) (b' μ) n) μ := by
  have hκ := hasDerivAt_collarKappa (n : ℝ) hμ
  have hC := hasDerivAt_capDtN_curve (T := T) hκ hb (collarKappa_pos _ hμ) hb0 hT
  have h := ((hC.sub_const (n : ℝ)).const_mul (1 / 4)).div_const (traceWeight (n : ℝ))
  convert h using 1

/-- Per mode, `n ≠ 0`: `|∂μ cap − ∂μ halfCyl| ≤ (48 + 4D) κ e^{−κT}`. -/
theorem abs_scEntryDeriv_sub_le {T μ D : ℝ} (hμ : 0 ≤ μ) (hT : 1 ≤ T) {b b' : ℤ → ℝ} {n : ℤ}
    (hn : n ≠ 0) (hb0 : 0 ≤ b n) (hb' : |b' n| ≤ D * collarKappa (n : ℝ) μ) :
    |scEntryDeriv T μ b b' n - 1 / 4 * (2 / collarKappa (n : ℝ) μ) / traceWeight (n : ℝ)| ≤
      (48 + 4 * D) * scalarModeTerm T μ n := by
  have hκ1 := one_le_collarKappa_of_ne hn hμ
  have hκ0 : 0 < collarKappa (n : ℝ) μ := by linarith
  have hw := traceWeight_pos (n : ℝ)
  have hw1 : 1 ≤ traceWeight (n : ℝ) := le_max_left _ _
  have h := abs_capDtNDeriv_sub_le (by linarith : (1 : ℝ) / 2 ≤ collarKappa (n : ℝ) μ) hb0 hb' hT
  have e : scEntryDeriv T μ b b' n - 1 / 4 * (2 / collarKappa (n : ℝ) μ) / traceWeight (n : ℝ) =
      1 / 4 * (capDtNDeriv (collarKappa (n : ℝ) μ) (2 / collarKappa (n : ℝ) μ) (b n) (b' n) T -
        2 / collarKappa (n : ℝ) μ) / traceWeight (n : ℝ) := by
    unfold scEntryDeriv; ring
  rw [e, abs_div, abs_of_pos hw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    scalarModeTerm, if_neg hn]
  have h1 := div_le_self (by positivity : (0 : ℝ) ≤ 1 / 4 *
    |capDtNDeriv (collarKappa (n : ℝ) μ) (2 / collarKappa (n : ℝ) μ) (b n) (b' n) T -
      2 / collarKappa (n : ℝ) μ|) hw1
  refine h1.trans ?_
  rw [show -collarKappa (n : ℝ) μ * T = -(collarKappa (n : ℝ) μ * T) by ring]
  linarith

theorem abs_quarter_two_div_kappa_le {μ : ℝ} (hμ : 0 < μ) {n : ℤ} (hn : n ≠ 0) :
    |1 / 4 * (2 / collarKappa (n : ℝ) μ) / traceWeight (n : ℝ)| ≤ 1 / 2 * scalarInvSq n := by
  have h := abs_perp_twHalfCylDeriv_le hμ 0 0 n
  rw [perpEntry_apply_of_ne _ hn] at h
  simpa [twHalfCylDeriv] using h

/-- `κₙ(μ) e^{−κₙ(μ) T} ≤ |n| e^{−|n| T}` (`n ≠ 0`, `T ≥ 1`). -/
theorem scalarModeTerm_le_zero {T μ : ℝ} (hμ : 0 ≤ μ) (hT : 1 ≤ T) (n : ℤ) :
    scalarModeTerm T μ n ≤ scalarModeTerm T 0 n := by
  unfold scalarModeTerm
  split_ifs with hn
  · exact le_rfl
  have h0 := one_le_collarKappa_of_ne hn (le_refl (0 : ℝ))
  have hmk : collarKappa (n : ℝ) 0 ≤ collarKappa (n : ℝ) μ := Real.sqrt_le_sqrt (by linarith)
  exact mul_exp_neg_le_of_le (by linarith) (by nlinarith) hmk

/-- The `μ`-uniform majorant of the derivative entries off the constants. -/
def scDerivMajorant (T D : ℝ) (n : ℤ) : ℝ :=
  1 / 2 * scalarInvSq n + (48 + 4 * D) * scalarModeTerm T 0 n

theorem summable_scDerivMajorant {T : ℝ} (hT : 4 ≤ T) (D : ℝ) :
    Summable (scDerivMajorant T D) :=
  (summable_scalarInvSq.mul_left _).add
    ((scalarMode_sum_le_decay hT (le_refl (0 : ℝ))).1.mul_left _)

theorem abs_scEntryDeriv_le {T μ D : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b b' : ℤ → ℝ} {n : ℤ}
    (hn : n ≠ 0) (hb0 : 0 ≤ b n) (hb' : |b' n| ≤ D * collarKappa (n : ℝ) μ) (hD : 0 ≤ D) :
    |scEntryDeriv T μ b b' n| ≤ scDerivMajorant T D n := by
  have h1 := abs_scEntryDeriv_sub_le hμ.le hT hn hb0 hb'
  have h2 := abs_quarter_two_div_kappa_le hμ hn
  have h3 := scalarModeTerm_le_zero hμ.le hT n
  have h4 : (48 + 4 * D) * scalarModeTerm T μ n ≤ (48 + 4 * D) * scalarModeTerm T 0 n :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have := abs_sub_abs_le_abs_sub (scEntryDeriv T μ b b' n)
    (1 / 4 * (2 / collarKappa (n : ℝ) μ) / traceWeight (n : ℝ))
  unfold scDerivMajorant
  linarith

/-- **The Robin hypotheses** on `(0, ∞)`: differentiable, nonnegative, and
`|∂μ bₙ| ≤ D κₙ` for `n ≠ 0`. -/
structure ScRobinHyps (b b' : ℝ → ℤ → ℝ) (D : ℝ) : Prop where
  deriv : ∀ y, 0 < y → ∀ n, HasDerivAt (fun m => b m n) (b' y n) y
  nonneg : ∀ y, 0 < y → ∀ n, 0 ≤ b y n
  bound : ∀ y, 0 < y → ∀ n, n ≠ 0 → |b' y n| ≤ D * collarKappa (n : ℝ) y

/-- The cap entry family. -/
def scCapFamily (T : ℝ) (b₁ b₂ : ℝ → ℤ → ℝ) (μ : ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (scDiskEntry (scCutDtN T μ (b₁ μ))) (scDiskEntry (scCutDtN T μ (b₂ μ)))

/-- Its derivative family. -/
def scCapFamilyDeriv (T : ℝ) (b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ) (μ : ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (scEntryDeriv T μ (b₁ μ) (b₁' μ)) (scEntryDeriv T μ (b₂ μ) (b₂' μ))

theorem scInnerDtN_eq (T μ : ℝ) (b₁ b₂ : ℝ → ℤ → ℝ) :
    scInnerDtN T μ (b₁ μ) (b₂ μ) = (2 * π) • modeBlockOp (scCapFamily T b₁ b₂ μ) := rfl

/-- Entries supported on the mode `0`. -/
def zeroBlock (A : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  fun i j n => if n = 0 then A i j else 0

theorem abs_zeroBlock_le (A : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) (n : ℤ) :
    |zeroBlock A i j n| ≤ ‖A‖ := by
  unfold zeroBlock
  split_ifs
  · rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  · rw [abs_zero]; exact norm_nonneg _

/-- The mode-`0` block operator as a linear map of the `2 × 2` block. -/
def zeroBlockLin : (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) where
  toFun A := modeBlockOp (zeroBlock A)
  map_add' A B := by
    have e : zeroBlock (A + B) = zeroBlock A + zeroBlock B := by
      funext i j n; simp only [zeroBlock, Pi.add_apply]; split_ifs <;> simp
    rw [e, modeBlockOp_add (abs_zeroBlock_le A) (abs_zeroBlock_le B)]
  map_smul' r A := by
    have e : zeroBlock (r • A) = r • zeroBlock A := by
      funext i j n; simp only [zeroBlock, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [e, modeBlockOp_smul r (abs_zeroBlock_le A)]
    rfl

/-- The mode-`0` block operator as a continuous linear map. -/
def zeroBlockCLM : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) :=
  LinearMap.toContinuousLinearMap zeroBlockLin

theorem zeroBlockCLM_apply (A : Fin 2 → Fin 2 → ℝ) :
    zeroBlockCLM A = modeBlockOp (zeroBlock A) := rfl

/-- **Splitting off the constant block**: `modeBlockOp c = modeBlockOp (perpEntry c) +
modeBlockOp (zeroBlock (c · · 0))`. -/
theorem modeBlockOp_eq_perp_add_zero {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) :
    modeBlockOp c = modeBlockOp (perpEntry c) + zeroBlockCLM (fun i j => c i j 0) := by
  have e : c = perpEntry c + zeroBlock (fun i j => c i j 0) := by
    funext i j n
    simp only [perpEntry, zeroBlock, Pi.add_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [zeroBlockCLM_apply]
  conv_lhs => rw [e]
  exact modeBlockOp_add (abs_perpEntry_le hc) (abs_zeroBlock_le _)

/-- A family whose entries off the constants are dominated by a summable `g` is bounded. -/
theorem exists_bound_of_perp_le {c : Fin 2 → Fin 2 → ℤ → ℝ} {g : ℤ → ℝ} (hg : Summable g)
    (hg0 : ∀ n, 0 ≤ g n) (hc : ∀ i j n, n ≠ 0 → |c i j n| ≤ g n) :
    ∃ C, ∀ i j n, |c i j n| ≤ C := by
  refine ⟨max (∑' n, g n) (∑ i, ∑ j, |c i j 0|), fun i j n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine le_trans ?_ (le_max_right _ _)
    have h1 : |c i j 0| ≤ ∑ j', |c i j' 0| :=
      Finset.single_le_sum (f := fun j' => |c i j' 0|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |c i j' 0| ≤ ∑ i', ∑ j', |c i' j' 0| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |c i' j' 0|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  · exact ((hc i j n hn).trans (hg.le_tsum n fun k _ => hg0 k)).trans (le_max_left _ _)

theorem scDerivMajorant_nonneg {T D : ℝ} (hD : 0 ≤ D) (n : ℤ) : 0 ≤ scDerivMajorant T D n := by
  unfold scDerivMajorant
  have := scalarInvSq_nonneg n
  have := scalarModeTerm_nonneg T 0 n
  have : 0 ≤ 48 + 4 * D := by linarith
  positivity

theorem abs_scCapFamilyDeriv_le {T D y : ℝ} (hy : 0 < y) (hT : 1 ≤ T) (hD : 0 ≤ D)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D)
    (i j : Fin 2) {n : ℤ} (hn : n ≠ 0) :
    |scCapFamilyDeriv T b₁ b₂ b₁' b₂' y i j n| ≤ scDerivMajorant T D n := by
  fin_cases i <;> fin_cases j <;>
    simp only [scCapFamilyDeriv, diagBlock, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, abs_zero]
  · exact abs_scEntryDeriv_le hy hT hn (H₁.nonneg y hy n) (H₁.bound y hy n hn) hD
  · exact scDerivMajorant_nonneg hD n
  · exact scDerivMajorant_nonneg hD n
  · exact abs_scEntryDeriv_le hy hT hn (H₂.nonneg y hy n) (H₂.bound y hy n hn) hD

theorem hasDerivAt_scCapFamily_entry {T y : ℝ} (hy : 0 < y) (hT : 0 ≤ T) {D : ℝ}
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D)
    (i j : Fin 2) (n : ℤ) :
    HasDerivAt (fun z => scCapFamily T b₁ b₂ z i j n) (scCapFamilyDeriv T b₁ b₂ b₁' b₂' y i j n)
      y := by
  fin_cases i <;> fin_cases j <;>
    simp only [scCapFamily, scCapFamilyDeriv, diagBlock, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
  · exact hasDerivAt_scDiskEntry hy hT n (H₁.deriv y hy n) (H₁.nonneg y hy n)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_scDiskEntry hy hT n (H₂.deriv y hy n) (H₂.nonneg y hy n)

theorem exists_abs_scCapFamily_le {T μ : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℝ → ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ μ n) (hb₂ : ∀ n, 0 ≤ b₂ μ n) :
    ∃ K, ∀ i j n, |scCapFamily T b₁ b₂ μ i j n| ≤ K := by
  obtain ⟨K₁, hK₁⟩ := exists_abs_scDiskEntry_le hμ hT hb₁
  obtain ⟨K₂, hK₂⟩ := exists_abs_scDiskEntry_le hμ hT hb₂
  refine ⟨max (max K₁ K₂) 0, fun i j n => ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [scCapFamily, diagBlock, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, abs_zero]
  · exact (hK₁ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact (hK₂ _).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem hasDerivAt_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {a : ℝ → E} {a' : E} {x : ℝ}
    (ha : HasDerivAt a a' x) : HasDerivAt (fun μ => L (a μ)) (L a') x :=
  L.hasFDerivAt.comp_hasDerivAt x ha

theorem hasDerivAt_perp_scCapFamily {T D x : ℝ} (hT : 4 ≤ T) (hD : 0 ≤ D) (hx : 0 < x)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D) :
    HasDerivAt (fun μ => modeBlockOp (perpEntry (scCapFamily T b₁ b₂ μ)))
      (modeBlockOp (perpEntry (scCapFamilyDeriv T b₁ b₂ b₁' b₂' x))) x := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨K, hK⟩ := exists_abs_scCapFamily_le hx hT1 (H₁.nonneg x hx) (H₂.nonneg x hx)
  have hd : ∀ i j n, ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun z => perpEntry (scCapFamily T b₁ b₂ z) i j n)
      (perpEntry (scCapFamilyDeriv T b₁ b₂ b₁' b₂' y) i j n) y := by
    intro i j n y hy
    by_cases hn : n = 0
    · simp only [perpEntry, if_pos hn]; exact hasDerivAt_const _ _
    · simp only [perpEntry, if_neg hn]
      exact hasDerivAt_scCapFamily_entry hy hT0 H₁ H₂ i j n
  have hg : ∀ y ∈ Ioi (0 : ℝ), ∀ i j n,
      |perpEntry (scCapFamilyDeriv T b₁ b₂ b₁' b₂' y) i j n| ≤ scDerivMajorant T D n := by
    intro y hy i j n
    by_cases hn : n = 0
    · rw [perpEntry, if_pos hn, abs_zero]; exact scDerivMajorant_nonneg hD n
    · rw [perpEntry, if_neg hn]; exact abs_scCapFamilyDeriv_le hy hT1 hD H₁ H₂ i j hn
  exact hasDerivAt_modeBlockOp (c := fun μ => perpEntry (scCapFamily T b₁ b₂ μ))
    (c' := fun y => perpEntry (scCapFamilyDeriv T b₁ b₂ b₁' b₂' y)) isOpen_Ioi (convex_Ioi 0) hx
    (abs_perpEntry_le hK) hd (summable_scDerivMajorant hT D) hg

theorem hasDerivAt_add' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    {f' g' : F} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun μ => f μ + g μ) (f' + g') x := hf.add hg

theorem hasDerivAt_const_smul' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (c : ℝ) {f' : F} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun μ => c • f μ) (c • f') x := hf.const_smul c

theorem hasDerivAt_congr' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    {f' : F} {x : ℝ} (hf : HasDerivAt f f' x) (h : f =ᶠ[𝓝 x] g) : HasDerivAt g f' x :=
  hf.congr_of_eventuallyEq h.symm

set_option maxHeartbeats 1000000 in
/-- **The cap inner DtN is differentiable in operator norm**: for `T ≥ 4`, Robin data satisfying
`ScRobinHyps` with `D ≥ 0`, and `x > 0`,
`∂μ scInnerDtN T μ (b₁ μ) (b₂ μ) = 2π · modeBlockOp (scCapFamilyDeriv … x)`. -/
theorem hasDerivAt_scInnerDtN {T D x : ℝ} (hT : 4 ≤ T) (hD : 0 ≤ D) (hx : 0 < x)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D) :
    HasDerivAt (fun μ => scInnerDtN T μ (b₁ μ) (b₂ μ))
      ((2 * π) • modeBlockOp (scCapFamilyDeriv T b₁ b₂ b₁' b₂' x)) x := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hperp := hasDerivAt_perp_scCapFamily hT hD hx H₁ H₂
  have hzero : HasDerivAt (fun μ => zeroBlockCLM (fun i j => scCapFamily T b₁ b₂ μ i j 0))
      (zeroBlockCLM (fun i j => scCapFamilyDeriv T b₁ b₂ b₁' b₂' x i j 0)) x := by
    have ha : HasDerivAt (fun μ => fun i j => scCapFamily T b₁ b₂ μ i j 0)
        (fun i j => scCapFamilyDeriv T b₁ b₂ b₁' b₂' x i j 0) x :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
        hasDerivAt_scCapFamily_entry hx hT0 H₁ H₂ i j 0
    exact hasDerivAt_clm_comp (E := Fin 2 → Fin 2 → ℝ)
      (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) zeroBlockCLM ha
  have hadd : HasDerivAt (fun μ => modeBlockOp (perpEntry (scCapFamily T b₁ b₂ μ)) +
      zeroBlockCLM (fun i j => scCapFamily T b₁ b₂ μ i j 0))
      (modeBlockOp (perpEntry (scCapFamilyDeriv T b₁ b₂ b₁' b₂' x)) +
        zeroBlockCLM (fun i j => scCapFamilyDeriv T b₁ b₂ b₁' b₂' x i j 0)) x :=
    hasDerivAt_add' (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) hperp hzero
  have hsum := hasDerivAt_const_smul' (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace)
    (2 * π) hadd
  have heq : (fun μ => (2 * π) • (modeBlockOp (perpEntry (scCapFamily T b₁ b₂ μ)) +
        zeroBlockCLM (fun i j => scCapFamily T b₁ b₂ μ i j 0))) =ᶠ[𝓝 x]
      fun μ => scInnerDtN T μ (b₁ μ) (b₂ μ) := by
    filter_upwards [lt_mem_nhds hx] with μ hμ
    obtain ⟨K, hK⟩ := exists_abs_scCapFamily_le hμ hT1 (H₁.nonneg μ hμ) (H₂.nonneg μ hμ)
    rw [scInnerDtN_eq, modeBlockOp_eq_perp_add_zero hK]
  obtain ⟨K', hK'⟩ := exists_bound_of_perp_le (summable_scDerivMajorant hT D)
    (scDerivMajorant_nonneg hD) (fun i j n hn => abs_scCapFamilyDeriv_le hx hT1 hD H₁ H₂ i j hn)
  rw [modeBlockOp_eq_perp_add_zero hK']
  exact hasDerivAt_congr' (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) hsum heq

/-! ### The derivative bound -/

/-- The derivative entries in fibre coordinates. -/
def scFibreDeriv (T μ : ℝ) (b₁ b₂ b₁' b₂' : ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (scEntryDeriv T μ b₂ b₂' ∘ Equiv.neg ℤ) (scEntryDeriv T μ b₁ b₁')

theorem conjL_deriv_scInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (T μ : ℝ) (b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ) :
    conjL (scFibreIso hp hq) ((2 * π) • modeBlockOp (scCapFamilyDeriv T b₁ b₂ b₁' b₂' μ)) =
      (2 * π) • modeBlockOp (scFibreDeriv T μ (b₁ μ) (b₂ μ) (b₁' μ) (b₂' μ)) := by
  rw [conjL_smul, scCapFamilyDeriv, scFibreIso, conjL_swapRelabel_diag]; rfl

theorem scalarModeTerm_neg (L μ : ℝ) (n : ℤ) : scalarModeTerm L μ (-n) = scalarModeTerm L μ n := by
  unfold scalarModeTerm
  rw [collarKappa_int_neg]
  simp only [neg_eq_zero]

theorem abs_scFibreDeriv_le {T D y : ℝ} (hy : 0 < y) (hT : 1 ≤ T) (hD : 0 ≤ D)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D)
    (i j : Fin 2) {n : ℤ} (hn : n ≠ 0) :
    |scFibreDeriv T y (b₁ y) (b₂ y) (b₁' y) (b₂' y) i j n| ≤ scDerivMajorant T D n := by
  have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
  have hm : scDerivMajorant T D (-n) = scDerivMajorant T D n := by
    unfold scDerivMajorant scalarInvSq
    rw [scalarModeTerm_neg]
    simp only [neg_eq_zero, Int.cast_neg, neg_sq]
  fin_cases i <;> fin_cases j <;>
    simp only [scFibreDeriv, diagBlock, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, abs_zero, Function.comp_apply, Equiv.neg_apply]
  · rw [← hm]; exact abs_scEntryDeriv_le hy hT hn' (H₂.nonneg y hy _) (H₂.bound y hy _ hn') hD
  · exact scDerivMajorant_nonneg hD n
  · exact scDerivMajorant_nonneg hD n
  · exact abs_scEntryDeriv_le hy hT hn (H₁.nonneg y hy n) (H₁.bound y hy n hn) hD

/-- `half-cylinder′ − cap′` in fibre coordinates. -/
def scDerivErr (T μ : ℝ) (b₁ b₂ b₁' b₂' : ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  fun i j => perpEntry (twHalfCylDeriv 0 μ) i j - scFibreDeriv T μ b₁ b₂ b₁' b₂' i j

theorem abs_perp_scDerivErr_le {T D y : ℝ} (hy : 0 < y) (hT : 1 ≤ T)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D)
    (i j : Fin 2) (n : ℤ) :
    |perpEntry (scDerivErr T y (b₁ y) (b₂ y) (b₁' y) (b₂' y)) i j n| ≤
      if i = j then (48 + 4 * D) * scalarModeTerm T y n else 0 := by
  by_cases hn : n = 0
  · rw [perpEntry, if_pos hn, abs_zero]
    split_ifs
    · rw [hn, scalarModeTerm, if_pos rfl, mul_zero]
    · exact le_rfl
  rw [perpEntry, if_neg hn]
  have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
  fin_cases i <;> fin_cases j
  · change |perpEntry (twHalfCylDeriv 0 y) 0 0 n -
      scEntryDeriv T y (b₂ y) (b₂' y) (-n)| ≤ _
    have h := abs_scEntryDeriv_sub_le hy.le hT hn' (H₂.nonneg y hy _) (H₂.bound y hy _ hn')
    rw [collarKappa_int_neg, traceWeight_int_neg, scalarModeTerm_neg] at h
    rw [perpEntry, if_neg hn, abs_sub_comm]
    simpa [twHalfCylDeriv] using h
  · change |perpEntry (twHalfCylDeriv 0 y) 0 1 n - 0| ≤ _
    simp [perpEntry, twHalfCylDeriv]
  · change |perpEntry (twHalfCylDeriv 0 y) 1 0 n - 0| ≤ _
    simp [perpEntry, twHalfCylDeriv]
  · change |perpEntry (twHalfCylDeriv 0 y) 1 1 n -
      scEntryDeriv T y (b₁ y) (b₁' y) n| ≤ _
    have h := abs_scEntryDeriv_sub_le hy.le hT hn (H₁.nonneg y hy n) (H₁.bound y hy n hn)
    rw [perpEntry, if_neg hn, abs_sub_comm]
    simpa [twHalfCylDeriv] using h

set_option maxHeartbeats 1000000 in
/-- **The `b`-bound of the cap half** (`T ≥ 4`, `D ≥ 0`): with
`N′(λ) = 2π · modeBlockOp (scCapFamilyDeriv … λ)`,
`‖Q (2π modeBlockOp (perpEntry (twHalfCylDeriv 0 λ)) − U N′(λ) U⁻¹) Q‖₁ ≤ capPartB T D λ`. -/
theorem traceNorm_compress_halfCylDeriv_sub_conj_le {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {T D lam : ℝ} (hT : 4 ≤ T) (hD : 0 ≤ D) (hlam : 0 < lam)
    {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ} (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D) :
    IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
      conjL (scFibreIso hp hq) ((2 * π) • modeBlockOp (scCapFamilyDeriv T b₁ b₂ b₁' b₂' lam))) *
        (1 - proj constFrame)) ∧
    traceNorm ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
      conjL (scFibreIso hp hq) ((2 * π) • modeBlockOp (scCapFamilyDeriv T b₁ b₂ b₁' b₂' lam))) *
        (1 - proj constFrame)) ≤ capPartB T D lam := by
  have hT1 : 1 ≤ T := by linarith
  have hH : ∀ i j n, |perpEntry (twHalfCylDeriv 0 lam) i j n| ≤ 1 / 2 := fun i j n =>
    (abs_perp_twHalfCylDeriv_le hlam i j n).trans (by
      have := scalarInvSq_le_one n; have := scalarInvSq_nonneg n; nlinarith)
  obtain ⟨K, hK⟩ := exists_bound_of_perp_le (summable_scDerivMajorant hT D)
    (scDerivMajorant_nonneg hD) (fun i j n hn => abs_scFibreDeriv_le hlam hT1 hD H₁ H₂ i j hn)
  have hE : ∀ i j n, |scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam) i j n| ≤
      1 / 2 + K := fun i j n => (abs_sub _ _).trans (add_le_add (hH i j n) (hK i j n))
  rw [conjL_deriv_scInnerDtN,
    smul_sub_smul_of_eq (2 * π) (modeBlockOp_sub' hH hK).symm, compress_smul]
  change IsNuclear ((2 * π) • ((1 - proj constFrame) *
      modeBlockOp (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)) *
        (1 - proj constFrame))) ∧ traceNorm ((2 * π) • ((1 - proj constFrame) *
      modeBlockOp (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)) *
        (1 - proj constFrame))) ≤ capPartB T D lam
  rw [compress_modeBlockOp hE]
  obtain ⟨hS, hsum⟩ := scalarMode_sum_le_decay hT hlam.le
  have hb := abs_perp_scDerivErr_le hlam hT1 H₁ H₂ (D := D)
  have hs : ∀ i j, Summable fun n =>
      |perpEntry (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)) i j n| := by
    intro i j
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hb i j) ?_
    split_ifs
    · exact hS.mul_left _
    · exact summable_zero
  obtain ⟨hN, hTr⟩ := traceNorm_modeBlockOp_le hs
  refine ⟨hN.smul _, ?_⟩
  rw [traceNorm_smul, abs_of_pos Real.two_pi_pos]
  have hdiag : ∀ i : Fin 2, ∑' n,
      |perpEntry (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)) i i n| ≤
        (48 + 4 * D) * ∑' n, scalarModeTerm T lam n := by
    intro i
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) (hs i i) (hS.mul_left _)
    simpa using hb i i n
  have hoff : ∀ i j : Fin 2, i ≠ j → ∑' n,
      |perpEntry (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)) i j n| = 0 := by
    intro i j hij
    have h0 : ∀ n,
        |perpEntry (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)) i j n| = 0 :=
      fun n => le_antisymm (by simpa [hij] using hb i j n) (abs_nonneg _)
    simp only [h0, tsum_zero]
  simp only [Fin.sum_univ_two, hoff 0 1 (by decide), hoff 1 0 (by decide), add_zero,
    zero_add] at hTr
  have h0 := hdiag 0
  have h1 := hdiag 1
  have hE0 : 0 ≤ (1 + Real.sqrt (4 * lam)) * Real.exp (-(T / 4)) *
      Real.exp (-(Real.sqrt (4 * lam) * T / 2)) := by
    have := Real.sqrt_nonneg (4 * lam); positivity
  have hD' : 0 ≤ 48 + 4 * D := by linarith
  have hfin : traceNorm (modeBlockOp
      (perpEntry (scDerivErr T lam (b₁ lam) (b₂ lam) (b₁' lam) (b₂' lam)))) ≤
      4 * (48 + 4 * D) * (4 * ((1 + Real.sqrt (4 * lam)) * Real.exp (-(T / 4)) *
        Real.exp (-(Real.sqrt (4 * lam) * T / 2)))) := by
    have := mul_le_mul_of_nonneg_left hsum hD'
    nlinarith
  unfold capPartB
  have hpi := Real.pi_pos
  set E := (1 + Real.sqrt (4 * lam)) * Real.exp (-(T / 4)) *
    Real.exp (-(Real.sqrt (4 * lam) * T / 2))
  have h2 := mul_le_mul_of_nonneg_left hfin (by positivity : (0 : ℝ) ≤ 2 * π)
  have h3 : 0 ≤ π * ((192 + 16 * D) * E) := by positivity
  nlinarith

/-! ### The three cap-side fields for a family identified with the cap inner DtN -/

section Fields

variable {N : ℝ → TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace} {T D : ℝ}
  {b₁ b₂ b₁' b₂' : ℝ → ℤ → ℝ}

theorem hasDerivAt_differentiableAt' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {x : ℝ} (hf : HasDerivAt f f' x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt

theorem hasDerivAt_deriv' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {x : ℝ} (hf : HasDerivAt f f' x) : deriv f x = f' :=
  hf.deriv

theorem hasDerivAt_of_scInnerDtN (hT : 4 ≤ T) (hD : 0 ≤ D) (H₁ : ScRobinHyps b₁ b₁' D)
    (H₂ : ScRobinHyps b₂ b₂' D) (hId : ∀ μ, 0 < μ → N μ = scInnerDtN T μ (b₁ μ) (b₂ μ))
    {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt N ((2 * π) • modeBlockOp (scCapFamilyDeriv T b₁ b₂ b₁' b₂' lam)) lam := by
  have heq : (fun μ => scInnerDtN T μ (b₁ μ) (b₂ μ)) =ᶠ[𝓝 lam] N :=
    Filter.mem_of_superset (lt_mem_nhds hlam) fun μ hμ => (hId μ hμ).symm
  have h := hasDerivAt_scInnerDtN hT hD hlam H₁ H₂
  exact hasDerivAt_congr' (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) h heq

/-- **`hN`** for a family identified with the cap inner DtN. -/
theorem hN_of_scInnerDtN (hT : 4 ≤ T) (hD : 0 ≤ D) (H₁ : ScRobinHyps b₁ b₁' D)
    (H₂ : ScRobinHyps b₂ b₂' D) (hId : ∀ μ, 0 < μ → N μ = scInnerDtN T μ (b₁ μ) (b₂ μ)) :
    ∀ lam, 0 < lam → DifferentiableAt ℝ N lam := fun _ hlam =>
  hasDerivAt_differentiableAt' (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace)
    (hasDerivAt_of_scInnerDtN hT hD H₁ H₂ hId hlam)

/-- **`ha`** for a family identified with the cap inner DtN. -/
theorem ha_of_scInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hT : 2 ≤ T) (hb₁ : ∀ y, 0 < y → ∀ n, 0 ≤ b₁ y n) (hb₂ : ∀ y, 0 < y → ∀ n, 0 ≤ b₂ y n)
    (hId : ∀ μ, 0 < μ → N μ = scInnerDtN T μ (b₁ μ) (b₂ μ)) :
    ∀ lam, 0 < lam → ‖(1 - proj constFrame) *
      ((2 * π) • modeBlockOp (halfCylEntry 0 lam) - conjL (scFibreIso hp hq) (N lam)) *
        (1 - proj constFrame)‖ ≤ capPartA T lam := fun lam hlam => by
  rw [hId lam hlam]
  exact norm_compress_halfCyl_sub_conj_scInnerDtN_le hp hq hlam hT (hb₁ lam hlam) (hb₂ lam hlam)

/-- **`hb`** for a family identified with the cap inner DtN. -/
theorem hb_of_scInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (hT : 4 ≤ T) (hD : 0 ≤ D) (H₁ : ScRobinHyps b₁ b₁' D) (H₂ : ScRobinHyps b₂ b₂' D)
    (hId : ∀ μ, 0 < μ → N μ = scInnerDtN T μ (b₁ μ) (b₂ μ)) :
    ∀ lam, 0 < lam →
      IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL (scFibreIso hp hq) (deriv N lam)) * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) *
        ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL (scFibreIso hp hq) (deriv N lam)) * (1 - proj constFrame)) ≤ capPartB T D lam :=
  fun lam hlam => by
    have e : deriv N lam = (2 * π) • modeBlockOp (scCapFamilyDeriv T b₁ b₂ b₁' b₂' lam) :=
      hasDerivAt_deriv' (F := TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace)
        (hasDerivAt_of_scInnerDtN hT hD H₁ H₂ hId hlam)
    rw [e]
    exact traceNorm_compress_halfCylDeriv_sub_conj_le hp hq hT hD hlam H₁ H₂

end Fields

end ArithCoh.Jorgenson.JoLu.ScalarCapMode
