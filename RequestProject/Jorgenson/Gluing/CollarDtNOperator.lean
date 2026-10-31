module

public import RequestProject.Jorgenson.Gluing.CollarDtNFourierAttain

/-!
# The explicit collar annulus DtN operator on `TwoCircleTraceSpace` (gluing route, B4b/B6)

`annulusModeQuad τ μ L` (`CollarDtNAnnulus`) is a sum over modes of the per-mode block forms
`quad (spinAnnulusBlock (n+τ) μ L)` at the mode values `φᵢₙ / √wₙ`, `wₙ = traceWeight (n+τ)`.
In trace coordinates `φᵢₙ` this is the block form of the `2 × 2` blocks
`(1/wₙ) · spinAnnulusBlock (n+τ) μ L`. Here these blocks are assembled into a bounded
real-linear operator.

* `lpMul c : ℓ²(ℤ,ℂ) →L[ℂ] ℓ²(ℤ,ℂ)`: the diagonal multiplier `(c n : ℂ) * f n` by a real
  sequence (`0` if `c` is unbounded); `norm_lpMul_le`, `inner_lpMul_left` (symmetric).
* `annulusOpEntry τ μ L i j n = spinAnnulusBlock (n+τ) μ L i j / w_{n+τ}` and the **uniform
  bound** `abs_annulusOpEntry_le`: `|annulusOpEntry τ μ L i j n| ≤ annulusOpBound μ L =
  (2 + √(4μ) + 1/L)/4` for `μ, L > 0` (from `κ coth κL ≤ κ + 1/L`, `κ csch κL ≤ 1/L`,
  `κ ≤ |ν| + √(4μ)`, `w ≥ max 1 |ν|`).
* `annulusDtNOp τ μ L : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace`,
  `(Nφ)₁ = M₀₀ φ₁ + M₀₁ φ₂`, `(Nφ)₂ = M₁₀ φ₁ + M₁₁ φ₂`, `Mᵢⱼ` the (realified) multipliers by
  `annulusOpEntry τ μ L i j`. The blocks are real, so `N` acts on real and imaginary parts
  of the complex trace coordinates alike; this is what makes `N` real-linear (indeed
  complex-linear in each factor) on the realified trace space.
* `inner_annulusDtNOp_left`, `annulusDtNOp_isSymmetric`, `annulusDtNOp_isSelfAdjoint`: `N` is
  symmetric (each block is a symmetric matrix), for **all** `τ μ L`.
* `norm_annulusDtNOp_apply_le`: `‖N φ‖ ≤ 2 C ‖φ‖`, `C = annulusOpBound μ L`.
* **`inner_annulusDtNOp_self`**: `⟪annulusDtNOp τ μ L φ, φ⟫_ℝ = annulusModeQuad τ μ L φ` for
  `μ, L > 0`. Inner-product convention: `TwoCircleTraceSpace = WithLp 2 (_ × _)` has
  `⟪φ, ψ⟫ = ⟪φ₁, ψ₁⟫ + ⟪φ₂, ψ₂⟫` and `CircleTraceSpace = Realify ℓ²` has
  `⟪f, g⟫_ℝ = re ⟪f, g⟫_ℂ = Σₙ (re fₙ re gₙ + im fₙ im gₙ)`; so there is **no factor 2** and no
  factor `2π`: `annulusModeQuad` is exactly the quadratic form of `N`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Diagonal multipliers on `ℓ²(ℤ, ℂ)` -/

/-- `ℓ²(ℤ, ℂ)`. -/
abbrev L2Z : Type := lp (fun _ : ℤ => ℂ) 2

theorem norm_rpow_mul_le (c : ℤ → ℝ) {C : ℝ} (hc : ∀ n, |c n| ≤ C) (f : ℤ → ℂ) (n : ℤ) :
    ‖(c n : ℂ) * f n‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ) * ‖f n‖ ^ (2 : ℝ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  gcongr
  exact hc n

theorem toReal_two : (2 : ENNReal).toReal = 2 := by norm_num

theorem memℓp_mul_of_bound (c : ℤ → ℝ) {C : ℝ} (hc : ∀ n, |c n| ≤ C) (f : L2Z) :
    Memℓp (fun n => (c n : ℂ) * f n) 2 := by
  have hf := (lp.memℓp f).summable (p := 2) (by norm_num)
  refine memℓp_gen ?_
  rw [toReal_two] at hf ⊢
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => norm_rpow_mul_le c hc _ n)
    (hf.mul_left _)

/-- The diagonal multiplier by a bounded real sequence, as a linear map. -/
def lpMulLin (c : ℤ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C) : L2Z →ₗ[ℂ] L2Z where
  toFun f := ⟨fun n => (c n : ℂ) * f n, memℓp_mul_of_bound c hc f⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' a f := by ext n; simp; ring

theorem norm_lpMulLin_le (c : ℤ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C) (f : L2Z) :
    ‖lpMulLin c C hc f‖ ≤ C * ‖f‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
  have hf := (lp.memℓp f).summable (p := 2) (by norm_num)
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  rw [toReal_two] at hf hn ⊢
  rw [Real.mul_rpow hC (norm_nonneg _), hn, ← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => norm_rpow_mul_le c hc _ n) (hf.mul_left _)).tsum_le_tsum
    (fun n => norm_rpow_mul_le c hc _ n) (hf.mul_left _)

/-- The diagonal multiplier by a bounded real sequence (bound `C`). -/
def lpMulOfBound (c : ℤ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C) : L2Z →L[ℂ] L2Z :=
  (lpMulLin c C hc).mkContinuous C (norm_lpMulLin_le c C hc)

theorem lpMulOfBound_apply (c : ℤ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C) (f : L2Z) (n : ℤ) :
    lpMulOfBound c C hc f n = (c n : ℂ) * f n := rfl

open Classical in
/-- **The diagonal multiplier** by a real sequence `c` on `ℓ²(ℤ, ℂ)`; `0` if `c` is unbounded. -/
def lpMul (c : ℤ → ℝ) : L2Z →L[ℂ] L2Z :=
  if h : ∃ C, ∀ n, |c n| ≤ C then lpMulOfBound c h.choose h.choose_spec else 0

theorem lpMul_apply {c : ℤ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) (f : L2Z) (n : ℤ) :
    lpMul c f n = (c n : ℂ) * f n := by
  rw [lpMul, dif_pos ⟨C, hc⟩]; rfl

theorem norm_lpMul_apply_le {c : ℤ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) (f : L2Z) :
    ‖lpMul c f‖ ≤ C * ‖f‖ := by
  have e : lpMul c f = lpMulLin c C hc f := by ext n; rw [lpMul_apply hc]; rfl
  rw [e]; exact norm_lpMulLin_le c C hc f

theorem norm_lpMul_le {c : ℤ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) : ‖lpMul c‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hc 0)) (norm_lpMul_apply_le hc)

/-- The multiplier by a real sequence is symmetric. -/
theorem inner_lpMul_left (c : ℤ → ℝ) (f g : L2Z) : ⟪lpMul c f, g⟫_ℂ = ⟪f, lpMul c g⟫_ℂ := by
  by_cases h : ∃ C, ∀ n, |c n| ≤ C
  · obtain ⟨C, hC⟩ := h
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; funext n
    rw [lpMul_apply hC, lpMul_apply hC, RCLike.inner_apply', RCLike.inner_apply', map_mul,
      Complex.conj_ofReal]
    ring
  · simp [lpMul, dif_neg h]


/-! ### The entries of `annulusDtN` -/

theorem annulusDtN_diag_bounds {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    0 ≤ κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) ∧
    κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) ≤ κ + 1 / L := by
  have hx : 0 < κ * L := mul_pos hκ hL
  have hE2 : Real.exp (-2 * κ * L) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hE0 := Real.exp_pos (-2 * κ * L)
  have hd : 0 < 1 - Real.exp (-2 * κ * L) := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hd]
  have h1 := Real.add_one_le_exp (2 * κ * L)
  have h2 : Real.exp (2 * κ * L) * Real.exp (-2 * κ * L) = 1 := by
    rw [← Real.exp_add]; simp
  -- `2 κ L E ≤ 1 - E`
  have h3 : 2 * κ * L * Real.exp (-2 * κ * L) ≤ 1 - Real.exp (-2 * κ * L) := by nlinarith
  have h4 : κ * Real.exp (-2 * κ * L) * 2 ≤ 1 / L * (1 - Real.exp (-2 * κ * L)) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hL]; nlinarith
  nlinarith

theorem annulusDtN_off_bounds {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    |-(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L))| ≤ 1 / L := by
  have hx : 0 < κ * L := mul_pos hκ hL
  have hE2 : Real.exp (-2 * κ * L) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < 1 - Real.exp (-2 * κ * L) := by linarith
  have hE0 := Real.exp_pos (-κ * L)
  rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos hd, div_le_iff₀ hd,
    div_mul_eq_mul_div, one_mul, le_div_iff₀ hL]
  have hs := Real.self_le_sinh_iff.mpr hx.le
  rw [Real.sinh_eq] at hs
  have h2 : Real.exp (κ * L) * Real.exp (-κ * L) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-2 * κ * L) = Real.exp (-κ * L) ^ 2 := exp_neg_two_mul κ L
  rw [show -(κ * L) = -κ * L by ring] at hs
  rw [h3]
  nlinarith

theorem abs_annulusDtN_le {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (i j : Fin 2) :
    |annulusDtN κ L i j| ≤ κ + 1 / L := by
  obtain ⟨d0, d1⟩ := annulusDtN_diag_bounds hκ hL
  have o := annulusDtN_off_bounds hκ hL
  have hκ' : 1 / L ≤ κ + 1 / L := by linarith
  fin_cases i <;> fin_cases j <;>
    simp only [annulusDtN, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · rw [abs_of_nonneg d0]; exact d1
  · exact o.trans hκ'
  · exact o.trans hκ'
  · rw [abs_of_nonneg d0]; exact d1


/-! ### The blocks and their uniform bound -/

theorem collarKappa_le_abs_add (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    collarKappa ν μ ≤ |ν| + Real.sqrt (4 * μ) := by
  have ha := Real.sqrt_nonneg (4 * μ)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 4 * μ by positivity)
  unfold collarKappa
  rw [show |ν| + Real.sqrt (4 * μ) = Real.sqrt ((|ν| + Real.sqrt (4 * μ)) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  have := sq_abs ν
  nlinarith [abs_nonneg ν]

/-- The entries of the trace-normalized blocks `(1/w_ν) · spinAnnulusBlock ν μ L`,
`ν = n + τ`. -/
def annulusOpEntry (τ μ L : ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  spinAnnulusBlock ((n : ℝ) + τ) μ L i j / traceWeight ((n : ℝ) + τ)

/-- The uniform bound `C(μ, L) = (2 + √(4μ) + 1/L)/4` of the trace-normalized blocks. -/
def annulusOpBound (μ L : ℝ) : ℝ := (2 + Real.sqrt (4 * μ) + 1 / L) / 4

theorem spinAnnulusBlock_apply (ν μ L : ℝ) (i j : Fin 2) :
    spinAnnulusBlock ν μ L i j =
      1 / 4 * annulusDtN (collarKappa ν μ) L i j + ν / 4 * (!![1, 0; 0, -1] : Matrix _ _ ℝ) i j := by
  simp only [spinAnnulusBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem abs_twistDiag_le (i j : Fin 2) : |(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp

theorem spinAnnulusBlock_symm (ν μ L : ℝ) : spinAnnulusBlock ν μ L 0 1 = spinAnnulusBlock ν μ L 1 0 := by
  simp [spinAnnulusBlock, annulusDtN]

theorem annulusOpEntry_symm (τ μ L : ℝ) : annulusOpEntry τ μ L 0 1 = annulusOpEntry τ μ L 1 0 := by
  funext n; simp only [annulusOpEntry, spinAnnulusBlock_symm]

/-- **The uniform block bound** `‖block_ν‖ / w_ν ≤ C` (entrywise). -/
theorem abs_spinAnnulusBlock_div_le (ν : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2) :
    |spinAnnulusBlock ν μ L i j / traceWeight ν| ≤ annulusOpBound μ L := by
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hκ := collarKappa_pos ν hμ
  have hk := collarKappa_le_abs_add ν hμ.le
  have hD := abs_annulusDtN_le hκ hL i j
  have hT := abs_twistDiag_le i j
  have hB : |spinAnnulusBlock ν μ L i j| ≤ (2 * |ν| + Real.sqrt (4 * μ) + 1 / L) / 4 := by
    rw [spinAnnulusBlock_apply]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1),
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have : |ν| * |(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ |ν| :=
      mul_le_of_le_one_right (abs_nonneg _) hT
    nlinarith
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, annulusOpBound]
  have hs := Real.sqrt_nonneg (4 * μ)
  have hl : 0 < 1 / L := by positivity
  nlinarith

theorem abs_annulusOpEntry_le (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2) (n : ℤ) :
    |annulusOpEntry τ μ L i j n| ≤ annulusOpBound μ L :=
  abs_spinAnnulusBlock_div_le _ hμ hL i j

theorem annulusOpBound_pos (μ : ℝ) {L : ℝ} (hL : 0 < L) : 0 < annulusOpBound μ L := by
  unfold annulusOpBound; have := Real.sqrt_nonneg (4 * μ); positivity

/-! ### The operator -/

/-- First component `TwoCircleTraceSpace →L[ℝ] CircleTraceSpace`. -/
def twoFst : TwoCircleTraceSpace →L[ℝ] CircleTraceSpace :=
  (ContinuousLinearMap.fst ℝ CircleTraceSpace CircleTraceSpace).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace :
      TwoCircleTraceSpace →L[ℝ] CircleTraceSpace × CircleTraceSpace)

/-- Second component `TwoCircleTraceSpace →L[ℝ] CircleTraceSpace`. -/
def twoSnd : TwoCircleTraceSpace →L[ℝ] CircleTraceSpace :=
  (ContinuousLinearMap.snd ℝ CircleTraceSpace CircleTraceSpace).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace :
      TwoCircleTraceSpace →L[ℝ] CircleTraceSpace × CircleTraceSpace)

theorem twoFst_apply (φ : TwoCircleTraceSpace) : twoFst φ = φ.fst := rfl
theorem twoSnd_apply (φ : TwoCircleTraceSpace) : twoSnd φ = φ.snd := rfl

/-- The realified multiplier by the `(i, j)` entries of the blocks. -/
def annulusEntryOp (τ μ L : ℝ) (i j : Fin 2) : CircleTraceSpace →L[ℝ] CircleTraceSpace :=
  Realify.map (lpMul (annulusOpEntry τ μ L i j))

/-- **The explicit collar annulus DtN operator**, the `ℓ²`-multiplier by the trace-normalized
blocks `(1/w_{n+τ}) · spinAnnulusBlock (n+τ) μ L`:
`(Nφ)₁ = M₀₀ φ₁ + M₀₁ φ₂`, `(Nφ)₂ = M₁₀ φ₁ + M₁₁ φ₂`. -/
def annulusDtNOp (τ μ L : ℝ) : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    (((annulusEntryOp τ μ L 0 0).comp twoFst + (annulusEntryOp τ μ L 0 1).comp twoSnd).prod
      ((annulusEntryOp τ μ L 1 0).comp twoFst + (annulusEntryOp τ μ L 1 1).comp twoSnd))

theorem annulusDtNOp_fst (τ μ L : ℝ) (φ : TwoCircleTraceSpace) :
    (annulusDtNOp τ μ L φ).fst = annulusEntryOp τ μ L 0 0 φ.fst + annulusEntryOp τ μ L 0 1 φ.snd :=
  rfl

theorem annulusDtNOp_snd (τ μ L : ℝ) (φ : TwoCircleTraceSpace) :
    (annulusDtNOp τ μ L φ).snd = annulusEntryOp τ μ L 1 0 φ.fst + annulusEntryOp τ μ L 1 1 φ.snd :=
  rfl

theorem inner_two (φ ψ : TwoCircleTraceSpace) :
    ⟪φ, ψ⟫_ℝ = ⟪φ.fst, ψ.fst⟫_ℝ + ⟪φ.snd, ψ.snd⟫_ℝ :=
  WithLp.prod_inner_apply φ ψ

theorem inner_annulusEntryOp_left (τ μ L : ℝ) (i j : Fin 2) (x y : CircleTraceSpace) :
    ⟪annulusEntryOp τ μ L i j x, y⟫_ℝ = ⟪x, annulusEntryOp τ μ L i j y⟫_ℝ := by
  simp only [annulusEntryOp, Realify.inner_def, Realify.map_apply, Realify.down_up]
  rw [inner_lpMul_left]

theorem annulusEntryOp_symm (τ μ L : ℝ) : annulusEntryOp τ μ L 0 1 = annulusEntryOp τ μ L 1 0 := by
  simp only [annulusEntryOp, annulusOpEntry_symm]

/-- **Symmetry**: `⟪N φ, ψ⟫ = ⟪φ, N ψ⟫` (for all parameters). -/
theorem inner_annulusDtNOp_left (τ μ L : ℝ) (φ ψ : TwoCircleTraceSpace) :
    ⟪annulusDtNOp τ μ L φ, ψ⟫_ℝ = ⟪φ, annulusDtNOp τ μ L ψ⟫_ℝ := by
  rw [inner_two, inner_two, annulusDtNOp_fst, annulusDtNOp_snd, annulusDtNOp_fst,
    annulusDtNOp_snd, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_annulusEntryOp_left, inner_annulusEntryOp_left τ μ L 0 1,
    inner_annulusEntryOp_left τ μ L 1 0, inner_annulusEntryOp_left τ μ L 1 1,
    annulusEntryOp_symm]
  ring

theorem annulusDtNOp_isSymmetric (τ μ L : ℝ) :
    (annulusDtNOp τ μ L : TwoCircleTraceSpace →ₗ[ℝ] TwoCircleTraceSpace).IsSymmetric :=
  fun φ ψ => inner_annulusDtNOp_left τ μ L φ ψ

theorem annulusDtNOp_isSelfAdjoint (τ μ L : ℝ) : IsSelfAdjoint (annulusDtNOp τ μ L) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (annulusDtNOp_isSymmetric τ μ L)

theorem norm_annulusEntryOp_apply_le (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2)
    (x : CircleTraceSpace) : ‖annulusEntryOp τ μ L i j x‖ ≤ annulusOpBound μ L * ‖x‖ :=
  norm_lpMul_apply_le (abs_annulusOpEntry_le τ hμ hL i j) _

/-- **Boundedness**: `‖N φ‖ ≤ 2 C ‖φ‖`, `C = annulusOpBound μ L`. -/
theorem norm_annulusDtNOp_apply_le (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (φ : TwoCircleTraceSpace) : ‖annulusDtNOp τ μ L φ‖ ≤ 2 * annulusOpBound μ L * ‖φ‖ := by
  have hC := (annulusOpBound_pos μ hL).le
  set C := annulusOpBound μ L
  have b := norm_annulusEntryOp_apply_le τ hμ hL
  have e1 : ‖(annulusDtNOp τ μ L φ).fst‖ ≤ C * (‖φ.fst‖ + ‖φ.snd‖) := by
    rw [annulusDtNOp_fst]
    refine (norm_add_le _ _).trans ?_
    linarith [b 0 0 φ.fst, b 0 1 φ.snd]
  have e2 : ‖(annulusDtNOp τ μ L φ).snd‖ ≤ C * (‖φ.fst‖ + ‖φ.snd‖) := by
    rw [annulusDtNOp_snd]
    refine (norm_add_le _ _).trans ?_
    linarith [b 1 0 φ.fst, b 1 1 φ.snd]
  have hn := WithLp.prod_norm_sq_eq_of_L2 (annulusDtNOp τ μ L φ)
  have hφ := WithLp.prod_norm_sq_eq_of_L2 φ
  have s1 : ‖(annulusDtNOp τ μ L φ).fst‖ ^ 2 ≤ (C * (‖φ.fst‖ + ‖φ.snd‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) e1 2
  have s2 : ‖(annulusDtNOp τ μ L φ).snd‖ ^ 2 ≤ (C * (‖φ.fst‖ + ‖φ.snd‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) e2 2
  have hsq : ‖annulusDtNOp τ μ L φ‖ ^ 2 ≤ (2 * C * ‖φ‖) ^ 2 := by
    rw [hn]
    have : (‖φ.fst‖ + ‖φ.snd‖) ^ 2 ≤ 2 * ‖φ‖ ^ 2 := by
      rw [hφ]; nlinarith [sq_nonneg (‖φ.fst‖ - ‖φ.snd‖)]
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    nlinarith [mul_le_mul_of_nonneg_left this hC2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### The quadratic form of `annulusDtNOp` is `annulusModeQuad` -/

theorem annulusEntryOp_apply (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2)
    (x : CircleTraceSpace) (n : ℤ) :
    Realify.down (annulusEntryOp τ μ L i j x) n = (annulusOpEntry τ μ L i j n : ℂ) * Realify.down x n :=
  lpMul_apply (abs_annulusOpEntry_le τ hμ hL i j) _ n

/-- The pointwise identity behind `inner_annulusDtNOp_self`. -/
theorem annulusModeQuad_term_eq (τ μ L : ℝ) (n : ℤ) (a b : ℂ) :
    ((starRingEnd ℂ) ((annulusOpEntry τ μ L 0 0 n : ℂ) * a + (annulusOpEntry τ μ L 0 1 n : ℂ) * b)
        * a).re +
      ((starRingEnd ℂ) ((annulusOpEntry τ μ L 1 0 n : ℂ) * a + (annulusOpEntry τ μ L 1 1 n : ℂ) * b)
        * b).re =
    quad (spinAnnulusBlock (n + τ) μ L) (a / (Real.sqrt (traceWeight (n + τ)) : ℂ)).re
        (b / (Real.sqrt (traceWeight (n + τ)) : ℂ)).re +
      quad (spinAnnulusBlock (n + τ) μ L) (a / (Real.sqrt (traceWeight (n + τ)) : ℂ)).im
        (b / (Real.sqrt (traceWeight (n + τ)) : ℂ)).im := by
  have hw := traceWeight_pos ((n : ℝ) + τ)
  have hs : Real.sqrt (traceWeight ((n : ℝ) + τ)) ^ 2 = traceWeight ((n : ℝ) + τ) :=
    Real.sq_sqrt hw.le
  have hs0 : 0 < Real.sqrt (traceWeight ((n : ℝ) + τ)) := Real.sqrt_pos.mpr hw
  simp only [annulusOpEntry, Complex.div_ofReal_re, Complex.div_ofReal_im, quad, map_add, map_mul,
    Complex.conj_ofReal, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im]
  generalize Real.sqrt (traceWeight ((n : ℝ) + τ)) = s at hs hs0 ⊢
  rw [← hs]
  field_simp
  ring

/-- **The quadratic form of the operator**:
`⟪annulusDtNOp τ μ L φ, φ⟫_ℝ = annulusModeQuad τ μ L φ` (`μ, L > 0`). -/
theorem inner_annulusDtNOp_self (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (φ : TwoCircleTraceSpace) :
    ⟪annulusDtNOp τ μ L φ, φ⟫_ℝ = annulusModeQuad τ μ L φ := by
  set f₁ := Realify.down φ.fst
  set f₂ := Realify.down φ.snd
  have h1 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ)
    (Realify.down (annulusDtNOp τ μ L φ).fst) f₁)
  have h2 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ)
    (Realify.down (annulusDtNOp τ μ L φ).snd) f₂)
  have h := h1.add h2
  rw [inner_two]
  change HasSum _ ((⟪Realify.down (annulusDtNOp τ μ L φ).fst, f₁⟫_ℂ).re +
    (⟪Realify.down (annulusDtNOp τ μ L φ).snd, f₂⟫_ℂ).re) at h
  rw [Realify.inner_def, Realify.inner_def, ← h.tsum_eq, annulusModeQuad]
  congr 1; funext n
  simp only [Complex.reCLM_apply, RCLike.inner_apply']
  rw [annulusDtNOp_fst, annulusDtNOp_snd]
  change ((starRingEnd ℂ) ((Realify.down (annulusEntryOp τ μ L 0 0 φ.fst) +
      Realify.down (annulusEntryOp τ μ L 0 1 φ.snd) : L2Z) n) * f₁ n).re +
    ((starRingEnd ℂ) ((Realify.down (annulusEntryOp τ μ L 1 0 φ.fst) +
      Realify.down (annulusEntryOp τ μ L 1 1 φ.snd) : L2Z) n) * f₂ n).re = _
  rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
    annulusEntryOp_apply τ hμ hL, annulusEntryOp_apply τ hμ hL, annulusEntryOp_apply τ hμ hL,
    annulusEntryOp_apply τ hμ hL]
  exact annulusModeQuad_term_eq τ μ L n (f₁ n) (f₂ n)

/-! ### Continuity of `annulusModeQuad` -/

theorem annulusModeQuad_eq_inner (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    annulusModeQuad τ μ L = fun φ => ⟪annulusDtNOp τ μ L φ, φ⟫_ℝ :=
  funext fun φ => (inner_annulusDtNOp_self τ hμ hL φ).symm

/-- **`annulusModeQuad` is continuous** on `TwoCircleTraceSpace` (`μ, L > 0`). -/
theorem continuous_annulusModeQuad (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    Continuous (annulusModeQuad τ μ L) := by
  rw [annulusModeQuad_eq_inner τ hμ hL]
  exact ((annulusDtNOp τ μ L).continuous).inner continuous_id

/-- `|annulusModeQuad τ μ L φ| ≤ 2 C ‖φ‖²`. -/
theorem abs_annulusModeQuad_le (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (φ : TwoCircleTraceSpace) : |annulusModeQuad τ μ L φ| ≤ 2 * annulusOpBound μ L * ‖φ‖ ^ 2 := by
  rw [← inner_annulusDtNOp_self τ hμ hL]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := norm_annulusDtNOp_apply_le τ hμ hL φ
  nlinarith [norm_nonneg φ]

end ArithCoh.Jorgenson.Gluing.CollarDtN
