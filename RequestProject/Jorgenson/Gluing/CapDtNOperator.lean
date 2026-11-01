module

public import RequestProject.Jorgenson.Gluing.CapDtNMode
public import RequestProject.Jorgenson.Gluing.ConvergenceTrace
public import RequestProject.Jorgenson.Gluing.ConvergenceModeBlock

/-!
# The cap inner DtN, part 2: the operator `N_cap` and its exponential convergence

**The operator.** In the capped trace coordinates (`capγ` / `matchedCappedCut`: first factor the
circle `|z| = r₀` of the first marked chart, second factor that of the second chart, NS twist `½`,
`traceWeight` normalization) the two cap disks are decoupled, and each acts diagonally in the
Fourier modes with the trace-normalized per-mode entry `capDiskEntry β n = ¼ (β n - ν)/w_ν`
(`CapDtNMode.lean`). With the cut-circle DtN given by the mode block formula
`β n = capDtN κ_ν T (b n)` (`capCut_dtN_eq_capDtN`; `T` the flat-cylinder length, `b ≥ 0` the
Robin data of the convex cap):

* `capCutDtN T μ b n = capDtN (collarKappa (n + ½) μ) T (b n)`;
* `diagBlock d₀ d₁`: the block entries `[[d₀, 0], [0, d₁]]`;
* **`capInnerDtN T μ b₁ b₂ = (2π) • modeBlockOp (diagBlock (capDiskEntry (capCutDtN T μ b₁))
  (capDiskEntry (capCutDtN T μ b₂)))`** (the factor `2π` as on the fibre side,
  `R_fib = R_out + 2π N_ann`).

**The matching with the fibre side.** Under `z w = τ` the fibre circle `|z| = ρ₁` (first factor
of the fibre trace space, inner circle of the neck) is the circle `|w| = r₀` of the *second*
marked chart, and the fibre circle `|z| = ρ₂ = r₀` is that of the *first* chart. On the first the
NS mode `ν` of `z` is the mode `-ν` of `w` (`n ↦ -n-1`, `nsReflect`), up to a unimodular phase;
`traceWeight` is even. Hence the identification

* `modeRelabel σ p`: `(M f)ₙ = pₙ f_{σ n}` (`‖pₙ‖ = 1`), an isometry of `ℓ²(ℤ, ℂ)`;
  `realifyIso` its realification;
* **`capFibreIso p q`**: `(φ₁, φ₂) ↦ (M_{nsReflect, p} φ₂, M_{id, q} φ₁)` on `TwoCircleTraceSpace`;
* `modeRelabel_lpMul`: `M ∘ lpMul d = lpMul (d ∘ σ) ∘ M`;
  **`conjL_capFibreIso_diag`**: `U (modeBlockOp (diagBlock d₀ d₁)) U⁻¹ =
  modeBlockOp (diagBlock (d₁ ∘ nsReflect) d₀)`.

**The estimate** (uniform in `μ > 0`, all Robin data `b ≥ 0`, all phases):

* **`traceNorm_halfCyl_sub_conj_capInnerDtN_le`**: for `T ≥ 1`,
  `‖2π · modeBlockOp (halfCylEntry ½ μ) − U N_cap U⁻¹‖₁ ≤ 2π · 16 e^{−T}`;
* **`traceNorm_halfCyl_sub_conj_capInnerDtN_le_decay`**: for `T ≥ 2`,
  `≤ 2π · 16 (1 + √(4μ)) e^{−T/2} e^{−√(4μ) T}`.

Per mode: `|halfCyl − cap| = ¼ |κ_ν − capDtN κ_ν T b|/w_ν ≤ κ_ν e^{−2κ_ν T}` (`abs_capDtN_sub_le`),
summed by `nsMode_sum_le(_decay)` at length `2T`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ComplexConjugate
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CapDtN

/-! ### Mode relabelling isometries -/

/-- The NS mode reflection `n ↦ -n-1` (`ν = n + ½ ↦ -ν`). -/
def nsReflect : ℤ ≃ ℤ where
  toFun n := -n - 1
  invFun n := -n - 1
  left_inv n := by ring
  right_inv n := by ring

theorem nsReflect_apply (n : ℤ) : nsReflect n = -n - 1 := rfl

theorem nsReflect_half (n : ℤ) : ((nsReflect n : ℤ) : ℝ) + 1 / 2 = -((n : ℝ) + 1 / 2) := by
  rw [nsReflect_apply]; push_cast; ring

theorem traceWeight_neg (ν : ℝ) : traceWeight (-ν) = traceWeight ν := by
  simp [traceWeight, abs_neg]

theorem collarKappa_neg (ν μ : ℝ) : collarKappa (-ν) μ = collarKappa ν μ := by
  simp [collarKappa]

theorem memℓp_relabel (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (f : L2Z) :
    Memℓp (fun n => p n * f (σ n)) 2 := by
  have hf := (lp.memℓp f)
  rw [memℓp_gen_iff (by norm_num)] at hf ⊢
  have h2 := (σ.summable_iff (f := fun k => ‖f k‖ ^ (2 : ENNReal).toReal)).2 hf
  refine h2.congr fun n => ?_
  simp [hp]

/-- The relabelled sequence `(pₙ f_{σ n})ₙ` (the linear map). -/
def modeRelabelLin (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) : L2Z →ₗ[ℂ] L2Z where
  toFun f := ⟨fun n => p n * f (σ n), memℓp_relabel σ hp f⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp; ring

theorem modeRelabelLin_apply (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (f : L2Z) (n : ℤ) :
    modeRelabelLin σ hp f n = p n * f (σ n) := rfl

theorem conj_phase_mul {a : ℂ} (ha : ‖a‖ = 1) : conj a * a = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha]; simp

theorem norm_modeRelabelLin (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (f : L2Z) :
    ‖modeRelabelLin σ hp f‖ = ‖f‖ := by
  have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have e1 := lp.norm_rpow_eq_tsum hp2 (modeRelabelLin σ hp f)
  have e2 := lp.norm_rpow_eq_tsum hp2 f
  have e3 : ∑' n, ‖(modeRelabelLin σ hp f) n‖ ^ (2 : ENNReal).toReal =
      ∑' k, ‖f k‖ ^ (2 : ENNReal).toReal := by
    simp only [modeRelabelLin_apply, norm_mul, hp, one_mul]
    exact σ.tsum_eq (fun k => ‖f k‖ ^ (2 : ENNReal).toReal)
  rw [e3, ← e2] at e1
  exact (Real.rpow_left_injOn hp2.ne' (norm_nonneg _) (norm_nonneg _)) e1

/-- **The mode relabelling isometry** `(M f)ₙ = pₙ f_{σ n}`. -/
def modeRelabel (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) : L2Z ≃ₗᵢ[ℂ] L2Z :=
  { (modeRelabelLin σ hp) with
    invFun := modeRelabelLin σ.symm (p := fun m => conj (p (σ.symm m))) (by intro n; simp [hp])
    left_inv := fun f => by
      ext k
      simp only [modeRelabelLin_apply, LinearMap.toFun_eq_coe, Equiv.apply_symm_apply]
      rw [← mul_assoc, conj_phase_mul (hp _), one_mul]
    right_inv := fun f => by
      ext n
      simp only [modeRelabelLin_apply, LinearMap.toFun_eq_coe, Equiv.symm_apply_apply]
      rw [← mul_assoc, mul_comm (p n), conj_phase_mul (hp _), one_mul]
    norm_map' := norm_modeRelabelLin σ hp }

theorem modeRelabel_apply (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (f : L2Z) (n : ℤ) :
    modeRelabel σ hp f n = p n * f (σ n) := rfl

/-- **Relabelling conjugates multipliers**: `M (d · f) = (d ∘ σ) · M f`. -/
theorem modeRelabel_lpMul (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (d : ℤ → ℝ) (f : L2Z) :
    modeRelabel σ hp (lpMul d f) = lpMul (d ∘ σ) (modeRelabel σ hp f) := by
  by_cases h : ∃ C, ∀ n, |d n| ≤ C
  · obtain ⟨C, hC⟩ := h
    have hC' : ∀ n, |(d ∘ σ) n| ≤ C := fun n => hC (σ n)
    ext n
    rw [modeRelabel_apply, lpMul_apply hC, lpMul_apply hC', modeRelabel_apply]
    simp only [Function.comp_apply]; ring
  · have h' : ¬ ∃ C, ∀ n, |(d ∘ σ) n| ≤ C := by
      rintro ⟨C, hC⟩
      exact h ⟨C, fun n => by simpa using hC (σ.symm n)⟩
    rw [lpMul, dif_neg h, lpMul, dif_neg h']
    simp

/-- The realification of a complex linear isometry equivalence. -/
def realifyIso {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (e : X ≃ₗᵢ[ℂ] X) :
    Realify X ≃ₗᵢ[ℝ] Realify X where
  toFun x := up (e (down x))
  invFun x := up (e.symm (down x))
  map_add' x y := by simp only [down, up]; exact map_add e x y
  map_smul' r x := by
    show up (e ((r : ℂ) • down x)) = up ((r : ℂ) • down (up (e (down x))))
    rw [map_smul]; rfl
  left_inv x := by simp [down, up]
  right_inv x := by simp [down, up]
  norm_map' x := by
    show ‖e (down x)‖ = ‖down x‖
    exact e.norm_map _

theorem realifyIso_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (e : X ≃ₗᵢ[ℂ] X) (x : Realify X) : realifyIso e x = up (e (down x)) := rfl

theorem realifyIso_map {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (e : X ≃ₗᵢ[ℂ] X) {T T' : X →L[ℂ] X} (h : ∀ x, e (T x) = T' (e x)) (x : Realify X) :
    realifyIso e (Realify.map T x) = Realify.map T' (realifyIso e x) := by
  simp only [realifyIso_apply, Realify.map_apply, down_up, h]

/-- The swap-and-relabel map `(φ₁, φ₂) ↦ (M₂ φ₂, M₁ φ₁)`. -/
def swapRelabelLin (M₁ M₂ : CircleTraceSpace ≃ₗᵢ[ℝ] CircleTraceSpace) :
    TwoCircleTraceSpace →ₗ[ℝ] TwoCircleTraceSpace where
  toFun φ := WithLp.toLp 2 (M₂ φ.snd, M₁ φ.fst)
  map_add' φ ψ := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
  map_smul' c φ := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp

theorem swapRelabelLin_fst (M₁ M₂ : CircleTraceSpace ≃ₗᵢ[ℝ] CircleTraceSpace)
    (φ : TwoCircleTraceSpace) : (swapRelabelLin M₁ M₂ φ).fst = M₂ φ.snd := rfl

theorem swapRelabelLin_snd (M₁ M₂ : CircleTraceSpace ≃ₗᵢ[ℝ] CircleTraceSpace)
    (φ : TwoCircleTraceSpace) : (swapRelabelLin M₁ M₂ φ).snd = M₁ φ.fst := rfl

/-- **The swap-and-relabel isometry** of `TwoCircleTraceSpace`. -/
def swapRelabel (M₁ M₂ : CircleTraceSpace ≃ₗᵢ[ℝ] CircleTraceSpace) :
    TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace :=
  { swapRelabelLin M₁ M₂ with
    invFun := swapRelabelLin M₂.symm M₁.symm
    left_inv := fun φ => by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · show M₁.symm (M₁ φ.fst) = φ.fst; simp
      · show M₂.symm (M₂ φ.snd) = φ.snd; simp
    right_inv := fun φ => by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · show M₂ (M₂.symm φ.fst) = φ.fst; simp
      · show M₁ (M₁.symm φ.snd) = φ.snd; simp
    norm_map' := fun φ => by
      have h : ‖swapRelabelLin M₁ M₂ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, swapRelabelLin_fst,
          swapRelabelLin_snd, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h }

theorem swapRelabel_apply (M₁ M₂ : CircleTraceSpace ≃ₗᵢ[ℝ] CircleTraceSpace)
    (φ : TwoCircleTraceSpace) : swapRelabel M₁ M₂ φ = swapRelabelLin M₁ M₂ φ := rfl

/-- **The fibre/cap identification of the two cut circles**: capped coordinates
`(φ₁, φ₂)` (first chart, second chart) to fibre coordinates (inner circle `|z| = ρ₁`, outer
circle `|z| = ρ₂`): `(M_{nsReflect, p} φ₂, M_{id, q} φ₁)`. -/
def capFibreIso {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1) :
    TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace :=
  swapRelabel (realifyIso (modeRelabel (Equiv.refl ℤ) hq))
    (realifyIso (modeRelabel nsReflect hp))

/-! ### Diagonal mode blocks and their conjugation -/

/-- The block entries `[[d₀, 0], [0, d₁]]`. -/
def diagBlock (d₀ d₁ : ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  ![![d₀, 0], ![0, d₁]]

theorem lpMul_zero : lpMul (0 : ℤ → ℝ) = 0 := by
  ext f n
  rw [lpMul_apply (C := 0) (fun n => by simp)]
  simp

theorem modeBlockOp_diag_fst (d₀ d₁ : ℤ → ℝ) (φ : TwoCircleTraceSpace) :
    (modeBlockOp (diagBlock d₀ d₁) φ).fst = Realify.map (lpMul d₀) φ.fst := by
  simp [modeBlockOp, diagBlock, lpMul_zero, twoFst_apply]; rfl

theorem modeBlockOp_diag_snd (d₀ d₁ : ℤ → ℝ) (φ : TwoCircleTraceSpace) :
    (modeBlockOp (diagBlock d₀ d₁) φ).snd = Realify.map (lpMul d₁) φ.snd := by
  simp [modeBlockOp, diagBlock, lpMul_zero, twoSnd_apply]; rfl

/-- **Conjugation of a diagonal mode block by `capFibreIso`.** -/
theorem conjL_capFibreIso_diag {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (d₀ d₁ : ℤ → ℝ) :
    conjL (capFibreIso hp hq) (modeBlockOp (diagBlock d₀ d₁)) =
      modeBlockOp (diagBlock (d₁ ∘ nsReflect) d₀) := by
  set U := capFibreIso hp hq
  have hcomm : ∀ φ, U (modeBlockOp (diagBlock d₀ d₁) φ) =
      modeBlockOp (diagBlock (d₁ ∘ nsReflect) d₀) (U φ) := by
    intro φ
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · show (U (modeBlockOp (diagBlock d₀ d₁) φ)).fst =
        (modeBlockOp (diagBlock (d₁ ∘ nsReflect) d₀) (U φ)).fst
      rw [modeBlockOp_diag_fst]
      show realifyIso (modeRelabel nsReflect hp) (modeBlockOp (diagBlock d₀ d₁) φ).snd =
        Realify.map (lpMul (d₁ ∘ nsReflect)) (realifyIso (modeRelabel nsReflect hp) φ.snd)
      rw [modeBlockOp_diag_snd]
      exact realifyIso_map _ (fun x => modeRelabel_lpMul nsReflect hp d₁ x) _
    · show (U (modeBlockOp (diagBlock d₀ d₁) φ)).snd =
        (modeBlockOp (diagBlock (d₁ ∘ nsReflect) d₀) (U φ)).snd
      rw [modeBlockOp_diag_snd]
      show realifyIso (modeRelabel (Equiv.refl ℤ) hq) (modeBlockOp (diagBlock d₀ d₁) φ).fst =
        Realify.map (lpMul d₀) (realifyIso (modeRelabel (Equiv.refl ℤ) hq) φ.fst)
      rw [modeBlockOp_diag_fst]
      exact realifyIso_map _ (fun x => modeRelabel_lpMul (Equiv.refl ℤ) hq d₀ x) _
  ext ψ : 1
  simp only [conjL, ContinuousLinearMap.comp_apply]
  show U (modeBlockOp (diagBlock d₀ d₁) (U.symm ψ)) = _
  rw [hcomm]; simp

theorem conjL_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E ≃ₗᵢ[ℝ] E) (c : ℝ) (T : E →L[ℝ] E) : conjL U (c • T) = c • conjL U T := by
  ext x; simp [conjL]

/-! ### The cap inner DtN -/

/-- The cut-circle DtN of mode `n`: `capDtN κ_ν T (b n)`, `κ_ν = collarKappa (n + ½) μ`. -/
def capCutDtN (T μ : ℝ) (b : ℤ → ℝ) (n : ℤ) : ℝ :=
  capDtN (collarKappa ((n : ℝ) + 1 / 2) μ) T (b n)

/-- **The cap inner DtN operator** in the capped trace coordinates (first chart, second chart),
with Robin data `b₁`, `b₂` of the two caps and flat-cylinder length `T`. -/
def capInnerDtN (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  (2 * π) • modeBlockOp (diagBlock (capDiskEntry (capCutDtN T μ b₁))
    (capDiskEntry (capCutDtN T μ b₂)))

/-- The cap entries in fibre coordinates. -/
def capFibreEntry (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  diagBlock (capDiskEntry (capCutDtN T μ b₂) ∘ nsReflect) (capDiskEntry (capCutDtN T μ b₁))

/-- **`N_cap` in fibre coordinates.** -/
theorem conjL_capInnerDtN {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1)
    (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) :
    conjL (capFibreIso hp hq) (capInnerDtN T μ b₁ b₂) =
      (2 * π) • modeBlockOp (capFibreEntry T μ b₁ b₂) := by
  rw [capInnerDtN, conjL_smul, conjL_capFibreIso_diag]; rfl

/-! ### Entrywise comparison with the half-cylinder -/

theorem halfCylEntry_apply (μ : ℝ) (i j : Fin 2) (n : ℤ) :
    halfCylEntry (1 / 2) μ i j n =
      (1 / 4 * collarKappa ((n : ℝ) + 1 / 2) μ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        ((n : ℝ) + 1 / 2) / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j) /
        traceWeight ((n : ℝ) + 1 / 2) := by
  simp only [halfCylEntry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem abs_halfCylEntry_le {μ : ℝ} (hμ : 0 ≤ μ) (i j : Fin 2) (n : ℤ) :
    |halfCylEntry (1 / 2) μ i j n| ≤ (2 + Real.sqrt (4 * μ)) / 4 := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hk := collarKappa_le_abs_add ν hμ
  have hk0 : 0 ≤ collarKappa ν μ := Real.sqrt_nonneg _
  have hs := Real.sqrt_nonneg (4 * μ)
  have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  have hT := abs_twistDiag_le i j
  rw [halfCylEntry_apply, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have hnum : |1 / 4 * collarKappa ν μ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
      ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
      (2 * |ν| + Real.sqrt (4 * μ)) / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg hk0]
    norm_num only [abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e1 : 1 / 4 * collarKappa ν μ * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
        1 / 4 * collarKappa ν μ := mul_le_of_le_one_right (by positivity) h1
    have e2 : |ν| / 4 * |(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ |ν| / 4 :=
      mul_le_of_le_one_right (by positivity) hT
    nlinarith
  nlinarith

/-- The diagonal half-cylinder entries. -/
theorem halfCylEntry_00 (μ : ℝ) (n : ℤ) :
    halfCylEntry (1 / 2) μ 0 0 n =
      (1 / 4 * collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2) / 4) /
        traceWeight ((n : ℝ) + 1 / 2) := by
  rw [halfCylEntry_apply]; simp

theorem halfCylEntry_11 (μ : ℝ) (n : ℤ) :
    halfCylEntry (1 / 2) μ 1 1 n =
      (1 / 4 * collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2) / 4) /
        traceWeight ((n : ℝ) + 1 / 2) := by
  rw [halfCylEntry_apply]; simp; ring

theorem halfCylEntry_01 (μ : ℝ) (n : ℤ) : halfCylEntry (1 / 2) μ 0 1 n = 0 := by
  rw [halfCylEntry_apply]; simp

theorem halfCylEntry_10 (μ : ℝ) (n : ℤ) : halfCylEntry (1 / 2) μ 1 0 n = 0 := by
  rw [halfCylEntry_apply]; simp

/-- The per-mode cap error of one disk. -/
theorem abs_capDiskEntry_err_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {β : ℝ} (b : ℝ) (hb : 0 ≤ b)
    (n : ℤ) (hβ : β = capDtN (collarKappa ((n : ℝ) + 1 / 2) μ) T b) :
    |1 / 4 * (collarKappa ((n : ℝ) + 1 / 2) μ - β) / traceWeight ((n : ℝ) + 1 / 2)| ≤
      nsModeTerm (2 * T) (4 * μ) n := by
  have hlam : (0 : ℝ) ≤ 4 * μ := by positivity
  have hκ := nsKappa_pos n hlam
  have hκT : 1 / 2 ≤ nsKappa n (4 * μ) * T := by nlinarith [half_le_nsKappa n hlam]
  have hC := abs_capDtN_sub_le hκ hκT hb
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hw1 : 1 ≤ traceWeight ((n : ℝ) + 1 / 2) := le_max_left _ _
  rw [← nsKappa_eq_collarKappa] at hβ ⊢
  rw [abs_div, abs_of_pos hw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_sub_comm]
  have h1 : 1 / 4 * |β - nsKappa n (4 * μ)| / traceWeight ((n : ℝ) + 1 / 2) ≤
      1 / 4 * |β - nsKappa n (4 * μ)| := div_le_self (by positivity) hw1
  refine h1.trans ?_
  rw [hβ]
  simp only [nsModeTerm]
  rw [show -nsKappa n (4 * μ) * (2 * T) = -2 * nsKappa n (4 * μ) * T by ring]
  linarith

/-- `cap − half-cylinder` entries in fibre coordinates. -/
def capErrEntry (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  halfCylEntry (1 / 2) μ i j n - capFibreEntry T μ b₁ b₂ i j n

theorem capErrEntry_00 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) :
    capErrEntry T μ b₁ b₂ 0 0 n =
      1 / 4 * (collarKappa ((n : ℝ) + 1 / 2) μ - capCutDtN T μ b₂ (nsReflect n)) /
        traceWeight ((n : ℝ) + 1 / 2) := by
  simp only [capErrEntry, capFibreEntry, diagBlock, halfCylEntry_00, Function.comp_apply,
    Matrix.cons_val_zero, capDiskEntry, nsReflect_half, traceWeight_neg]
  ring

theorem capErrEntry_11 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) :
    capErrEntry T μ b₁ b₂ 1 1 n =
      1 / 4 * (collarKappa ((n : ℝ) + 1 / 2) μ - capCutDtN T μ b₁ n) /
        traceWeight ((n : ℝ) + 1 / 2) := by
  simp only [capErrEntry, capFibreEntry, diagBlock, halfCylEntry_11, Matrix.cons_val_one,
    Matrix.cons_val_zero, capDiskEntry]
  ring

theorem capErrEntry_01 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) : capErrEntry T μ b₁ b₂ 0 1 n = 0 := by
  rw [capErrEntry, halfCylEntry_01]; simp [capFibreEntry, diagBlock]

theorem capErrEntry_10 (T μ : ℝ) (b₁ b₂ : ℤ → ℝ) (n : ℤ) : capErrEntry T μ b₁ b₂ 1 0 n = 0 := by
  rw [capErrEntry, halfCylEntry_10]; simp [capFibreEntry, diagBlock]

/-- **Per-mode bound** `|cap − half-cylinder| ≤ κ_ν e^{−2κ_ν T}` on the diagonal, `0` off it. -/
theorem abs_capErrEntry_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) (i j : Fin 2) (n : ℤ) :
    |capErrEntry T μ b₁ b₂ i j n| ≤ nsModeTerm (2 * T) (4 * μ) n := by
  have h0 := nsModeTerm_nonneg (2 * T) (by positivity : (0 : ℝ) ≤ 4 * μ) n
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta]
    rw [capErrEntry_00]
    have hκ : collarKappa ((n : ℝ) + 1 / 2) μ =
        collarKappa (((nsReflect n : ℤ) : ℝ) + 1 / 2) μ := by
      rw [nsReflect_half, collarKappa_neg]
    have hw : traceWeight ((n : ℝ) + 1 / 2) = traceWeight (((nsReflect n : ℤ) : ℝ) + 1 / 2) := by
      rw [nsReflect_half, traceWeight_neg]
    have hm : nsModeTerm (2 * T) (4 * μ) n = nsModeTerm (2 * T) (4 * μ) (nsReflect n) := by
      simp only [nsModeTerm, nsKappa_eq_collarKappa, hκ]
    rw [hκ, hw, hm]
    exact abs_capDiskEntry_err_le hμ hT (b₂ (nsReflect n)) (hb₂ _) (nsReflect n) rfl
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [capErrEntry_01, abs_zero]; exact h0
  · simp only [Fin.zero_eta, Fin.mk_one]; rw [capErrEntry_10, abs_zero]; exact h0
  · simp only [Fin.mk_one]
    rw [capErrEntry_11]
    exact abs_capDiskEntry_err_le hμ hT (b₁ n) (hb₁ n) n rfl

theorem summable_capErrEntry {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) (i j : Fin 2) :
    Summable fun n => |capErrEntry T μ b₁ b₂ i j n| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_capErrEntry_le hμ hT hb₁ hb₂ i j)
    (nsMode_sum_le (by linarith : (2 : ℝ) ≤ 2 * T) (by positivity : (0 : ℝ) ≤ 4 * μ)).1

/-- The summed entry error: `Σᵢⱼ Σₙ |err| ≤ 2 Σₙ κ_ν e^{−2κ_ν T}` (two diagonal entries). -/
theorem sum_tsum_abs_capErrEntry_le {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    ∑ i, ∑ j, ∑' n, |capErrEntry T μ b₁ b₂ i j n| ≤
      2 * ∑' n, nsModeTerm (2 * T) (4 * μ) n := by
  have hs := (nsMode_sum_le (by linarith : (2 : ℝ) ≤ 2 * T) (by positivity : (0 : ℝ) ≤ 4 * μ)).1
  have hle : ∀ i j, ∑' n, |capErrEntry T μ b₁ b₂ i j n| ≤ ∑' n, nsModeTerm (2 * T) (4 * μ) n :=
    fun i j => Summable.tsum_le_tsum (abs_capErrEntry_le hμ hT hb₁ hb₂ i j)
      (summable_capErrEntry hμ hT hb₁ hb₂ i j) hs
  have h01 : ∑' n, |capErrEntry T μ b₁ b₂ 0 1 n| = 0 := by simp [capErrEntry_01]
  have h10 : ∑' n, |capErrEntry T μ b₁ b₂ 1 0 n| = 0 := by simp [capErrEntry_10]
  simp only [Fin.sum_univ_two, h01, h10]
  linarith [hle 0 0, hle 1 1]

/-! ### The trace-norm estimate -/

theorem smul_sub_smul_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) {X Y Z : E →L[ℝ] E} (h : X - Y = Z) : c • X - c • Y = c • Z := by
  rw [← h, smul_sub]

theorem halfCyl_sub_conj_capInnerDtN_eq {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    (2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ) -
        conjL (capFibreIso hp hq) (capInnerDtN T μ b₁ b₂) =
      (2 * π) • modeBlockOp (capErrEntry T μ b₁ b₂) := by
  rw [conjL_capInnerDtN]
  exact smul_sub_smul_of_eq _ (modeBlockOp_sub (fun i j n => abs_halfCylEntry_le hμ.le i j n)
      (summable_capErrEntry hμ hT hb₁ hb₂))

/-- **The cap DtN against the half-cylinder, in trace norm**: for `μ > 0`, `T ≥ 1`, Robin data
`b₁, b₂ ≥ 0` and any phases,
`‖2π · modeBlockOp (halfCylEntry ½ μ) − U N_cap U⁻¹‖₁ ≤ 2π · 16 e^{−T}`. -/
theorem traceNorm_halfCyl_sub_conj_capInnerDtN_le {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    IsNuclear ((2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ) -
        conjL (capFibreIso hp hq) (capInnerDtN T μ b₁ b₂)) ∧
      traceNorm ((2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ) -
        conjL (capFibreIso hp hq) (capInnerDtN T μ b₁ b₂)) ≤ 2 * π * (16 * Real.exp (-T)) := by
  rw [halfCyl_sub_conj_capInnerDtN_eq hp hq hμ hT hb₁ hb₂]
  obtain ⟨hN, hTr⟩ := traceNorm_modeBlockOp_le (summable_capErrEntry hμ hT hb₁ hb₂)
  refine ⟨hN.smul _, ?_⟩
  rw [traceNorm_smul, abs_of_pos Real.two_pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have h1 := sum_tsum_abs_capErrEntry_le hμ hT hb₁ hb₂
  have h2 := (nsMode_sum_le (by linarith : (2 : ℝ) ≤ 2 * T) (by positivity : (0 : ℝ) ≤ 4 * μ)).2
  rw [show 2 * T / 2 = T by ring] at h2
  linarith

/-- **Decay in `μ`**: for `T ≥ 2`,
`‖2π · modeBlockOp (halfCylEntry ½ μ) − U N_cap U⁻¹‖₁ ≤ 2π · 16 (1 + √(4μ)) e^{−T/2} e^{−√(4μ) T}`. -/
theorem traceNorm_halfCyl_sub_conj_capInnerDtN_le_decay {p q : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (hq : ∀ n, ‖q n‖ = 1) {μ T : ℝ} (hμ : 0 < μ) (hT : 2 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) :
    traceNorm ((2 * π) • modeBlockOp (halfCylEntry (1 / 2) μ) -
        conjL (capFibreIso hp hq) (capInnerDtN T μ b₁ b₂)) ≤
      2 * π * (16 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(T / 2)) *
        Real.exp (-(Real.sqrt (4 * μ) * T)))) := by
  have hT1 : 1 ≤ T := by linarith
  rw [halfCyl_sub_conj_capInnerDtN_eq hp hq hμ hT1 hb₁ hb₂]
  obtain ⟨-, hTr⟩ := traceNorm_modeBlockOp_le (summable_capErrEntry hμ hT1 hb₁ hb₂)
  rw [traceNorm_smul, abs_of_pos Real.two_pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have h1 := sum_tsum_abs_capErrEntry_le hμ hT1 hb₁ hb₂
  have h2 := (nsMode_sum_le_decay (by linarith : (4 : ℝ) ≤ 2 * T)
    (by positivity : (0 : ℝ) ≤ 4 * μ)).2
  rw [show 2 * T / 4 = T / 2 by ring, show Real.sqrt (4 * μ) * (2 * T) / 2 =
    Real.sqrt (4 * μ) * T by ring] at h2
  linarith

end ArithCoh.Jorgenson.Gluing.CapDtN
